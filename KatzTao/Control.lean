module

public import KatzTao.Cuts

@[expose] public section
/-! Finite lists of rational observation times. The pair maximum is
taken on an enlarged list at each use of the corner argument. -/
noncomputable section
open C3b Real Finset
namespace KatzTao.Adv
open Flow AP

/-- Corner parameters avoiding the forbidden set, with the two outer readings away from the join.
-/
structure Site (F : Finset ℚ) where
  /-- Parameter at which the two readings agree. -/
  s : ℚ
  /-- Outer parameter of the first line. -/
  u : ℚ
  /-- Outer parameter of the second line. -/
  v : ℚ
  su : s ≠ u
  sv : s ≠ v
  fs : s ∉ F
  fu : u ∉ F
  fv : v ∉ F

variable {F : Finset ℚ} {p : ℝ}

/-- The conditional entropy of the two outer readings at this site. -/
def Site.q (i : Site F) (L : Family) := L.q i.s i.u i.v

lemma site_exists (F : Finset ℚ) : Nonempty (Site F) := by
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset F
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset (insert s F)
  simp only [mem_insert, not_or] at hu
  exact ⟨s, u, u, Ne.symm hu.1, Ne.symm hu.1, hs, hu.2, hu.2⟩

/-- Add the join and the first outer parameter to the forbidden set. -/
def mask (i : Site F) := insert i.s (insert i.u F)

private lemma invert {d v s t x : ℚ} (hd : d ≠ 0) (sv : s ≠ v)
    (key : d * (t - v) = (x - v) * (t - s)) : ((x - v) * s - d * v) / (x - v - d) = t := by
  have ne : x - v - d ≠ 0 := by
    intro h
    have j : d * (s - v) = 0 := by linear_combination key + (t - s) * h
    exact mul_ne_zero hd (sub_ne_zero.mpr sv) j
  apply (div_eq_iff ne).mpr
  linear_combination key

set_option maxHeartbeats 260000

open scoped Classical in
lemma primary (good : Available p) (hp : 0 < p) (i : Site F) {d : ℚ} (hd : d ≠ 0) :
    ∃ S : Finset (Site F), ∀ (L : Family) (q : ℝ), (∀ j ∈ S, j.q L ≤ q) →
      ∀ G : Corner L i.s i.v,
      (1 - p) * Hc G.P G.W (G.Z d) ≤ q - p * (2 * L.h - L.x i.v) := by
  let r (t : ℚ) := i.v + d * (t - i.v) / (t - i.s)
  let inv (x : ℚ) := ((x - i.v) * i.s - d * i.v) / (x - i.v - d)
  obtain ⟨T, dis, top⟩ := good (insert i.s (insert i.v (F ∪ F.image inv)))
  have facts (t) (ht : t ∈ T) : i.v ≠ t ∧ i.v ≠ r t ∧ t ∉ F ∧ r t ∉ F ∧
      d * (t - i.v) = (r t - i.v) * (t - i.s) := by
    have ex := disjoint_left.mp dis ht
    simp only [mem_insert, mem_union, not_or] at ex
    have a := sub_ne_zero.mpr ex.1
    have b := sub_ne_zero.mpr ex.2.1
    have key : d * (t - i.v) = (r t - i.v) * (t - i.s) := by
      unfold r
      rw [add_sub_cancel_left, div_mul_cancel₀ _ a]
    refine ⟨Ne.symm ex.2.1, fun e => ?_, ex.2.2.1, fun e => ?_, key⟩
    · rw [← e, sub_self, zero_mul] at key
      exact mul_ne_zero hd b key
    · exact ex.2.2.2 (mem_image.mpr ⟨r t, e, invert hd i.sv key⟩)
  let f (t : T) : Site F :=
    ⟨i.v, t, r t, (facts t t.2).1, (facts t t.2).2.1, i.fv,
      (facts t t.2).2.2.1, (facts t t.2).2.2.2.1⟩
  refine ⟨T.attach.image f, fun L q cap G => G.zbound hp top hd ?_⟩
  intro t ht
  exact ⟨Ne.symm (facts t ht).1, r t, (facts t ht).2.2.2.2,
    cap (f ⟨t, ht⟩) (mem_image_of_mem f (mem_attach T ⟨t, ht⟩))⟩

/-- Upper estimate obtained by solving the linear inequality for the remaining entropy. -/
def roof (p h m q : ℝ) := (q - p * (2 * h - m)) / (1 - p)

open scoped Classical in
theorem plan (good : Available p) (hp : 0 < p) (hp' : p < 1)
    (i : Site F) {c : ℚ} (hc : c ≠ 0) (U : Finset ℚ) (dis : Disjoint U (mask i)) :
    ∃ (S : Finset (Site F)) (T : Finset ℚ), Disjoint T F ∧
      ∀ (L : Family) (m q : ℝ), L.cap T m → (∀ j ∈ S, j.q L ≤ q) →
      ∀ G : Corner L i.s i.v,
      let B := G.inner i.u c
      let n := m + roof p L.h m q - Hc G.P G.W (G.Y i.u c)
      p * B.h ≤ n ∧ B.cap U n := by
  obtain ⟨R, dr, top⟩ := good (mask i)
  let d (r : ℚ) := c * (r - i.s) / (r - i.u)
  have h (r) (hr : r ∈ R ∪ U) : r ≠ i.s ∧ r ≠ i.u ∧ r ∉ F := by
    have b := disjoint_left.mp (disjoint_union_left.mpr ⟨dr, dis⟩) hr
    simpa only [mask, mem_insert, not_or] using b
  have ne (r) (hr : r ∈ R ∪ U) : d r ≠ 0 :=
    div_ne_zero (mul_ne_zero hc (sub_ne_zero.mpr (h r hr).1)) (sub_ne_zero.mpr (h r hr).2.1)
  choose f hf using fun r : ↥(R ∪ U) => primary good hp i (ne r r.2)
  refine ⟨(R ∪ U).attach.biUnion f, insert i.v (R ∪ U),
    disjoint_left.mpr (fun t ht => ?_), ?_⟩
  · rcases mem_insert.mp ht with rfl | ht
    · exact i.fv
    exact (h t ht).2.2
  intro L m q cap qs G B n
  have all (r) (hr : r ∈ R ∪ U) : B.x r ≤ n := by
    have a := hf ⟨r, hr⟩ L q (fun j hj => qs _ (mem_biUnion.mpr
      ⟨⟨r, hr⟩, mem_attach _ _, hj⟩)) G
    have b : Hc G.P G.W (G.Z (d r)) ≤ roof p L.h m q := by
      apply (le_div_iff₀ (by linarith : 0 < 1 - p)).mpr
      linarith only [a, mul_le_mul_of_nonneg_left (cap i.v (mem_insert_self ..)) hp.le]
    exact (G.yread (h r hr).1 (show d r * (r - i.u) = c * (r - i.s) from
      div_mul_cancel₀ _ (sub_ne_zero.mpr (h r hr).2.1))).trans
        (sub_le_sub_right (add_le_add (cap r (mem_insert_of_mem hr)) b) _)
  exact ⟨top B n (fun r hr => all _ (mem_union_left _ hr)), fun r hr =>
      all _ (mem_union_right _ hr)⟩

/-- The polynomial `1 - 4p² + 2p³` governing the iteration. -/
def cubic (p : ℝ) := 1 - 4 * p ^ 2 + 2 * p ^ 3

/-- Interval hypotheses for the elementary estimates in `p`. -/
structure Range (p : ℝ) : Prop where
  lo : 57 / 100 ≤ p
  hi : p ≤ 3 / 5

lemma Range.pos (r : Range p) : 0 < p := by linarith [r.lo]

lemma Range.lt (r : Range p) : p < 1 := by linarith [r.hi]

lemma Range.sq (r : Range p) : 4 / 25 ≤ (1 - p) ^ 2 ∧ (1 - p) ^ 2 ≤ 1 / 5 := by
  constructor <;> nlinarith [r.lo, r.hi]

/-- Set of parameters used by the site. -/
def base (i : Site F) : Finset ℚ := {i.s, i.u, i.v}

lemma base_free (i : Site F) : Disjoint (base i) F := by
  apply disjoint_left.mpr
  intro t ht
  simp only [base, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact i.fs
  · exact i.fu
  exact i.fv

lemma polynomial_order {x y : ℝ} (l : 57 / 100 ≤ x) (le : x ≤ y) (h : y ≤ 3 / 5) :
    cubic y ≤ cubic x := by
  have a : 0 ≤ 4 * (x + y) - 2 * (x ^ 2 + x * y + y ^ 2) := by nlinarith
  unfold cubic
  linarith only [mul_nonneg (sub_nonneg.mpr le) a]

end KatzTao.Adv
