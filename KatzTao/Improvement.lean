module

public import KatzTao.Evaluation
public import KatzTao.Sites

@[expose] public section
/-! Seven directions and eight evaluations. -/
noncomputable section
open C3b Real Finset
namespace KatzTao.Adv.Path
open Flow AP

variable {L : Family} {w : ℕ → ℚ} {m p : ℝ}

/-- Indices one through seven for the final estimate. -/
def tail : Finset ℕ := (range 8).erase 0

lemma counts : tail.card = 7 ∧ ∑ j ∈ tail, terms j = 34 := by decide

set_option maxHeartbeats 600000

theorem incompatible (pos : 0 < L.h) (up : m ≤ 597025 / 10 ^ 6 * L.h)
    (sel : Picked L m w 7) : False := by
  have ht (i : ℕ) (hi : i ∈ tail) : 0 < i ∧ i ≤ 7 := by
    obtain ⟨a, b⟩ := mem_erase.mp hi
    have e := mem_range.mp b
    omega
  obtain ⟨B⟩ := pack (w := w) (C := scalars w) tail (fun i hi =>
    sel.2.2 i (ht i hi).1 (ht i hi).2)
  obtain ⟨R⟩ := sample B.P B.M 7 le_rfl
  let V j := L.W (B.f j)
  let A j := L.A (B.f j)
  let D j := L.D (B.f j)
  let X i := AP.pos A D (w i)
  let U j := B.M (R.b j)
  let cost i := Hc R.Q U (mix R.f 7 (wt w (w i)) (X i))
  have det : Factors B.P A D := fun _ hi _ hj => L.det _ (B.mem _ hi) _ (B.mem _ hj)
  have whole : 7 * Hc B.P B.M D ≤ ∑ i ∈ range 8, cost i := interpolate7 R det sel.1
  have first : cost 0 ≤ m := by
    have eq : mix R.f (terms 0) (wt w (w 0)) (X 0) = fun j => X 0 (R.f 0 j) := by
      ext j
      simp [terms, mix, wt]
    unfold cost
    rw [sparse, eq]
    refine (R.first (X 0) (by decide)).le.trans ((cdrop _ B.fac).trans ?_)
    exact (pull (W := L.W) (V := V) B.law (fun _ _ => rfl) (L.X (w 0))).le.trans sel.2.1
  have part (i) (hi : i ∈ tail) : cost i + 7 * B.d i ≤ width * L.h + (terms i : ℝ) * (rate * L.h) :=
    readSum R (ht i hi).1 (translate det (w i)) (B.ok i hi)
  have l := sum_le_sum part
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul,
    ← Nat.cast_sum, counts.1, counts.2, Nat.cast_ofNat, Nat.cast_ofNat] at l
  have loss : L.h - Hc B.P B.M D ≤ ∑ i ∈ tail, B.d i := B.cost
  have eq : cost 0 + ∑ i ∈ tail, cost i = ∑ i ∈ range 8, cost i :=
    add_sum_erase _ _ (by decide : 0 ∈ range 8)
  unfold width rate at l
  linarith only [l, loss, whole, eq, first, pos, up]

theorem improve (good : Available p) (z : Zone p) : Available (T p) := by
  intro F
  obtain ⟨S, ds, hs⟩ := good F
  obtain ⟨_, U, du, run⟩ := series F 7 good z
  refine ⟨S ∪ U, disjoint_union_left.mpr ⟨ds, du⟩, ?_⟩
  intro L m cap
  have l := hs L m (fun t ht => cap t (mem_union_left _ ht))
  by_contra! bad
  have pos : 0 < L.h := lt_of_le_of_ne L.h_nonneg (fun e => by
    rw [← e, mul_zero] at bad l
    exact bad.not_ge l)
  obtain ⟨w, _, sel⟩ := run L m (fun t ht => cap t (mem_union_right _ ht)) pos l bad.le
  exact incompatible pos (bad.le.trans (mul_le_mul_of_nonneg_right z.bounds.2.2 pos.le)) sel

lemma target_zone : Zone target := by
  constructor <;> unfold target <;> try unfold upper
  all_goals norm_num

lemma residual_order {x y : ℝ} (a : Zone x) (b : Zone y) (lt : x < y) :
    residual y < residual x := by
  unfold residual budgetY
  linarith only [lt, polynomial_order a.range.lo lt.le b.range.hi]

end KatzTao.Adv.Path
