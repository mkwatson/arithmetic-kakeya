module

public import KatzTao.Improvement
public import KatzTao.Transfer
public import KatzTao.Green37

@[expose] public section
/-! Finite projection inequalities and the progression bound. -/
noncomputable section
open C3b Real Finset
namespace KatzTao.Adv.Path
open Flow AP

lemma half : Available (1 / 2) := by
  intro F
  obtain ⟨i⟩ := site_exists F
  refine ⟨base i, base_free i, ?_⟩
  intro L m cap
  have f : Factors L.P L.D (L.X i.s ⋈ₑ L.X i.u) := by
    intro a _ b _ e
    obtain ⟨es, eu⟩ := Prod.mk.inj e
    apply mul_left_cancel₀ (show (i.s : ℝ) - i.u ≠ 0 by exact_mod_cast sub_ne_zero.mpr i.su)
    unfold Family.X pos at es eu
    linarith only [es, eu]
  have h : L.h ≤ L.x i.s + L.x i.u := (cmono L.W f).trans (csub _ _ _ _)
  linarith only [h, cap i.s (by simp [base]), cap i.u (by simp [base])]

lemma seed57 : Available (57 / 100) := by
  intro F
  let P (_ : Site F) (L : Family) (m : ℝ) := (57 / 100) * L.h ≤ m
  have test (i : Site F) : ∃ S : Finset (Site F), Need F (fun L m =>
      (∀ j ∈ S, j.q L ≤ i.q L + eps * L.h) → P i L m) := by
    obtain ⟨S, A, dis, run⟩ := plan half (by norm_num) (by norm_num) i
      (one_ne_zero : (1 : ℚ) ≠ 0) ∅ (disjoint_empty_left _)
    have cp : Need F (fun L m => L.cap A m) := ⟨A, dis, fun _ _ a => a⟩
    refine ⟨S, ((Need.atSite i).both cp).mono ?_⟩
    intro L m a mx
    obtain ⟨G⟩ := corner L i.s i.v
    have top := (run L m _ a.2 mx G).1
    have b := csub G.P G.W (G.X i.u) (G.Y i.u 1)
    rw [G.entropy_projection] at b
    unfold P
    unfold roof eps Site.q at top
    norm_num at top
    linarith only [top, b, G.joint i.u 1 one_ne_zero, G.full i.u 1 i.sv one_ne_zero,
      L.q_le i.s i.u i.v, L.h_nonneg, a.1 i.s (by simp [base]), a.1 i.u (by simp [base]),
      a.1 i.v (by simp [base])]
  obtain ⟨_, U, d, run⟩ := peak F P test
  obtain ⟨S, e, ok⟩ := half F
  refine ⟨U ∪ S, disjoint_union_left.mpr ⟨d, e⟩, ?_⟩
  intro L m cap
  have low := ok L m (fun _ ht => cap _ (mem_union_right _ ht))
  rcases L.h_nonneg.eq_or_lt with zero | pos
  · rw [← zero, mul_zero] at low ⊢
    exact low
  rcases le_total m (2 * L.h) with sm | lg
  · exact (run L m (fun _ ht => cap _ (mem_union_left _ ht)) pos sm).choose_spec.2
  linarith only [lg, pos]

lemma bootstrap {p : ℝ} (good : Available p) (l : 57 / 100 ≤ p) (u : p ≤ start) :
    Available (p + 1 / 10000000) := by
  have r : Range p := ⟨l, u.trans (by unfold start; norm_num)⟩
  have cf : 7 / 10 ^ 7 ≤ cubic p := (show 7 / 10 ^ 7 ≤
      cubic start by unfold cubic start; norm_num).trans
    (polynomial_order l u (by unfold start; norm_num))
  intro F
  let P (i : Site F) (L : Family) (m : ℝ) := (p + 1 / 10000000) * L.h ≤ m
  have test (i : Site F) : ∃ S : Finset (Site F), Need F (fun L m =>
      (∀ j ∈ S, j.q L ≤ i.q L + eps * L.h) → P i L m) := by
    obtain ⟨S, A, dis, run⟩ := plan good r.pos r.lt i (one_ne_zero : (1 : ℚ) ≠ 0) ∅
        (disjoint_empty_left _)
    have cp : Need F (fun L m => L.cap A m) := ⟨A, dis, fun _ _ a => a⟩
    refine ⟨S, ((Need.atSite i).both cp).mono ?_⟩
    intro L m a mx
    obtain ⟨G⟩ := corner L i.s i.v
    have t := pay r a.1 G one_ne_zero (run L m _ a.2 mx G).1
    rw [allowance_eq r i L m] at t
    have lo : L.h - loss i L m ≤ Hc G.P G.W (G.Y i.u 1) := by
      have b := csub G.P G.W (G.X i.u) (G.Y i.u 1)
      rw [G.entropy_projection] at b
      unfold loss Site.q
      linarith only [G.joint i.u 1 one_ne_zero, b, a.1 i.u (by simp [base]),
          a.1 i.v (by simp [base])]
    have g := (le_div_iff₀ (pow_pos (sub_pos.mpr r.lt) 2)).mp
      (sub_le_iff_le_add'.mpr (lo.trans t))
    unfold P
    by_contra! bad
    have k : 0 < 3 + 2 * p - 2 * p ^ 2 := by nlinarith [r.pos, r.lt]
    have c : 3 + 2 * p - 2 * p ^ 2 ≤ 7 / 2 := by nlinarith [sq_nonneg (2 * p - 1)]
    unfold slack eps at g
    linarith only [mul_lt_mul_of_pos_left bad k, g, L.h_nonneg,
        mul_le_mul_of_nonneg_right c L.h_nonneg,
      mul_le_mul_of_nonneg_right cf L.h_nonneg, mul_le_mul_of_nonneg_right r.sq.2
        (loss_nonneg a.1), loss_nonneg a.1]
  obtain ⟨_, U, d, run⟩ := peak F P test
  obtain ⟨S, e, ok⟩ := good F
  refine ⟨U ∪ S, disjoint_union_left.mpr ⟨d, e⟩, ?_⟩
  intro L m cap
  have low := ok L m (fun _ ht => cap _ (mem_union_right _ ht))
  rcases L.h_nonneg.eq_or_lt with zero | pos
  · rw [← zero, mul_zero] at low ⊢
    exact low
  rcases le_total m (2 * L.h) with sm | lg
  · exact (run L m (fun _ ht => cap _ (mem_union_left _ ht)) pos sm).choose_spec.2
  linarith only [lg, pos, mul_le_mul_of_nonneg_right r.hi pos.le]

theorem start_available : Available start := by
  have base : Available (57 / 100) := seed57
  have it (n : ℕ) (hn : n ≤ 269680) : Available (57 / 100 + (n : ℝ) / 10000000) := by
    induction n with
    | zero => simpa using base
    | succ n ih =>
      have l : 57 / 100 ≤ 57 / 100 + (n : ℝ) / 10000000 := le_add_of_nonneg_right (by positivity)
      have u : 57 / 100 + (n : ℝ) / 10000000 ≤ start := by
        unfold start
        linarith only [show (n : ℝ) ≤ 269680 by exact_mod_cast (show n ≤ 269680 by omega)]
      rw [Nat.cast_succ, add_div, ← add_assoc]
      exact bootstrap (ih (by omega)) l u
  exact available_le (it 269680 le_rfl) (by unfold start; norm_num)

theorem below_fixed {p : ℝ} (z : Zone p) (hr : 0 < residual p) : Available p := by
  let step := residual p / 4
  have ps : 0 < step := by unfold step; positivity
  have reach (n : ℕ) : Available p ∨ Available (start + (n : ℝ) * step) := by
    induction n with
    | zero => right; simpa using start_available
    | succ n ih =>
      rcases ih with a | a
      · exact Or.inl a
      let x := start + (n : ℝ) * step
      rcases le_or_gt p x with h | h
      · exact Or.inl (available_le a h)
      have zone : Zone x := ⟨le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) ps.le), h.le.trans z.hi⟩
      have gain : step ≤ residual x / (3 + 2 * x - 2 * x ^ 2) := by
        apply (le_div_iff₀ (by linarith [zone.denom.1] : 0 < 3 + 2 * x - 2 * x ^ 2)).mpr
        have eq : 4 * step = residual p := by unfold step; ring
        linarith only [eq, residual_order zone z h, mul_le_mul_of_nonneg_right zone.denom.2 ps.le]
      right
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact available_le (improve a zone) (add_le_add le_rfl gain)
  obtain ⟨n, h⟩ := exists_nat_gt ((p - start) / step)
  rcases reach n with a | a
  · exact a
  exact available_le a (by linarith only [(div_lt_iff₀ ps).mp h])

theorem power : Available ((2849 : ℝ) / 4772) :=
  below_fixed target_zone (by unfold residual cubic budgetY eps; norm_num)

theorem comparison :
    (40 : ℝ) / 67 < 2849 / 4772 ∧ (4772 : ℝ) / 2849 + 1 / 38000 < 67 / 40 ∧
      cubic (2849 / 4772) < 0 := by unfold cubic; norm_num

theorem rule : ∃ k : ℕ, 0 < k ∧ Rule k 2849 4772 :=
  available_rule (by decide) (by push_cast; exact power)

theorem graph :
    ∃ k : ℕ, 0 < k ∧ ∀ (E : Finset (ℝ × ℝ)) (M : ℕ),
      (∀ j : ℕ, j < k → (E.image (fun p => p.1 + (j : ℝ) * p.2)).card ≤ M) →
      (E.image Prod.snd).card ^ 2849 ≤ M ^ 4772 := by
  obtain ⟨k, h, r⟩ := rule
  exact ⟨k, h, r.graph h (by decide)⟩

/-- The integer formulation with the designated output x-y. -/
theorem arithmetic :
    ∃ X : Finset (ℤ × ℤ), (0, 0) ∈ X ∧ (∀ v ∈ X, v ≠ (0, 0) → v.1 + v.2 ≠ 0) ∧
      ∀ (E : Finset (ℤ × ℤ)) (M : ℕ),
        (∀ v ∈ X, (E.image (fun p => v.1 * p.1 + v.2 * p.2)).card ≤ M) →
        (E.image (fun p => p.1 - p.2)).card ^ 2849 ≤ M ^ 4772 := by
  obtain ⟨k, _, g⟩ := graph
  let f (j : ℕ) : ℤ × ℤ := (j, 1 - j)
  refine ⟨insert (0, 0) ((range k).image f), mem_insert_self .., ?_, ?_⟩
  · intro v hv nz
    obtain ⟨j, _, rfl⟩ := mem_image.mp ((mem_insert.mp hv).resolve_left nz)
    simp [f]
  intro E M cap
  let B (p : ℤ × ℤ) : ℝ × ℝ := (p.2, ((p.1 - p.2 : ℤ) : ℝ))
  have bound := g (E.image B) M (by
    intro j hj
    let t (p : ℤ × ℤ) := (f j).1 * p.1 + (f j).2 * p.2
    have c : (E.image t).card ≤ M :=
      cap (f j) (mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr hj)))
    have u : (E.image B).image (fun p => p.1 + (j : ℝ) * p.2) = (E.image t).image (fun z : ℤ =>
        (z : ℝ)) := by
      rw [image_image, image_image]
      apply image_congr
      intro p _
      simp only [Function.comp_apply, B, t, f]
      push_cast
      ring
    rw [u]
    exact card_image_le.trans c)
  have eq : (E.image B).image Prod.snd = (E.image (fun p => p.1 - p.2)).image (fun z : ℤ =>
      (z : ℝ)) := by
    rw [image_image, image_image]
    rfl
  have card : ((E.image B).image Prod.snd).card = (E.image (fun p => p.1 - p.2)).card := by
    rw [eq, card_image_of_injective _ Int.cast_injective]
  exact (congrArg (fun n : ℕ => n ^ 2849) card.symm).le.trans bound

end KatzTao.Adv.Path

namespace Green37
open KatzTao.Adv.Path KatzTao.AP
open Filter
open scoped Asymptotics

theorem newton_bound :
    ∃ r : ℕ, 0 < r ∧ ∀ k ≥ r, ∀ N : ℕ, 0 < N →
      (2 * (N : ℝ) + 1) ^ ((2849 : ℝ) / 4772) + ((k - r : ℕ) : ℝ) ≤ (m N k : ℝ) := by
  obtain ⟨r, hr, h⟩ := rule
  refine ⟨r, hr, fun k hk N hn => ?_⟩
  simpa only [Nat.cast_ofNat] using lower_real h (by decide) hn hr hk

theorem newton_asymptotic :
    ∃ r : ℕ, ∀ k ≥ r, (fun N : ℕ => (N : ℝ) ^ ((2849 : ℝ) / 4772)) =O[atTop] fun N => (m N k : ℝ) :=
        by
  obtain ⟨r, hr, h⟩ := rule
  refine ⟨r, fun k hk => ?_⟩
  simpa only [Nat.cast_ofNat] using lower_bigO h (by decide) hr hk

end Green37
