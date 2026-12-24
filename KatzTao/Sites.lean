module

public import KatzTao.Newton

@[expose] public section
/-! At time i the Newton coefficients need only the earlier times. -/
noncomputable section
open C3b Real Finset
namespace KatzTao.Adv.Path
open Flow AP

variable {p : ℝ}

/-- Replace the next node in the sequence by `t`. -/
def extend (w : ℕ → ℚ) (n : ℕ) (t : ℚ) : ℕ → ℚ :=
  fun i => if i = n + 1 then t else w i

lemma extend_old (w : ℕ → ℚ) {i n : ℕ} (hi : i ≤ n) (t : ℚ) :
    extend w n t i = w i := by simp [extend, show i ≠ n + 1 by omega]

lemma extend_distinct (w : ℕ → ℚ) (n : ℕ) (t : ℚ)
    (d : Distinct w n) (fresh : t ∉ (range (n + 1)).image w) : Distinct (extend w n t) (n + 1) := by
  intro i hi j hj
  rw [extend_old w (by omega : j ≤ n)]
  rcases Nat.eq_or_lt_of_le hi with rfl | h
  · simp only [extend, ite_true]
    exact fun e => fresh (mem_image.mpr ⟨j, mem_range.mpr hj, e.symm⟩)
  rw [extend_old w (by omega : i ≤ n)]
  exact d _ (by omega) _ hj

lemma extend_scalars (w : ℕ → ℚ) {i n : ℕ} (hi : i ≤ n) (t : ℚ) :
    scalars (extend w n t) i = scalars w i := by
  unfold scalars
  rw [extend_old w hi]
  apply image_congr
  intro j hj
  have e := mem_range.mp hj
  unfold terms at e
  apply prod_congr rfl
  intro l hl
  have h := mem_range.mp hl
  rw [extend_old w (by omega : l ≤ n)]

/-- Distinct nodes satisfying the reading bounds and the required extension conditions. -/
def Picked (L : Family) (m : ℝ) (w : ℕ → ℚ) (n : ℕ) : Prop :=
  Distinct w n ∧ L.x (w 0) ≤ m ∧
    ∀ i, 0 < i → i ≤ n → Nonempty (Ticket L (w i) (scalars w i))

open scoped Classical in
theorem series (F : Finset ℚ) (n : ℕ) (good : Available p) (z : Zone p) :
    ∃ S : Finset (ℕ → ℚ), Need F (fun L m => 0 < L.h → p * L.h ≤ m → m ≤ T p * L.h →
      ∃ w ∈ S, Picked L m w n) := by
  induction n with
  | zero =>
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset F
    let w := fun _ : ℕ => t
    refine ⟨{w}, {t}, disjoint_singleton_left.mpr ht, fun L m cap _ _ _ =>
      ⟨w, mem_singleton_self _, ?_, cap t (mem_singleton_self _), ?_⟩⟩
    · intro i hi j hj
      omega
    intro i hi h
    omega
  | succ n ih =>
    obtain ⟨S, h⟩ := ih
    let J := S.filter (fun w => Distinct w n)
    let ban (w : ℕ → ℚ) := F ∪ (range (n + 1)).image w
    let C (w : ℕ → ℚ) (t : ℚ) := scalars (extend w n t) (n + 1)
    have valid (w : J) (t : ℚ) (ht : t ∉ ban w) : ∀ a ∈ C w t, a ≠ 0 := by
      have d := (mem_filter.mp w.2).2
      exact nonzero (extend_distinct w n t d (fun e => ht (mem_union_right _ e))) le_rfl
    choose D a using fun w : J => exists_ticket (ban w) (C w) (valid w) good z
    let add (w : J) := (D w).image (extend w n)
    refine ⟨J.attach.biUnion add, (h.both (Need.many J.attach
      (fun w _ => (a w).weaken (show F ⊆ ban w from subset_union_left)))).mono ?_⟩
    intro L m j pos lo up
    obtain ⟨w, hw, d, b, k⟩ := j.1 pos lo up
    let r : J := ⟨w, mem_filter.mpr ⟨hw, d⟩⟩
    obtain ⟨t, ht, free, use⟩ := j.2 r (mem_attach ..) pos lo up
    refine ⟨extend w n t, mem_biUnion.mpr ⟨r, mem_attach .., mem_image_of_mem _ ht⟩,
      extend_distinct w n t d (fun e => free (mem_union_right _ e)), ?_, ?_⟩
    · rw [extend_old w (Nat.zero_le n)]
      exact b
    intro i hi hn
    rcases Nat.eq_or_lt_of_le hn with rfl | lt
    · rw [show extend w n t (n + 1) = t by simp [extend]]
      exact use
    have l : i ≤ n := by omega
    rw [extend_old w l, extend_scalars w l]
    exact k i hi l

end KatzTao.Adv.Path
