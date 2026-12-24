module

public import KatzTao.Sample
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
/-! Newton coefficients give successively longer evaluation sums. -/
noncomputable section
open C3b Real Finset
namespace KatzTao.Adv.Path
open Flow AP Polynomial

variable {Ω Γ E : Type} {P : FinProb Ω} {W : Ω → E}
  {A D : Ω → ℝ} {w : ℕ → ℚ}

/-- Newton weight at `x` formed from the first `j` nodes. -/
def wt (w : ℕ → ℚ) (x : ℚ) (j : ℕ) := ∏ i ∈ range j, (x - w i)

/-- Newton basis polynomial for the given sequence of nodes. -/
def basis (w : ℕ → ℚ) : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => basis w n * X - C (w n : ℝ) * basis w n

lemma degC (a : ℝ) (p : Polynomial ℝ) : (C a * p).natDegree ≤ p.natDegree :=
  (natDegree_mul_le).trans (by simp)

lemma degX (p : Polynomial ℝ) : (p * X).natDegree ≤ p.natDegree + 1 :=
  (natDegree_mul_le).trans (by simp)

lemma triangular (w : ℕ → ℚ) (n : ℕ) :
    (basis w n).natDegree ≤ n ∧ (basis w n).coeff n = 1 := by
  induction n with
  | zero => simp [basis]
  | succ n ih =>
    rw [basis]
    refine ⟨natDegree_sub_le _ _ |>.trans (max_le ((degX _).trans (Nat.succ_le_succ ih.1))
      (Nat.le.step ((degC _ _).trans ih.1))), ?_⟩
    rw [coeff_sub, coeff_mul_X, ih.2, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ih.1 (Nat.lt_succ_self _))]
    simp

lemma basis_eval (w : ℕ → ℚ) (x : ℚ) (n : ℕ) :
    (basis w n).eval (x : ℝ) = (wt w x n : ℝ) := by
  induction n with
  | zero => simp [basis, wt]
  | succ n ih =>
    rw [basis, eval_sub, eval_mul, eval_mul, eval_X, eval_C, ih]
    unfold wt
    rw [prod_range_succ, Rat.cast_mul, Rat.cast_sub]
    ring

/-- Interpolating polynomial obtained by successively adding Newton terms. -/
def poly (w : ℕ → ℚ) (a d : ℕ → ℝ) : ℕ → Polynomial ℝ
  | 0 => 0
  | n + 1 => poly w a d n + (C (a n) * basis w n + C (d n) * (basis w n * X))

lemma degree_poly (w : ℕ → ℚ) (a d : ℕ → ℝ) (n : ℕ) : (poly w a d n).natDegree ≤ n := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    have t := (triangular w n).1
    rw [poly]
    exact natDegree_add_le _ _ |>.trans (max_le (Nat.le.step ih)
      ((natDegree_add_le _ _).trans (max_le (Nat.le.step ((degC _ _).trans t))
        ((degC _ _).trans ((degX _).trans (Nat.succ_le_succ t))))))

lemma last_coeff (w : ℕ → ℚ) (a d : ℕ → ℝ) (n : ℕ) :
    (poly w a d (n + 1)).coeff (n + 1) = d n := by
  have g := triangular w n
  rw [poly, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_mul_X, g.2,
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (degree_poly w a d n) (Nat.lt_succ_self n)),
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt g.1 (Nat.lt_succ_self n))]
  ring

lemma recover_poly {a d b e : ℕ → ℝ} {n : ℕ} (det : ∀ j < n, d j = e j → a j = b j)
    (eq : poly w a d n = poly w b e n) : ∀ j < n, d j = e j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have l := congrArg (fun P : Polynomial ℝ => P.coeff (n + 1)) eq
    simp only [last_coeff] at l
    have top := det n (by omega) l
    simp only [poly, l, top] at eq
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | h
    · exact l
    exact ih (fun i hi => det i (by omega)) (add_right_cancel eq) j h

lemma poly_eval (w : ℕ → ℚ) (A D : Ω → ℝ) (f : ℕ → Γ → Ω) (i : Γ) (n : ℕ) (t : ℚ) :
    (poly w (fun j => A (f j i)) (fun j => D (f j i)) n).eval (t : ℝ) =
      mix f n (wt w t) (pos A D t) i := by
  induction n with
  | zero => simp [poly, mix]
  | succ n ih =>
    rw [poly, eval_add, ih, mix_next]
    simp only [eval_add, eval_mul, eval_C, eval_X, basis_eval, pos]
    ring

/-- Number of terms retained at index `i`, capped at seven. -/
def terms (i : ℕ) := min (i + 1) 7

/-- Newton weights occurring in the truncated evaluation at the current node. -/
def scalars (w : ℕ → ℚ) (i : ℕ) := (range (terms i)).image (wt w (w i))

lemma sparse (w : ℕ → ℚ) (U : Ω → ℝ) (f : ℕ → Γ → Ω) (i : ℕ) :
    mix f 7 (wt w (w i)) U = mix f (terms i) (wt w (w i)) U := by
  ext x
  symm
  refine sum_subset (range_mono (min_le_right _ _)) ?_
  intro j hj hn
  simp only [mem_range, terms, not_lt] at hj hn
  have z : wt w (w i) j = 0 := prod_eq_zero (mem_range.mpr (show i < j by omega)) (sub_self _)
  simp [z]

/-- The nodes through index `n` are pairwise distinct. -/
def Distinct (w : ℕ → ℚ) (n : ℕ) := ∀ i ≤ n, ∀ j < i, w i ≠ w j

lemma nonzero {n : ℕ} (h : Distinct w n) {i : ℕ} (hi : i ≤ n) :
    ∀ a ∈ scalars w i, a ≠ 0 := by
  intro a ha
  obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
  have e := mem_range.mp hj
  unfold terms at e
  exact prod_ne_zero_iff.mpr (fun k hk => sub_ne_zero.mpr (h i hi k (by
    have t := mem_range.mp hk
    omega)))

end KatzTao.Adv.Path
