module

public import KatzTao.Record.Entropy

@[expose] public section
/-! Conditional products of two different finite laws. The mass calculation
extends the self-copy in Record/Entropy.lean (see Record/LICENSE). -/
noncomputable section
open Finset Real C3b
namespace KatzTao.Flow

variable {Ω Λ α β γ δ : Type} {P : FinProb Ω} {Q : FinProb Λ}
  {z : Ω → γ} {w : Λ → γ} {f : Ω → α} {g : Λ → β}

/-- Pair two observations on a common sample space. -/
abbrev pair (f : Ω → α) (g : Ω → β) (x : Ω) := (f x, g x)
/-- Joint observation on the same probability space. -/
infixr:65 " ⋈ₑ " => pair

lemma sub (P : FinProb Ω) (u : Ω → α) (v : Ω → β) :
    ent P (u ⋈ₑ v) ≤ ent P u + ent P v := by
  have h := ent_submod (P := P) (z := fun _ => (0 : ℕ)) (f := u) (g := v)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
  rw [ent_const, sub_zero, sub_nonneg] at h
  exact h

lemma shared {u : Ω → α} {v : Ω → β} {t : Ω → δ}
    (hu : Factors P z u) (hv : Factors P z v) (ht : Factors P t (u ⋈ₑ v)) :
    ent P t + ent P z ≤ ent P u + ent P v := by
  have h : 0 ≤ ent P u + ent P v - ent P z - ent P (u ⋈ₑ v) := ent_submod hu hv
  linarith only [h, ent_le_of_factor ht]

lemma chain {Ξ : Type} {R : FinProb Ξ} {j : Λ → α} {k : Ξ → α}
    (a : SameLaw P f Q j) (b : SameLaw Q j R k) : SameLaw P f R k :=
  fun t => (a t).trans (b t)

lemma lawEq {j : Λ → α} {k : Ω → α} (e : ∀ p ∈ P.supp, k p = f p)
    (a : SameLaw P f Q j) : SameLaw P k Q j :=
  fun t => (P.avg_congr fun i hi => congrArg t (e i hi)).trans (a t)

open scoped Classical in
private lemma pushEq (h : SameLaw P z Q w) (x : γ) : P.push z x = Q.push w x := by
  rw [P.push_indicator, Q.push_indicator]
  exact h (fun y => if y = x then 1 else 0)

open scoped Classical in
private def weight (P : FinProb Ω) (Q : FinProb Λ) (z : Ω → γ) (w : Λ → γ) (p : Ω × Λ) :=
  if w p.2 = z p.1 then P.w p.1 * Q.w p.2 / P.push z (z p.1) else 0

private lemma leftSum (h : SameLaw P z Q w) (x : Ω) (hx : x ∈ P.supp) :
    ∑ y ∈ Q.supp, weight P Q z w (x, y) = P.w x := by
  simp only [weight, ← sum_filter, div_eq_mul_inv, ← sum_mul, ← mul_sum]
  rw [← div_eq_mul_inv]
  change P.w x * Q.push w (z x) / _ = _
  rw [← pushEq h]
  rcases (P.nonneg x).eq_or_lt with e | e
  · rw [← e, zero_mul, zero_div]
  exact mul_div_cancel_right₀ _ (P.push_pos z x hx e).ne'

private lemma rightSum (h : SameLaw P z Q w) (y : Λ) (hy : y ∈ Q.supp) :
    ∑ x ∈ P.supp, weight P Q z w (x, y) = Q.w y := by
  refine Eq.trans ?_ (leftSum (P := Q) (Q := P) (z := w) (w := z) (fun t => (h t).symm) y hy)
  apply sum_congr rfl
  intro x _
  by_cases e : w y = z x
  · simp [weight, e, pushEq h, mul_comm]
  simp [weight, e, Ne.symm e]

open scoped Classical in
private def prodLaw (h : SameLaw P z Q w) : FinProb (Ω × Λ) where
  supp := (P.supp ×ˢ Q.supp).filter fun p => w p.2 = z p.1
  w := weight P Q z w
  nonneg := by
    intro p
    unfold weight
    split
    · exact div_nonneg (mul_nonneg (P.nonneg _) (Q.nonneg _)) (P.push_nonneg _ _)
    exact le_rfl
  total := by
    rw [sum_filter]
    have hh (p : Ω × Λ) : (if w p.2 = z p.1 then weight P Q z w p else 0) = weight P Q z w p := by
      unfold weight; split <;> rfl
    simp only [hh]
    change ∑ p ∈ P.supp ×ˢ Q.supp, weight P Q z w p = _
    rw [sum_product, ← P.total]
    exact sum_congr rfl (leftSum h)
  outside := by
    intro p hp
    unfold weight
    split
    next e =>
      by_cases a : p.1 ∈ P.supp
      · have b : p.2 ∉ Q.supp := fun b => hp (mem_filter.mpr ⟨mem_product.mpr ⟨a, b⟩, e⟩)
        simp [Q.outside _ b]
      simp [P.outside _ a]
    rfl

private lemma prodAvg (h : SameLaw P z Q w) (t : Ω × Λ → ℝ) : (prodLaw h).avg t =
    ∑ x ∈ P.supp, ∑ y ∈ Q.supp, weight P Q z w (x, y) * t (x, y) := by
  simp only [prodLaw, FinProb.avg, sum_filter, sum_product]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  unfold weight; split <;> simp

/-- A coupling with the prescribed marginals that identifies the common observations. -/
structure Glue (P : FinProb Ω) (Q : FinProb Λ) (z : Ω → γ) (w : Λ → γ)
    (R : FinProb (Ω × Λ)) : Prop where
  mem : ∀ p ∈ R.supp, p.1 ∈ P.supp ∧ p.2 ∈ Q.supp ∧ w p.2 = z p.1
  left : SameLaw R Prod.fst P id
  right : SameLaw R Prod.snd Q id
  joint : ∀ {α β : Type} (f : Ω → α) (g : Λ → β), Factors P z f → Factors Q w g →
    ∀ x ∈ P.supp, ∀ y ∈ Q.supp, w y = z x →
    R.push (fun p => (f p.1, g p.2)) (f x, g y) =
      P.push f (f x) * Q.push g (g y) / P.push z (z x)

open scoped Classical in
theorem glue (h : SameLaw P z Q w) : ∃ R, Glue P Q z w R := by
  refine ⟨prodLaw h, ?_, ?_, ?_, ?_⟩
  · simp [prodLaw, and_assoc]
  · intro t
    rw [prodAvg]
    apply sum_congr rfl
    intro x hx
    simp only [← sum_mul, leftSum h x hx, id_eq]
  · intro t
    rw [prodAvg, sum_comm]
    apply sum_congr rfl
    intro y hy
    simp only [← sum_mul, rightSum h y hy, id_eq]
  · intro α β f g hf hg x hx y hy hz
    rw [FinProb.push_indicator, prodAvg]
    rw [FinProb.push, FinProb.push, sum_filter, sum_filter, sum_mul]
    simp only [mul_sum, div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    by_cases a : f i = f x
    · by_cases b : g j = g y
      · simp [weight, a, b, hf i hi x hx a, hg j hj y hy b, hz, div_eq_mul_inv]
      simp [b]
    simp [a]

variable {R : FinProb (Ω × Λ)}
lemma Glue.entL (h : Glue P Q z w R) (f : Ω → α) : ent R (fun p => f p.1) = ent P f :=
  ent_eq_of_same_law (h.left.map f)

lemma Glue.entR (h : Glue P Q z w R) (g : Λ → β) : ent R (fun p => g p.2) = ent Q g :=
  ent_eq_of_same_law (h.right.map g)

lemma Glue.ci (h : Glue P Q z w R) (hf : Factors P z f) (hg : Factors Q w g) :
    ent P f + ent Q g - ent P z - ent R (fun p => (f p.1, g p.2)) = 0 := by
  rw [ent_avg, ent_avg, ent_avg, ent_avg]
  have hl (t : Ω → ℝ) : P.avg t = R.avg (fun p => t p.1) := (h.left t).symm
  have hr (t : Λ → ℝ) : Q.avg t = R.avg (fun p => t p.2) := (h.right t).symm
  rw [hl (fun x => -log (P.push f (f x))), hr (fun x => -log (Q.push g (g x))),
    hl (fun x => -log (P.push z (z x))), ← R.avg_add, ← R.avg_sub, sub_eq_zero]
  apply le_antisymm <;> apply R.avg_mono <;> intro p hp hq
  all_goals
    obtain ⟨a, b, c⟩ := h.mem p hp
    have he := h.joint f g hf hg _ a _ b c
    have ht := R.push_pos (fun p => (f p.1, g p.2)) p hp hq
    rw [he] at ht
    have ha : P.push f (f p.1) ≠ 0 := by intro e; simp [e] at ht
    have hb : Q.push g (g p.2) ≠ 0 := by intro e; simp [e] at ht
    have hc : P.push z (z p.1) ≠ 0 := by intro e; simp [e] at ht
    simp only [he, log_div (mul_ne_zero ha hb) hc, log_mul ha hb]
    linarith

end KatzTao.Flow
