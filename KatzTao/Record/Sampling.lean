module

public import KatzTao.Record.Entropy

@[expose] public section
noncomputable section
namespace C3b
open Finset Real
universe u

variable {Ω G : Type u} [AddCommGroup G]

open scoped Classical in
/-- Uniform sampling of the difference set. -/
def uniform (s : Finset Ω) (h : s.Nonempty) : FinProb Ω where
  supp := s
  w x := if x ∈ s then (s.card : ℝ)⁻¹ else 0
  nonneg := by intro x; split <;> positivity
  total := by
    have e : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
    rw [sum_congr rfl (g := fun _ : Ω => (s.card : ℝ)⁻¹) (fun i hi => by simp [hi])]
    simp [e]
  outside := by intro i hi; simp [hi]

open scoped Classical in
lemma uniform_id (s : Finset Ω) (h : s.Nonempty) : ent (uniform s h) id = log s.card := by
  have he := ent_eq_log_card_uniform (uniform s h) id
  simp only [uniform, image_id] at he
  apply he
  intro x hx
  have hs : s.filter (fun y => y = x) = {x} := by ext i; simp; grind
  simp [FinProb.push, hs, hx]

open scoped Classical in
omit [AddCommGroup G] in
lemma ent_bound (P : FinProb Ω) (f : Ω → G) (s : Finset G) (m : ℕ)
    (hf : ∀ x ∈ P.supp, f x ∈ s) (hs : s.card ≤ m) : ent P f ≤ log m := by
  apply (ent_le_log_card P f).trans
  apply log_le_log
  · exact_mod_cast card_pos.mpr (P.image_nonempty f)
  exact_mod_cast le_trans (card_le_card (image_subset_iff.mpr hf)) hs

end C3b
