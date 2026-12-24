module

public import KatzTao.Join

@[expose] public section
/-! Entropy inequalities for equally spaced observation times. -/
noncomputable section
open C3b Real Finset
namespace KatzTao.AP
open Flow

variable {Ω : Type} {P : FinProb Ω} {A D : Ω → ℝ} {m s : ℝ}

/-- Conditional entropy of an observation given `Z`. -/
def Hc {α β : Type} (P : FinProb Ω) (Z : Ω → β) (f : Ω → α) :=
  ent P (f ⋈ₑ Z) - ent P Z

/-- A line is encoded by the intercept A and direction D. -/
def pos (A D : Ω → ℝ) (t : ℝ) (i : Ω) := A i + t * D i

/-- The entropy of the reading at `t` is at most `m`. -/
def Small (P : FinProb Ω) (A D : Ω → ℝ) (t m : ℝ) := ent P (pos A D t) ≤ m

/-- All observation times from zero to k-1, with a common entropy cap. -/
def Band (P : FinProb Ω) (A D : Ω → ℝ) (k : ℕ) (m : ℝ) :=
  ∀ i : ℕ, i < k → Small P A D i m

/-- The entropy implication with integer coefficients `a` and `b` for a band of length `k`. -/
def Rule (k a b : ℕ) : Prop :=
  ∀ {Ω : Type} {P : FinProb Ω} {A D : Ω → ℝ} {m : ℝ}, Factors P A D →
    Band P A D k m → (a : ℝ) * ent P D ≤ (b : ℝ) * m

lemma translate (inj : Factors P A D) (t : ℝ) : Factors P (pos A D t) D := by
  intro i hi j hj e
  unfold pos
  rw [e, inj i hi j hj e]

end KatzTao.AP
