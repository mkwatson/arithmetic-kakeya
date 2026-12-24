module

public import KatzTao.Chain

@[expose] public section
/-! Lifting conditional information along one observed position. -/
noncomputable section
open C3b Real Finset
namespace KatzTao.Adv
open Flow AP
variable {Ω Λ E A B C : Type} {P : FinProb Ω} {Q : FinProb Λ}
  {W : Ω → E} {U : Ω → A} {V : Ω → B} {X : Ω → ℝ}

lemma split (P : FinProb Ω) (U : Ω → A) (V : Ω → B) (F : Ω → C) :
    Hc P U F - Hc P (U ⋈ₑ V) F = Hc P U V - Hc P (U ⋈ₑ F) V := by
  rw [cchain, cchain P U F V, cswap P U F V]
  ring

lemma refines (F : Ω → C) (a : Factors P W U) :
    Hc P (W ⋈ₑ U) F = Hc P U F :=
  le_antisymm (cdrop _ (fun _ _ _ _ e => (Prod.mk.inj e).2))
    (cdrop _ (fun i hi j hj e => Prod.ext (a i hi j hj e) e))

lemma marginal (a : Factors P W U) (f : Factors P V X) :
    Hc P W V - Hc P U V ≤ Hc P W X - Hc P U X := by
  rw [← refines V a, ← refines X a]
  exact cmarginal _ _ f

lemma camera {T : Ω → ℝ} (a : Factors P W U) :
    Hc P W U - Hc P (W ⋈ₑ T) U = Hc P W T - Hc P U T := by
  rw [split P W T U, refines T a]

lemma learn (F : Ω → C) {Z : Ω → Λ} (a : Factors P W U)
    (ind : Hc P Z (V ⋈ₑ U ⋈ₑ F) = Hc P Z V + Hc P Z (U ⋈ₑ F)) :
    Hc P U F - Hc P (U ⋈ₑ V) F ≤ Hc P W V - Hc P Z V := by
  rw [split]
  have x := cdrop V (P := P) (W := U ⋈ₑ F) (Y := Z ⋈ₑ U ⋈ₑ F)
    (fun _ _ _ _ e => (Prod.mk.inj e).2)
  rw [cchain, ind] at x
  linarith only [x, cdrop V a]

lemma joined {W' : Λ → E} {X' : Λ → ℝ} {V' : Λ → B} {R : FinProb (Ω × Λ)}
    (g : Glue P Q (W ⋈ₑ X) (W' ⋈ₑ X') R)
    (a : Factors P W U) (b : Factors Q W' V') :
    let M := fun i : Ω × Λ => (U i.1, V' i.2)
    (∀ (C : Type) (f : Ω → C),
      Hc P U f - Hc R M (fun i => f i.1) ≤ Hc Q W' X' - Hc Q V' X') ∧
    (∀ (C : Type) (f : Λ → C),
      Hc Q V' f - Hc R M (fun i => f i.2) ≤ Hc P W X - Hc P U X) := by
  intro M
  let Z := fun i : Ω × Λ => (W i.1, X i.1)
  let L := fun i : Ω × Λ => U i.1
  let N := fun i : Ω × Λ => V' i.2
  let O := fun i : Ω × Λ => W i.1
  have yl {α : Type} (f : Ω → α) :=
    pull (V := Z) (W := W ⋈ₑ X) g.left (fun _ _ => rfl) f
  have yr {α : Type} (f : Λ → α) :=
    pull (V := Z) (W := W' ⋈ₑ X') g.right (fun _ h => (g.mem _ h).2.2.symm) f
  have lowL : Factors R O L := fun i hi j hj => a _ (g.mem i hi).1 _ (g.mem j hj).1
  have lowR : Factors R O N := fun i hi j hj e =>
    (Prod.mk.inj (g.mem i hi).2.2).1.symm.trans
      ((b _ (g.mem i hi).2.1 _ (g.mem j hj).2.1 e).trans (Prod.mk.inj (g.mem j hj).2.2).1)
  constructor
  · intro C f
    have ind : Hc R Z (N ⋈ₑ L ⋈ₑ fun i => f i.1) =
        Hc R Z N + Hc R Z (L ⋈ₑ fun i => f i.1) := by
      rw [cswap, add_comm]
      exact (independent g (U ⋈ₑ f) V').trans (congrArg₂ (· + ·) (yl (U ⋈ₑ f)).symm (yr V').symm)
    have h := learn _ lowL ind
    have eq : Hc R O N = Hc Q W' V' := pull (V := O) (W := W') g.right
      (fun _ hi => (Prod.mk.inj (g.mem _ hi).2.2).1.symm) V'
    rw [eq, show Hc R Z N = Hc Q (W' ⋈ₑ X') V' from yr V', camera b,
      show Hc R L (fun i => f i.1) = Hc P U f from
      pull (V := L) (W := U) g.left (fun _ _ => rfl) f] at h
    exact h
  intro C f
  have ind : Hc R Z (L ⋈ₑ N ⋈ₑ fun i => f i.2) =
      Hc R Z L + Hc R Z (N ⋈ₑ fun i => f i.2) :=
    (independent g U (V' ⋈ₑ f)).trans (congrArg₂ (· + ·) (yl U).symm (yr (V' ⋈ₑ f)).symm)
  have h := learn _ lowR ind
  have eq : Hc R O L = Hc P W U := pull (V := O) (W := W) g.left (fun _ _ => rfl) U
  have sw : Hc R M (fun i => f i.2) = Hc R (N ⋈ₑ L) (fun i => f i.2) := by
    apply le_antisymm <;> apply cdrop <;> intro i _ j _ e <;>
      exact Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1
  rw [eq, show Hc R Z L = Hc P (W ⋈ₑ X) U from yl U, camera a,
    show Hc R N (fun i => f i.2) = Hc Q V' f from
      pull (V := N) (W := V') g.right (fun _ _ => rfl) f] at h
  rw [sw]
  exact h

end KatzTao.Adv
