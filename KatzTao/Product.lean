module

public import KatzTao.Lift

@[expose] public section
/-! Sum independent draws over a common condition. The increment is
charged one marginal information loss, even for a nonconstant shift. -/
noncomputable section
open C3b Real Finset
namespace KatzTao.Adv
open Flow AP
variable {Ω E A B C : Type} {P : FinProb Ω} {W : Ω → E} {Z : Ω → A}
  {U V K : Ω → ℝ}

lemma compress {F : Ω → B} {G : Ω → C} (z : Factors P Z W) (f : Factors P F G) :
    Hc P Z F - Hc P W F ≤ Hc P Z G - Hc P W G := by
  rw [← refines F z, ← refines G z]
  exact cmarginal _ _ f

lemma increment (z : Factors P Z W) (k : Factors P K W) (a : ℝ)
    (ind : Hc P W ((K ⋈ₑ U) ⋈ₑ V) = Hc P W (K ⋈ₑ U) + Hc P W V) :
    Hc P Z (fun i => K i + (U i + a * V i)) ≤
      Hc P Z (fun i => K i + U i) + Hc P Z (fun i => K i + a * V i) -
      Hc P Z K + (Hc P Z V - Hc P W V) + (Hc P Z U - Hc P W U) := by
  let X i := K i + U i
  let Y i := K i + a * V i
  let S i := K i + (U i + a * V i)
  have h : Hc P Z ((K ⋈ₑ U) ⋈ₑ V) + Hc P Z S ≤ Hc P Z (X ⋈ₑ V) + Hc P Z (Y ⋈ₑ U) := by
    apply cshared
    · intro i _ j _ e
      simp only [pair, X, Prod.mk.injEq] at e
      unfold S
      linarith only [e.1, congrArg (a*·) e.2]
    · intro i _ j _ e
      simp only [pair, Y, Prod.mk.injEq] at e
      unfold S
      linarith only [e.1, e.2]
    intro i _ j _ e
    simp only [pair, X, Prod.mk.injEq] at e
    exact Prod.ext (Prod.ext (by linarith only [e.1.1, e.2.2]) e.2.2) e.1.2
  have lower := compress (F := K ⋈ₑ U) (G := (K ⋈ₑ U) ⋈ₑ V) z (fun _ _ _ _ e => (Prod.mk.inj e).1)
  change Hc P Z S ≤ Hc P Z X + Hc P Z Y - Hc P Z K + _ + _
  have u : Hc P W U ≤ Hc P (Z ⋈ₑ K) U :=
    cdrop _ (fun i hi j hj e => Prod.ext (z i hi j hj e) (k i hi j hj e))
  rw [cchain, cswap P Z U K] at u
  linarith only [h, csub P Z X V, csub P Z Y U, lower, ind, u]

lemma cconst (P : FinProb Ω) (W : Ω → E) {A : Type} (a : A) :
    Hc P W (fun _ => a) = 0 := by
  unfold Hc
  exact sub_eq_zero.mpr (ent_eq_of_equiv (fun _ _ _ _ => by simp [pair]))

end KatzTao.Adv
