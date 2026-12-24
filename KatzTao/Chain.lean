module

public import KatzTao.Bounds

@[expose] public section
/-! Entropy with a common conditioning variable. -/
noncomputable section
open C3b Real Finset
namespace KatzTao.Adv
open Flow AP
section
variable {Ω Λ α β γ δ ε : Type} {P : FinProb Ω} {Q : FinProb Λ}
  {W : Ω → ε} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {T : Ω → δ}

lemma cmono (W : Ω → ε) (h : Factors P X Y) : Hc P W X ≤ Hc P W Y := by
  unfold Hc; apply sub_le_sub_right
  exact ent_le_of_factor fun i hi j hj e =>
    Prod.ext (h i hi j hj (Prod.mk.inj e).1) (Prod.mk.inj e).2

lemma cnonneg (P : FinProb Ω) (W : Ω → ε) (X : Ω → α) : 0 ≤ Hc P W X :=
  sub_nonneg.mpr (ent_le_of_factor fun _ _ _ _ e => (Prod.mk.inj e).2)

lemma cshared (W : Ω → ε) (x : Factors P Z X) (y : Factors P Z Y)
    (t : Factors P T (X ⋈ₑ Y)) : Hc P W T + Hc P W Z ≤ Hc P W X + Hc P W Y := by
  have a : ent P (T ⋈ₑ W) + ent P (Z ⋈ₑ W) ≤ ent P (X ⋈ₑ W) + ent P (Y ⋈ₑ W) := by
    refine shared (fun i hi j hj e => Prod.ext (x i hi j hj (Prod.mk.inj e).1) (Prod.mk.inj e).2)
      (fun i hi j hj e => Prod.ext (y i hi j hj (Prod.mk.inj e).1) (Prod.mk.inj e).2) ?_
    intro i hi j hj e
    simp only [pair, Prod.mk.injEq] at e
    exact Prod.ext (t i hi j hj (Prod.ext e.1.1 e.2.1)) e.1.2
  unfold Hc
  linarith only [a]

lemma csub (P : FinProb Ω) (W : Ω → ε) (X : Ω → α) (Y : Ω → β) :
    Hc P W (X ⋈ₑ Y) ≤ Hc P W X + Hc P W Y := by
  have h : ent P ((X ⋈ₑ Y) ⋈ₑ W) + ent P W ≤ ent P (X ⋈ₑ W) + ent P (Y ⋈ₑ W) := by
    refine shared (fun _ _ _ _ e => (Prod.mk.inj e).2) (fun _ _ _ _ e => (Prod.mk.inj e).2) ?_
    intro i hi j hj e
    simp only [pair, Prod.mk.injEq] at e
    exact Prod.ext (Prod.ext e.1.1 e.2.1) e.1.2
  unfold Hc
  linarith only [h]

lemma cchain (P : FinProb Ω) (W : Ω → ε) (Y : Ω → β) (X : Ω → α) :
    Hc P (W ⋈ₑ Y) X = Hc P W (X ⋈ₑ Y) - Hc P W Y := by
  have a : ent P (X ⋈ₑ W ⋈ₑ Y) = ent P ((X ⋈ₑ Y) ⋈ₑ W) := by
    apply ent_eq_of_equiv
    intro i _ j _
    simp only [pair, Prod.mk.injEq]; tauto
  have b : ent P (W ⋈ₑ Y) = ent P (Y ⋈ₑ W) := by
    apply ent_eq_of_equiv
    intro i _ j _
    simp only [pair, Prod.mk.injEq]; tauto
  unfold Hc
  rw [a, b]; ring

lemma cswap (P : FinProb Ω) (W : Ω → ε) (X : Ω → α) (Y : Ω → β) :
    Hc P W (X ⋈ₑ Y) = Hc P W (Y ⋈ₑ X) := by
  unfold Hc
  congr 1
  apply ent_eq_of_equiv
  intro i _ j _
  simp only [pair, Prod.mk.injEq]; tauto

lemma cdrop (X : Ω → α) (h : Factors P W Y) : Hc P Y X ≤ Hc P W X := by
  have a : ent P (X ⋈ₑ Y) + ent P W ≤ ent P (X ⋈ₑ W) + ent P Y :=
    shared (fun _ _ _ _ e => (Prod.mk.inj e).2) h
      (fun _ _ _ _ e => Prod.ext (Prod.mk.inj (Prod.mk.inj e).1).1 (Prod.mk.inj e).2)
  unfold Hc
  linarith only [a]

lemma cmarginal (W : Ω → ε) (Z : Ω → γ) (h : Factors P X Y) :
    Hc P W X - Hc P (W ⋈ₑ Z) X ≤ Hc P W Y - Hc P (W ⋈ₑ Z) Y := by
  have a : Hc P W (Y ⋈ₑ Z) + Hc P W X ≤ Hc P W Y + Hc P W (X ⋈ₑ Z) :=
    cshared W h (fun _ _ _ _ e => (Prod.mk.inj e).1)
      (fun _ _ _ _ e => Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).2)
  rw [cchain, cchain]
  linarith only [a]

lemma pull {f : Λ → Ω} {V : Λ → ε} (h : SameLaw Q f P id)
    (v : ∀ i ∈ Q.supp, V i = W (f i)) (X : Ω → α) :
    Hc Q V (fun i => X (f i)) = Hc P W X := by
  unfold Hc
  exact congrArg₂ (· - ·)
    (ent_eq_of_same_law (lawEq (f := fun i => (X (f i), W (f i))) (fun i hi =>
        Prod.ext rfl (v i hi)) (h.map (X ⋈ₑ W))))
    (ent_eq_of_same_law (lawEq v (h.map W)))

lemma independent {V : Λ → ε} {R : FinProb (Ω × Λ)} (h : Glue P Q W V R)
    (f : Ω → α) (g : Λ → β) :
    Hc R (fun i => W i.1) (fun i => (f i.1, g i.2)) = Hc P W f + Hc Q V g := by
  have a := h.ci (f := f ⋈ₑ W) (g := g ⋈ₑ V)
    (fun _ _ _ _ e => (Prod.mk.inj e).2) (fun _ _ _ _ e => (Prod.mk.inj e).2)
  have b : ent R (fun i => ((f i.1, W i.1), g i.2, V i.2)) =
      ent R (fun i => ((f i.1, g i.2), W i.1)) := by
    apply ent_eq_of_equiv
    intro i hi j hj
    simp only [(h.mem _ hi).2.2, (h.mem _ hj).2.2, Prod.mk.injEq]; tauto
  have c : ent Q V = ent P W := (h.entR V).symm.trans
    ((ent_eq_of_equiv (fun _ hi _ hj => by rw [(h.mem _ hi).2.2, (h.mem _ hj).2.2])).trans
      (h.entL W))
  unfold Hc pair
  unfold pair at a
  linarith only [a, b, c, h.entL W]

end

/-- A random affine line with a common conditioning variable. -/
structure Family where
  /-- Sample space. -/
  Ω : Type
  /-- Type of the conditioning observation. -/
  E : Type
  /-- Probability law on the sample space. -/
  P : FinProb Ω
  /-- Common information. -/
  W : Ω → E
  /-- Intercept of the line. -/
  A : Ω → ℝ
  /-- Direction of the line. -/
  D : Ω → ℝ
  det : Factors P A D

namespace Family
variable (L : Family)

/-- Value of the random line at a rational parameter. -/
def X (t : ℚ) := pos L.A L.D t

/-- Entropy of the direction given the common information. -/
def h := Hc L.P L.W L.D

/-- Entropy of the reading at `t` given the common information. -/
def x (t : ℚ) := Hc L.P L.W (L.X t)

/-- The conditional entropy bound holds at every parameter in the finite test set. -/
def cap (S : Finset ℚ) (m : ℝ) := ∀ t ∈ S, L.x t ≤ m

lemma determines (t : ℚ) : Factors L.P (L.X t) L.D := translate L.det t

/-- Enlarge the conditioning variable by adjoining `K`. -/
def given {α : Type} (K : L.Ω → α) : Family :=
  ⟨L.Ω, L.E × α, L.P, L.W ⋈ₑ K, L.A, L.D, L.det⟩

lemma given_le {α : Type} (K : L.Ω → α) (t : ℚ) : (L.given K).x t ≤ L.x t :=
  cdrop (L.X t) (fun _ _ _ _ e => (Prod.mk.inj e).1)

lemma h_nonneg : 0 ≤ L.h := cnonneg _ _ _

end Family

/-- Observations may avoid any prescribed finite exceptional set. -/
def Available (p : ℝ) : Prop :=
  ∀ F : Finset ℚ, ∃ S : Finset ℚ, Disjoint S F ∧
    ∀ (L : Family) (m : ℝ), L.cap S m → p * L.h ≤ m

lemma available_le {x y : ℝ} (hx : Available x) (h : y ≤ x) : Available y := by
  intro F
  obtain ⟨T, d, t⟩ := hx F
  exact ⟨T, d, fun L m cap => (mul_le_mul_of_nonneg_right h L.h_nonneg).trans (t L m cap)⟩

end KatzTao.Adv
