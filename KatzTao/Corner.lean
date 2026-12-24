module

public import KatzTao.Chain

@[expose] public section
/-! The two overlapping conditional copies in a Katz–Tao corner. -/
noncomputable section
open C3b Real Finset
namespace KatzTao.Adv
open Flow AP

namespace Family
variable (L : Family)

/-- Couple two copies over their common information and their reading at `s`. -/
def meet (s : ℚ) := Classical.choose (exists_cond_copy L.P (L.W ⋈ₑ L.X s))

theorem meeting (s : ℚ) : Copy L.P (L.W ⋈ₑ L.X s) (L.meet s) :=
  Classical.choose_spec (exists_cond_copy L.P (L.W ⋈ₑ L.X s))

/-- Joint entropy of the two outer readings conditional on the common information. -/
def q (s u v : ℚ) := Hc (L.meet s) (fun i => L.W i.1) (fun i => (L.X u i.1, L.X v i.2))

lemma q_le (s u v : ℚ) : L.q s u v ≤ L.x u + L.x v := by
  have c := L.meeting s
  have a := csub (L.meet s) (fun i => L.W i.1) (fun i => L.X u i.1) (fun i => L.X v i.2)
  rw [pull (W := L.W) (V := fun i => L.W i.1) c.left (fun _ _ => rfl) (L.X u),
    pull (W := L.W) (V := fun i => L.W i.1) c.right (fun _ hi =>
        (Prod.mk.inj (c.mem _ hi).2.2).1.symm) (L.X v)] at a
  exact a

lemma meet_mass (s : ℚ) :
    Hc (L.meet s) (fun i => L.W i.1) (fun i => (L.D i.1, L.D i.2)) = 2 * L.h - L.x s := by
  have c := L.meeting s
  have f : Factors L.P (L.W ⋈ₑ L.X s) (L.D ⋈ₑ L.W) := fun i hi j hj e =>
    Prod.ext (Prod.mk.inj e).2 (L.determines s i hi j hj (Prod.mk.inj e).1)
  have a := c.ci f f
  have b : ent (L.meet s) (fun i => ((L.D i.1, L.W i.1), L.D i.2, L.W i.2)) =
      ent (L.meet s) (fun i => ((L.D i.1, L.D i.2), L.W i.1)) := by
    apply ent_eq_of_equiv
    intro i hi j hj
    simp only [(Prod.mk.inj (c.mem _ hi).2.2).1, (Prod.mk.inj (c.mem _ hj).2.2).1, Prod.mk.injEq]
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2, h.2⟩⟩
  have e : ent L.P (L.X s ⋈ₑ L.W) = ent L.P (L.W ⋈ₑ L.X s) := by
    apply ent_eq_of_equiv
    intro i _ j _
    simp only [pair, Prod.mk.injEq, and_comm]
  unfold h x Hc
  rw [e, c.entL L.W]
  unfold pair at *
  linarith only [a, b]

end Family

/-- A meets B at s and B meets C at v. The middle direction determines
the middle line, so we may glue over this direction and the condition. -/
structure Corner (L : Family) (s v : ℚ) where
  /-- Sample space. -/
  Ω : Type
  /-- Probability law on the sample space. -/
  P : FinProb Ω
  /-- First sample in the corner. -/
  a : Ω → L.Ω
  /-- Second sample in the corner. -/
  b : Ω → L.Ω
  /-- Third sample supplying the shift. -/
  c : Ω → L.Ω
  ma : ∀ i ∈ P.supp, a i ∈ L.P.supp
  mb : ∀ i ∈ P.supp, b i ∈ L.P.supp
  mc : ∀ i ∈ P.supp, c i ∈ L.P.supp
  atS : ∀ i ∈ P.supp, L.X s (a i) = L.X s (b i)
  atV : ∀ i ∈ P.supp, L.X v (b i) = L.X v (c i)
  left : SameLaw P a L.P id
  right : SameLaw P c L.P id
  context : ∀ i ∈ P.supp, L.W (a i) = L.W (c i)
  ab : ∀ t r, Hc P (fun i => L.W (a i)) (fun i => (L.X t (a i), L.X r (b i))) = L.q s t r
  bc : ∀ t r, Hc P (fun i => L.W (a i)) (fun i => (L.X t (b i), L.X r (c i))) = L.q v t r
  first : Hc P (fun i => L.W (a i)) (fun i => (L.D (a i), L.D (b i))) = 2 * L.h - L.x s
  last : Hc P (fun i => L.W (a i)) (fun i => (L.D (b i), L.D (c i))) = 2 * L.h - L.x v
  mass : Hc P (fun i => L.W (a i)) (fun i => (L.D (a i), L.D (b i), L.D (c i))) =
    3 * L.h - L.x s - L.x v

set_option maxHeartbeats 450000

theorem corner (L : Family) (s v : ℚ) : Nonempty (Corner L s v) := by
  have a := L.meeting s
  have b := L.meeting v
  have l : SameLaw (L.meet s) Prod.snd (L.meet v) Prod.fst :=
    chain a.right (fun t => (b.left t).symm)
  obtain ⟨R, g⟩ := glue (l.map (L.D ⋈ₑ L.W))
  have mem i hi := a.mem _ (g.mem i hi).1
  have mem' i hi := b.mem _ (g.mem i hi).2.1
  have mid i hi := Prod.mk.inj (g.mem i hi).2.2
  have w i hi := (Prod.mk.inj (mem i hi).2.2).1
  have w' (i : (L.Ω × L.Ω) × L.Ω × L.Ω) (hi : i ∈ R.supp) : L.W i.1.1 = L.W i.2.1 :=
      (w i hi).symm.trans (mid i hi).2.symm
  have eq (t : ℚ) i hi := L.determines t _ (mem' i hi).1 _ (mem i hi).2.1 (mid i hi).1
  refine ⟨_, R, fun i => i.1.1, fun i => i.1.2, fun i => i.2.2,
    fun i hi => (mem i hi).1, fun i hi => (mem i hi).2.1, fun i hi => (mem' i hi).2.1,
    fun i hi => (Prod.mk.inj (mem i hi).2.2).2.symm,
    fun i hi => (eq v i hi).symm.trans (Prod.mk.inj (mem' i hi).2.2).2.symm,
    chain (g.left.map Prod.fst) a.left, chain (g.right.map Prod.snd) b.right,
    fun i hi => (w' i hi).trans (Prod.mk.inj (mem' i hi).2.2).1.symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro t r
    exact pull (W := fun i : L.Ω × L.Ω => L.W i.1) (V := fun i : (L.Ω × L.Ω) × L.Ω × L.Ω =>
        L.W i.1.1) g.left (fun _ _ => rfl) (fun i => (L.X t i.1, L.X r i.2))
  · intro t r
    refine Eq.trans ?_ (pull (W := fun i : L.Ω × L.Ω => L.W i.1)
        (V := fun i : (L.Ω × L.Ω) × L.Ω × L.Ω => L.W i.1.1) g.right w' (fun i => (L.X t i.1,
        L.X r i.2)))
    unfold Hc
    congr 1
    apply ent_eq_of_equiv
    intro i hi j hj
    simp only [pair, eq t i hi, eq t j hj]
  · exact (pull (W := fun i : L.Ω × L.Ω => L.W i.1) (V := fun i : (L.Ω × L.Ω) × L.Ω × L.Ω =>
      L.W i.1.1) g.left (fun _ _ => rfl)
      (fun i => (L.D i.1, L.D i.2))).trans (L.meet_mass s)
  · refine Eq.trans ?_ ((pull (W := fun i : L.Ω × L.Ω => L.W i.1)
      (V := fun i : (L.Ω × L.Ω) × L.Ω × L.Ω => L.W i.1.1) g.right w'
      (fun i => (L.D i.1, L.D i.2))).trans (L.meet_mass v))
    unfold Hc
    congr 1
    apply ent_eq_of_equiv
    intro i hi j hj
    simp only [pair, (mid i hi).1, (mid j hj).1]
  let U (i : L.Ω × L.Ω) := ((L.D i.1, L.D i.2), L.W i.1)
  have z := g.ci (f := U) (g := U) (by
    intro i hi j hj e
    simp only [U, Prod.mk.injEq] at e
    exact Prod.ext e.1.2 (((Prod.mk.inj (a.mem i hi).2.2).1.trans e.2).trans
      (Prod.mk.inj (a.mem j hj).2.2).1.symm))
    (fun _ _ _ _ e => Prod.ext (Prod.mk.inj (Prod.mk.inj e).1).1 (Prod.mk.inj e).2)
  have key : ent R (fun i => (U i.1, U i.2)) =
      ent R (fun i => ((L.D i.1.1, L.D i.1.2, L.D i.2.2), L.W i.1.1)) := by
    apply ent_eq_of_equiv
    intro i hi j hj
    simp only [U, Prod.mk.injEq, (mid i hi).1, (mid j hj).1, ← w' i hi, ← w' j hj]
    exact ⟨fun h => ⟨⟨h.1.1.1, h.1.1.2, h.2.1.2⟩, h.1.2⟩,
      fun h => ⟨⟨⟨h.1.1, h.1.2.1⟩, h.2⟩, ⟨h.1.2.1, h.1.2.2⟩, h.2⟩⟩
  have ms := L.meet_mass s
  have mv := L.meet_mass v
  unfold Hc at ms mv ⊢
  rw [a.entL L.W] at ms
  rw [b.entL L.W] at mv
  rw [key, a.entR (L.D ⋈ₑ L.W)] at z
  have ew : ent R (fun i => L.W i.1.1) = ent L.P L.W :=
    (g.entL (fun i => L.W i.1)).trans (a.entL _)
  simp only [Family.h, Hc] at ms mv ⊢
  unfold U at z
  linarith only [ms, mv, z, ew]

end KatzTao.Adv
