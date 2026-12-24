module

public import KatzTao.Corner

@[expose] public section
/-! Conditional entropy forms of the two cuts in the advanced iteration. -/
noncomputable section
open C3b Real Finset
namespace KatzTao.Adv
open Flow AP
variable {F : Finset ℚ} {L : Family} {s u v c d : ℚ} {p m q : ℝ}

/-- The finite test set gives the exponent `p` for every family. -/
def Helps (p : ℝ) (T : Finset ℚ) : Prop :=
  ∀ (L : Family) (m : ℝ), L.cap T m → p * L.h ≤ m

namespace Corner
variable (G : Corner L s v)

/-- Common information pulled back to the coupled space. -/
def W (i : G.Ω) := L.W (G.a i)

/-- Reading of the first line in the coupling. -/
def X (u : ℚ) (i : G.Ω) := L.X u (G.a i)

/-- Direction of the third line of the corner. -/
def D (i : G.Ω) := L.D (G.c i)

/-- Reading of the second line shifted by the third direction. -/
def Z (d : ℚ) (i : G.Ω) := L.X s (G.b i) + d * G.D i

/-- Reading of the first line shifted by the third direction. -/
def Y (u c : ℚ) (i : G.Ω) := G.X u i + c * G.D i

/-- First line of the corner with its original conditioning. -/
def outer : Family :=
  ⟨G.Ω, _, G.P, G.W, fun i => L.A (G.a i), fun i => L.D (G.a i),
    fun i hi j hj => L.det _ (G.ma i hi) _ (G.ma j hj)⟩

/-- First line after revealing the shifted reading. -/
def inner (u c : ℚ) := G.outer.given (G.Y u c)

lemma entropy_projection (t : ℚ) : Hc G.P G.W (G.X t) = L.x t := pull (W := L.W)
    (V := G.W) G.left (fun _ _ => rfl) (L.X t)

lemma entropy_difference : Hc G.P G.W G.D = L.h := pull (W := L.W) (V := G.W) G.right G.context L.D

lemma dense (u : ℚ) : L.h + L.q s u v - L.x v ≤ Hc G.P G.W (G.D ⋈ₑ G.X u) := by
  let B i := L.D (G.b i)
  let A i := L.D (G.a i)
  let E i := L.X v (G.b i)
  have a : Hc G.P G.W (A ⋈ₑ B ⋈ₑ G.D) + Hc G.P G.W (G.X u ⋈ₑ E) ≤
      Hc G.P G.W (A ⋈ₑ B) + Hc G.P G.W (G.D ⋈ₑ G.X u) := by
    apply cshared
    · intro i hi j hj e
      exact Prod.ext (L.determines u _ (G.ma i hi) _ (G.ma j hj) (Prod.mk.inj e).1)
        (L.determines v _ (G.mb i hi) _ (G.mb j hj) (Prod.mk.inj e).2)
    · intro i hi j hj e
      exact Prod.ext (Prod.mk.inj e).2 ((G.atV i hi).trans ((L.determines v _ (G.mc i hi)
        _ (G.mc j hj) (Prod.mk.inj e).1).trans (G.atV j hj).symm))
    · intro i _ j _ e
      simp only [pair, Prod.mk.injEq] at e
      exact Prod.ext e.1.1 (Prod.ext e.1.2 e.2.1)
  unfold A B E D X W pair at *
  linarith only [G.mass, G.first, G.ab u v, a]

lemma joint (u c : ℚ) (hc : c ≠ 0) :
    L.h + L.q s u v - L.x v ≤ Hc G.P G.W (G.X u ⋈ₑ G.Y u c) := by
  refine (G.dense u).trans (cmono _ ?_)
  intro i _ j _ e
  simp only [pair, Y, Prod.mk.injEq] at e
  exact Prod.ext (mul_left_cancel₀ (show (c : ℝ) ≠ 0 by exact_mod_cast hc)
    (by linarith only [e.1, e.2])) e.1

lemma full (u c : ℚ) (sv : s ≠ v) (hc : c ≠ 0) :
    3 * L.h - L.x s - L.x v - Hc G.P G.W (G.Y u c) ≤ (G.inner u c).h := by
  change _ ≤ Hc G.P (G.W ⋈ₑ G.Y u c) (fun i => L.D (G.a i))
  rw [cchain, ← G.mass]
  apply sub_le_sub_right
  apply cmono
  intro i hi j hj e
  simp only [pair, Y, Prod.mk.injEq] at e
  have ac := L.determines u _ (G.ma i hi) _ (G.ma j hj) e.1
  have dc : G.D i = G.D j := mul_left_cancel₀ (show (c : ℝ) ≠ 0 by exact_mod_cast hc)
    (by unfold X at *; linarith only [e.2, ac])
  have b1 := (G.atS i hi).symm.trans ((L.determines s _ (G.ma i hi) _ (G.ma j hj)
    e.1).trans (G.atS j hj))
  have b2 := (G.atV i hi).trans ((L.determines v _ (G.mc i hi) _ (G.mc j hj) dc).trans
    (G.atV j hj).symm)
  unfold Family.X pos at b1 b2
  refine Prod.ext e.1 (Prod.ext ?_ dc)
  apply mul_left_cancel₀ (show (s : ℝ) - v ≠ 0 by exact_mod_cast sub_ne_zero.mpr sv)
  linarith only [b1, b2]

lemma zread {t r : ℚ} (tv : t ≠ v) (eq : d * (t - v) = (r - v) * (t - s)) :
    Hc G.P (G.W ⋈ₑ G.Z d) (fun i => L.X t (G.b i)) ≤ L.q v t r - Hc G.P G.W (G.Z d) := by
  rw [cchain, ← G.bc t r]
  apply sub_le_sub_right
  apply cmono
  intro i hi j hj e
  simp only [Prod.mk.injEq] at e
  refine Prod.ext e.1 ?_
  have a := G.atV i hi
  have b := G.atV j hj
  have k : (d : ℝ) * (t - v) = (r - v) * (t - s) := by exact_mod_cast eq
  apply mul_left_cancel₀ (show (t : ℝ) - v ≠ 0 by exact_mod_cast sub_ne_zero.mpr tv)
  unfold Z D Family.X pos at *
  linear_combination ((s : ℝ) - v) * e.1 + ((t : ℝ) - s) * e.2 + ((t : ℝ) - s) * a -
    ((t : ℝ) - s) * b + (L.D (G.c i) - L.D (G.c j)) * k

/-- Second line conditioned on its shifted reading and the common information. -/
def middle (d : ℚ) : Family := ⟨G.Ω, _, G.P, G.W ⋈ₑ G.Z d, fun i => L.A (G.b i), fun i =>
    L.D (G.b i),
    fun i hi j hj => L.det _ (G.mb i hi) _ (G.mb j hj)⟩

lemma zpaid {T : Finset ℚ} {f : ℝ} (hp : 0 < p) (hd : d ≠ 0)
    (useT : ∀ a : ℝ, (G.middle d).cap T a → p * (G.middle d).h + f ≤ a)
    (read : ∀ t ∈ T, t ≠ v ∧ ∃ r, d * (t - v) = (r - v) * (t - s) ∧ L.q v t r ≤ q) :
    (1 - p) * Hc G.P G.W (G.Z d) + f ≤ q - p * (2 * L.h - L.x v) := by
  let B := G.middle d
  have top := useT (q - Hc G.P G.W (G.Z d)) (by
    intro t ht
    obtain ⟨tv, r, eq, h⟩ := read t ht
    exact (G.zread tv eq).trans (sub_le_sub_right h _))
  have lo : 2 * L.h - L.x v - Hc G.P G.W (G.Z d) ≤ B.h := by
    change _ ≤ Hc G.P (G.W ⋈ₑ G.Z d) (fun i => L.D (G.b i))
    rw [cchain, ← G.last]
    apply sub_le_sub_right
    apply cmono
    intro i hi j hj e
    simp only [pair, Z, Prod.mk.injEq] at e
    refine Prod.ext e.1 (mul_left_cancel₀ (show (d : ℝ) ≠ 0 by exact_mod_cast hd) ?_)
    have k := L.determines s _ (G.mb i hi) _ (G.mb j hj) e.1
    unfold D at e
    linarith only [k, e.2]
  linarith only [top, mul_le_mul_of_nonneg_left lo hp.le]

lemma zbound {T : Finset ℚ} (hp : 0 < p) (useT : Helps p T) (hd : d ≠ 0)
    (read : ∀ t ∈ T, t ≠ v ∧ ∃ r, d * (t - v) = (r - v) * (t - s) ∧ L.q v t r ≤ q) :
    (1 - p) * Hc G.P G.W (G.Z d) ≤ q - p * (2 * L.h - L.x v) := by
  simpa only [add_zero] using G.zpaid (T := T) (f := 0) hp hd
    (fun a h => by rw [add_zero]; exact useT _ a h) read

lemma yread {r : ℚ} (rs : r ≠ s) (eq : d * (r - u) = c * (r - s)) :
    (G.inner u c).x r ≤ L.x r + Hc G.P G.W (G.Z d) - Hc G.P G.W (G.Y u c) := by
  change Hc G.P (G.W ⋈ₑ G.Y u c) (G.X r) ≤ _
  rw [cchain, ← G.entropy_projection]
  apply sub_le_sub_right
  refine le_trans (cmono _ ?_) (csub _ _ _ _)
  intro i hi j hj e
  simp only [pair, Prod.mk.injEq] at e
  refine Prod.ext e.1 ?_
  have a := G.atS i hi
  have b := G.atS j hj
  have k : (d : ℝ) * (r - u) = c * (r - s) := by exact_mod_cast eq
  apply mul_left_cancel₀ (show (r : ℝ) - s ≠ 0 by exact_mod_cast sub_ne_zero.mpr rs)
  unfold Y Z X Family.X pos at *
  linear_combination ((u : ℝ) - s) * e.1 + ((r : ℝ) - u) * e.2 + ((r : ℝ) - u) * a -
    ((r : ℝ) - u) * b - (G.D i - G.D j) * k

end Corner
end KatzTao.Adv
