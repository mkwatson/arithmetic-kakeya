module

public import KatzTao.Newton
public import KatzTao.Refinement

@[expose] public section
/-! Bound the entropy of an evaluation with at least two summands. -/
noncomputable section
open C3b Real Finset
namespace KatzTao.Adv.Path
open Flow AP

variable {Ω E I : Type} {P : FinProb Ω} {W : Ω → E} {M : Ω → I}
  {D X : Ω → ℝ} {H d : ℝ} {w : ℕ → ℚ}

lemma readSum (R : Sample P M 7) {i : ℕ} (hi : 0 < i)
    (det : Factors P X D) (a : Bound P W M D X (scalars w i) H d) :
    Hc R.Q (fun j => M (R.b j)) (mix R.f 7 (wt w (w i)) X) + 7 * d ≤
      width * H + (terms i : ℝ) * (rate * H) := by
  obtain ⟨A, Z, K, b, _, fac, back, bw, dn, sz, info, cost⟩ := a
  have j : b - d ≤ Hc P (Z ⋈ₑ X) K :=
    info.trans (cdrop _ (fun _ hi _ hk e =>
      Prod.ext (Prod.mk.inj e).1 (det _ hi _ hk (Prod.mk.inj e).2)))
  have l : b - d ≤ Hc P Z K :=
    j.trans (cdrop _ (fun _ _ _ _ e => (Prod.mk.inj e).1))
  have low : Hc P Z X - Hc P M X ≤ d := by
    have k : Hc P (Z ⋈ₑ K) X ≤ Hc P M X := cdrop X back
    linarith only [split P Z K X, j, sz, k]
  let B j := Z (R.b j)
  let L j := M (R.b j)
  let S := mix R.f (terms i) (wt w (w i)) X
  let V j := K (R.b j) + S j
  have p : Hc R.Q B V ≤ b + (terms i : ℝ) * (rate * H - 4 * d) :=
    R.pay Z K X (wt w (w i)) H d b (terms i) (min_le_right ..) fac low l sz
      (fun j hj => cost _ (mem_image_of_mem _ (mem_range.mpr hj)))
  have e : Hc R.Q L S ≤ Hc R.Q L V := by
    unfold Hc
    apply sub_le_sub_right
    apply ent_le_of_factor
    intro x hx y hy g
    have s := (Prod.mk.inj g).2
    have k := (Prod.mk.inj (fac _ (R.valid _ hx) _ (R.valid _ hy) s)).2
    have z := (Prod.mk.inj g).1
    unfold V at z
    rw [k] at z
    exact Prod.ext (add_left_cancel z) s
  have u : Hc R.Q L V ≤ Hc R.Q B V :=
    cdrop V (fun _ hx _ hy e => (Prod.mk.inj (fac _ (R.valid _ hx) _ (R.valid _ hy) e)).1)
  have ct : 2 ≤ (terms i : ℝ) := by
    exact_mod_cast (show 2 ≤ terms i by unfold terms; omega)
  rw [sparse]
  change Hc R.Q L S + _ ≤ _
  linarith only [p, e, u, bw, mul_le_mul_of_nonneg_right ct dn, dn]

/-- Record the readings at the chosen indices and put zero elsewhere. -/
def readingsN (G : ℕ → Ω → ℝ) (S : Finset ℕ) (i : Ω) (j : ℕ) :=
  if j ∈ S then G j i else 0

lemma totalN (P : FinProb Ω) (W : Ω → E) (G : ℕ → Ω → ℝ) (S : Finset ℕ) :
    Hc P W (readingsN G S) ≤ ∑ j ∈ S, Hc P W (G j) := by
  induction S using Finset.induction_on with
  | empty =>
    have eq : readingsN G ∅ = fun _ _ => (0 : ℝ) := by ext; simp [readingsN]
    rw [eq, cconst, sum_empty]
  | @insert t S ht ih =>
    have v : Factors P (readingsN G (insert t S)) (G t ⋈ₑ readingsN G S) := by
      intro i _ j _ h
      funext r
      by_cases e : r = t
      · subst r
        simp [readingsN, (Prod.mk.inj h).1]
      have g := congrFun (Prod.mk.inj h).2 r
      simpa only [readingsN, mem_insert, e, false_or] using g
    rw [sum_insert ht]
    exact (cmono W v).trans ((csub _ _ _ _).trans (add_le_add le_rfl ih))

open Polynomial

lemma interpolate7 (R : Sample P M 7) {A : Ω → ℝ} (det : Factors P A D) (dist : Distinct w 7) :
    7 * Hc P M D ≤ ∑ i ∈ range 8,
      Hc R.Q (fun j => M (R.b j)) (mix R.f 7 (wt w (w i)) (pos A D (w i))) := by
  let G i := mix R.f 7 (wt w (w i)) (pos A D (w i))
  refine le_trans ?_ (totalN R.Q (fun j => M (R.b j)) G (range 8))
  rw [← Nat.cast_ofNat (R := ℝ) (n := 7)]
  apply R.lower
  intro i hi k hk e
  let a j := A (R.f j i)
  let b j := A (R.f j k)
  let f j := D (R.f j i)
  let g j := D (R.f j k)
  have inj : Function.Injective (fun t : Fin 8 => (w t.val : ℝ)) := by
    intro x y eq
    have h := Rat.cast_injective eq
    have hx := x.isLt
    have hy := y.isLt
    apply Fin.ext
    exact le_antisymm (le_of_not_gt (fun p => dist x.val (by omega) y.val p h))
      (le_of_not_gt (fun p => dist y.val (by omega) x.val p h.symm))
  apply recover_poly (w := w) (a := a) (b := b) (d := f) (e := g) (n := 7)
    (fun j hj => det _ (R.mem _ hi _ hj) _ (R.mem _ hk _ hj))
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ inj
  · intro t
    have v := congrFun e t.val
    simp only [readingsN, ite_eq_left (mem_range.mpr t.isLt)] at v
    exact (poly_eval w A D R.f i 7 (w t.val)).trans (v.trans (poly_eval w A D R.f k 7 (w
        t.val)).symm)
  rw [Fintype.card_fin]
  exact lt_of_le_of_lt (max_le (degree_poly _ _ _ _) (degree_poly _ _ _ _)) (by decide)

end KatzTao.Adv.Path
