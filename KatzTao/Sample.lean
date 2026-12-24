module

public import KatzTao.Witness
public import KatzTao.Product

@[expose] public section
/-! Construct the draws with arbitrary weights, paying only for a prefix. -/
noncomputable section
open C3b Real Finset
namespace KatzTao.Adv.Path
open Flow AP
variable {Ω E : Type} {P : FinProb Ω} {W : Ω → E}

/-- Linear combination of the sampled observations with rational coefficients. -/
def mix {Γ : Type} (f : ℕ → Γ → Ω) (n : ℕ) (t : ℕ → ℚ) (U : Ω → ℝ) (i : Γ) :=
  ∑ j ∈ range n, (t j : ℝ) * U (f j i)

lemma mix_next {Γ : Type} (f : ℕ → Γ → Ω) (n : ℕ) (t : ℕ → ℚ) (U : Ω → ℝ) (i : Γ) :
    mix f (n + 1) t U i = mix f n t U i + (t n : ℝ) * U (f n i) := sum_range_succ _ _

/-- Copies of the given law joined over the observation `W`. -/
structure Sample (P : FinProb Ω) (W : Ω → E) (n : ℕ) where
  /-- Space carrying the coupled observations. -/
  Γ : Type
  /-- Joint law of the samples. -/
  Q : FinProb Γ
  /-- Reference sample. -/
  b : Γ → Ω
  /-- Indexed copies of the original sample. -/
  f : ℕ → Γ → Ω
  law : SameLaw Q b P id
  valid : ∀ i ∈ Q.supp, b i ∈ P.supp
  mem : ∀ i ∈ Q.supp, ∀ j < n, f j i ∈ P.supp
  lower : ∀ (D : Ω → ℝ) (C : Type) (F : Γ → C),
    (∀ i ∈ Q.supp, ∀ k ∈ Q.supp, F i = F k → ∀ j < n, D (f j i) = D (f j k)) →
      n * Hc P W D ≤ Hc Q (fun i => W (b i)) F
  first : ∀ U : Ω → ℝ, 0 < n → Hc Q (fun i => W (b i)) (fun i => U (f 0 i)) = Hc P W U
  loss : ∀ {A : Type} (Z : Ω → A) (U : Ω → ℝ) (t : ℕ → ℚ), Factors P Z W →
    Hc Q (fun i => Z (b i)) (mix f n t U) - Hc Q (fun i => W (b i)) (mix f n t U) ≤
      n * (Hc P Z U - Hc P W U)
  pay : ∀ {A : Type} (Z : Ω → A) (K U : Ω → ℝ) (t : ℕ → ℚ) (H d l : ℝ) (k : ℕ),
    k ≤ n → Factors P (Z ⋈ₑ K) W → Hc P Z U - Hc P W U ≤ d →
    l - d ≤ Hc P Z K → Hc P Z K ≤ l →
    (∀ j < k, Hc P Z (fun i => K i + (t j : ℝ) * U i) ≤ l + rate * H - 12 * d) →
    Hc Q (fun i => Z (b i)) (fun i => K (b i) + mix f k t U i) ≤ l + k * (rate * H - 4 * d)

set_option maxHeartbeats 1200000

theorem sample (P : FinProb Ω) (W : Ω → E) (n : ℕ) (hn : n ≤ 7) :
    Nonempty (Sample P W n) := by
  induction n with
  | zero =>
    refine ⟨Ω, P, id, fun _ => id, fun _ => rfl, fun _ h => h, by simp, ?_, by simp, ?_, ?_⟩
    · intro D C F _
      simpa using cnonneg P W F
    · intro A Z U t _
      have h : mix (fun _ => @id Ω) 0 t U = fun _ => 0 := by ext; simp [mix]
      simp only [h, cconst, Nat.cast_zero, zero_mul, sub_self, le_refl]
    · intro A Z K U t H d l k hk _ _ _ b _
      obtain rfl := Nat.eq_zero_of_le_zero hk
      simpa [mix] using b
  | succ n ih =>
    obtain ⟨R⟩ := ih (by omega)
    obtain ⟨S, g⟩ := glue (R.law.map W)
    let f (j : ℕ) (i : R.Γ × Ω) := if j = n then i.2 else R.f j i.1
    let b (i : R.Γ × Ω) := R.b i.1
    let M i := W (b i)
    have valid (i) (hi : i ∈ S.supp) := R.valid _ (g.mem i hi).1
    have elem (i) (hi : i ∈ S.supp) := (g.mem i hi).2.1
    have ctx (i) (hi : i ∈ S.supp) : M i = W i.2 := (g.mem i hi).2.2.symm
    have law : SameLaw S b P id := chain (g.left.map R.b) R.law
    have mixEq (U : Ω → ℝ) (t : ℕ → ℚ) (i : R.Γ × Ω) :
        mix f (n + 1) t U i = mix R.f n t U i.1 + (t n : ℝ) * U i.2 := by
      rw [mix_next]
      have h : mix f n t U i = mix R.f n t U i.1 := by
        apply sum_congr rfl
        intro j hj
        simp only [f, ite_eq_right (mem_range.mp hj).ne]
      rw [h]
      simp [f]
    refine ⟨_, S, b, f, law, valid, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi j hj
      unfold f
      split
      · exact elem i hi
      exact R.mem _ (g.mem i hi).1 _ (by omega)
    · intro D C F read
      let G (i : R.Γ) (j : Fin n) := D (R.f j i)
      have prev := R.lower D _ G (fun _ _ _ _ e j hj => congrFun e ⟨j, hj⟩)
      have l : Hc S M (fun i => (G i.1, D i.2)) ≤ Hc S M F := by
        apply cmono
        intro i hi k hk h
        refine Prod.ext (funext fun j => ?_) ?_
        · simpa only [G, f, ite_eq_right j.isLt.ne] using read i hi k hk h j (by omega)
        simpa only [f, ite_true] using read i hi k hk h n (by omega)
      have e : Hc S M (fun i => (G i.1, D i.2)) =
          Hc R.Q (fun i => W (R.b i)) G + Hc P W D := independent g G D
      push_cast
      change _ ≤ Hc S M F
      linarith only [prev, l, e]
    · intro U _
      by_cases hn : 0 = n
      · simp only [f, ite_eq_left hn]
        exact pull (W := W) (V := M) g.right ctx U
      simp only [f, ite_eq_right hn]
      exact (pull (W := fun i => W (R.b i)) (V := M) g.left (fun _ _ => rfl)
        (fun i => U (R.f 0 i))).trans (R.first U (by omega))
    · intro A Z U t z
      let B i := Z (b i)
      let X := mix R.f n t U
      let C := fun i : R.Γ × Ω => (X i.1, U i.2)
      let F := mix f (n + 1) t U
      have bz : Factors S B M := fun i hi k hk => z _ (valid i hi) _ (valid k hk)
      have first : Factors S F C := by
        intro i _ k _ e
        simp only [C, X, Prod.mk.injEq] at e
        simp only [F, mixEq, e.1, e.2]
      have c : Hc S B C ≤ Hc R.Q (fun i => Z (R.b i)) X + Hc P Z U :=
        (csub S B (fun i => X i.1) (fun i => U i.2)).trans (add_le_add
          (pull (V := B) (W := fun i => Z (R.b i)) g.left (fun _ _ => rfl) X).le
          (pull (V := B) (W := Z) g.right
            (fun i hi => z _ (valid i hi) _ (elem i hi) (ctx i hi)) U).le)
      have e : Hc S M C = Hc R.Q (fun i => W (R.b i)) X + Hc P W U := independent g X U
      have l : Hc R.Q (fun i => Z (R.b i)) X - Hc R.Q (fun i => W (R.b i)) X ≤
          n * (Hc P Z U - Hc P W U) := R.loss Z U t z
      change Hc S B F - Hc S M F ≤ ((n + 1 : ℕ) : ℝ) * (Hc P Z U - Hc P W U)
      push_cast
      linarith only [compress bz first, c, e, l]
    intro A Z K U t H d l k le h low sm lg ch
    rcases Nat.eq_or_lt_of_le le with rfl | le'
    case inr =>
      have keep (i : R.Γ × Ω) : mix f k t U i = mix R.f k t U i.1 := by
        apply sum_congr rfl
        intro j hj
        have lt := mem_range.mp hj
        simp only [f, ite_eq_right (show j ≠ n by omega)]
      simp only [keep]
      exact (pull (W := fun i => Z (R.b i)) (V := fun i => Z (b i)) g.left (fun _ _ => rfl)
        (fun i => K (R.b i) + mix R.f k t U i)).le.trans
        (R.pay Z K U t H d l k (by omega) h low sm lg ch)
    let B i := Z (b i)
    let J i := K (b i)
    let X := mix R.f n t U
    let Y (i : R.Γ × Ω) := X i.1
    let T (i : R.Γ × Ω) := U i.2
    let O (i : R.Γ) := K (R.b i)
    let N (i : R.Γ) := W (R.b i)
    let Z' (i : R.Γ) := Z (R.b i)
    have z : Factors P Z W := fun i hi k hk e => (Prod.mk.inj (h i hi k hk e)).1
    have bz : Factors S B M := fun i hi k hk => z _ (valid i hi) _ (valid k hk)
    have jk : Factors S J M := fun i hi k hk e =>
      (Prod.mk.inj (h _ (valid i hi) _ (valid k hk) e)).2
    have br (i) (hi : i ∈ S.supp) := h _ (valid i hi) _ (elem i hi) (ctx i hi)
    have ind : Hc S M ((J ⋈ₑ Y) ⋈ₑ T) = Hc S M (J ⋈ₑ Y) + Hc S M T :=
      (independent g (O ⋈ₑ X) U).trans (congrArg₂ (· + ·)
        (pull (W := N) (V := M) g.left (fun _ _ => rfl) (O ⋈ₑ X)).symm
        (pull (W := W) (V := M) g.right ctx U).symm)
    have sy : Hc S B Y - Hc S M Y ≤ n * d := by
      have l := (R.loss Z U t z).trans (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _))
      exact (congrArg₂ (· - ·) (pull (W := Z') (V := B) g.left (fun _ _ => rfl) X)
        (pull (W := N) (V := M) g.left (fun _ _ => rfl) X)).le.trans l
    have st : Hc S B T - Hc S M T ≤ d :=
      (congrArg₂ (· - ·) (pull (W := Z) (V := B) g.right (fun i hi => (Prod.mk.inj (br i hi)).1) U)
        (pull (W := W) (V := M) g.right ctx U)).le.trans low
    have q : Hc S B (fun i => J i + Y i) ≤ l + n * (rate * H - 4 * d) :=
      (pull (V := B) (W := Z') g.left (fun _ _ => rfl) (fun i => O i + X i)).le.trans
        (R.pay Z K U t H d l n le_rfl h low sm lg (fun j hj => ch j (by omega)))
    have w : Hc S B (fun i => J i + (t n : ℝ) * T i) ≤ l + rate * H - 12 * d := by
      refine le_trans ?_ (ch n (by omega))
      refine le_trans ?_ (pull (W := Z) (V := B) g.right (fun i hi => (Prod.mk.inj (br i hi)).1)
        (fun i => K i + (t n : ℝ) * U i)).le
      apply cmono
      intro i hi j hj e
      change J i + (t n : ℝ) * U i.2 = J j + (t n : ℝ) * U j.2
      rw [show J i = K i.2 from (Prod.mk.inj (br i hi)).2,
        show J j = K j.2 from (Prod.mk.inj (br j hj)).2]
      exact e
    have jk' : Hc S B J = Hc P Z K := pull (W := Z) (V := B) law (fun _ _ => rfl) K
    have dn : 0 ≤ d := (sub_nonneg.mpr (cdrop U z)).trans low
    have u := increment bz jk ((t n : ℝ)) ind
    change Hc S B (fun i => J i + mix f (n + 1) t U i) ≤ _
    simp only [mixEq]
    change Hc S B (fun i => J i + (Y i + (t n : ℝ) * T i)) ≤ _
    push_cast
    linarith only [u, sy, st, q, w, jk', sm, mul_le_mul_of_nonneg_right
      (show (n : ℝ) ≤ 6 by exact_mod_cast (show n ≤ 6 by omega)) dn]

end KatzTao.Adv.Path
