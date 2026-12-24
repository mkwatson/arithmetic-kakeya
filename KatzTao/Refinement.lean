module

public import KatzTao.Witness

@[expose] public section
/-! Glue each witness over its own position. To estimate one sum, keep
all the other conditions and omit just this witness's shift. -/
noncomputable section
open C3b Real Finset
namespace KatzTao.Adv.Path
open Flow AP

variable {Ω Λ A B E I : Type} {P : FinProb Ω} {Q : FinProb Λ} {W : Ω → E}
  {V : Λ → E} {Z : Ω → A} {K : Ω → ℝ} {U : Λ → B} {R : FinProb (Ω × Λ)}

lemma keepLeft (g : Glue P Q W V R) (a : Factors P W Z) (K : Ω → ℝ) (U : Λ → B) :
    Hc P Z K ≤ Hc R (fun i => (Z i.1, U i.2)) (fun i => K i.1) := by
  let S (i : Ω × Λ) := W i.1
  let Y (i : Ω × Λ) := Z i.1
  let T (i : Ω × Λ) := U i.2
  let X (i : Ω × Λ) := K i.1
  have ind : Hc R S (T ⋈ₑ Y ⋈ₑ X) = Hc R S T + Hc R S (Y ⋈ₑ X) := by
    rw [cswap, add_comm]
    exact (independent g (Z ⋈ₑ K) U).trans (congrArg₂ (· + ·)
      (pull (W := W) (V := S) g.left (fun _ _ => rfl) (Z ⋈ₑ K)).symm
      (pull (W := V) (V := S) g.right (fun _ hi => (g.mem _ hi).2.2.symm) U).symm)
  have s : Factors R S Y := fun _ hi _ hj => a _ (g.mem _ hi).1 _ (g.mem _ hj).1
  have h := learn X s ind
  rw [sub_self, sub_nonpos] at h
  exact (pull (W := Z) (V := Y) g.left (fun _ _ => rfl) K).ge.trans h

/-- A shift whose condition can be removed individually. -/
def Bound (P : FinProb Ω) (W : Ω → E) (M : Ω → I) (D X : Ω → ℝ)
    (C : Finset ℚ) (H d : ℝ) : Prop :=
  ∃ (A : Type) (Z : Ω → A) (K : Ω → ℝ) (b : ℝ), Factors P W Z ∧
    Factors P (Z ⋈ₑ K) M ∧ Factors P M (Z ⋈ₑ K) ∧ b ≤ width * H ∧ 0 ≤ d ∧
    Hc P Z K ≤ b ∧ b - d ≤ Hc P (Z ⋈ₑ D) K ∧
    ∀ a ∈ C, Hc P Z (fun i => K i + (a : ℝ) * X i) ≤ b + rate * H - 12 * d

variable {L : Family} {w : ℕ → ℚ} {C : ℕ → Finset ℚ}

/-- A joint realization of the selected nodes with a common record of the extra information. -/
structure Pack (L : Family) (w : ℕ → ℚ) (C : ℕ → Finset ℚ) (J : Finset ℕ) where
  /-- Sample space. -/
  Ω : Type
  /-- Type of the conditioning observation. -/
  E : Type
  /-- Probability law on the sample space. -/
  P : FinProb Ω
  /-- Projection to the original line family. -/
  f : Ω → L.Ω
  law : SameLaw P f L.P id
  mem : ∀ i ∈ P.supp, f i ∈ L.P.supp
  /-- Joint conditioning observation. -/
  M : Ω → E
  fac : Factors P (fun i => L.W (f i)) M
  /-- Loss charged to each node. -/
  d : ℕ → ℝ
  cost : L.h - Hc P M (fun i => L.D (f i)) ≤ ∑ t ∈ J, d t
  ok : ∀ t ∈ J, Bound P (fun i => L.W (f i)) M (fun i => L.D (f i))
    (fun i => L.X (w t) (f i)) (C t) L.h (d t)

set_option maxHeartbeats 400000

lemma pack (J : Finset ℕ) (pick : ∀ t ∈ J, Nonempty (Ticket L (w t) (C t))) :
    Nonempty (Pack L w C J) := by
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨_, _, L.P, id, fun _ => rfl, fun _ h => h, L.W, fun _ _ _ _ e => e,
      fun _ => 0, by simp [Family.h], by simp⟩
  | @insert t J ht ih =>
    obtain ⟨A⟩ := ih (fun j hj => pick j (mem_insert_of_mem hj))
    obtain ⟨B⟩ := pick t (mem_insert_self ..)
    let W i := L.W (A.f i)
    let D i := L.D (A.f i)
    let X i := L.X (w t) (A.f i)
    let N := B.Z ⋈ₑ B.K
    have key : SameLaw A.P (W ⋈ₑ X) B.P (B.V ⋈ₑ B.X) :=
      chain (A.law.map (L.W ⋈ₑ L.X (w t))) (fun u => (B.key u).symm)
    obtain ⟨R, g⟩ := glue key
    let M (i : A.Ω × B.Ω) := (A.M i.1, N i.2)
    let d (j : ℕ) := if j = t then B.d else A.d j
    have ctx (i) (hi : i ∈ R.supp) := Prod.mk.inj (g.mem i hi).2.2
    have det : Factors A.P X D :=
      fun _ hi _ hj => L.determines _ _ (A.mem _ hi) _ (A.mem _ hj)
    have fac : Factors B.P B.V N := fun _ hi _ hj e => B.base _ hi _ hj (Prod.mk.inj e).1
    refine ⟨_, _, R, fun i => A.f i.1, chain (g.left.map A.f) A.law,
      fun _ hi => A.mem _ (g.mem _ hi).1, M,
      fun _ hi _ hj e => A.fac _ (g.mem _ hi).1 _ (g.mem _ hj).1 (Prod.mk.inj e).1, d, ?_, ?_⟩
    · have l : Hc A.P A.M D - Hc R M (fun i => D i.1) ≤ B.d :=
        ((joined g A.fac fac).1 _ D).trans B.loss
      rw [sum_insert ht, show d t = B.d by simp [d],
        sum_congr (s₁ := J) (s₂ := J) (f := d) (g := A.d) rfl
          (fun j hj => ite_eq_right (show j ≠ t from fun e => ht (e ▸ hj)))]
      have c : L.h - Hc A.P A.M D ≤ ∑ j ∈ J, A.d j := A.cost
      change L.h - Hc R M (fun i => D i.1) ≤ _
      linarith only [c, l]
    intro j hj
    rcases mem_insert.mp hj with same | old
    · subst j
      rw [show d t = B.d by simp [d]]
      let Z (i : A.Ω × B.Ω) := (B.Z i.2, A.M i.1)
      let K (i : A.Ω × B.Ω) := B.K i.2
      have down (F : B.Ω → ℝ) : Hc R Z (fun i => F i.2) ≤ Hc B.P B.Z F :=
        (cdrop (P := R) (Y := Z) (fun i => F i.2) (W := fun i => B.Z i.2) (fun _ _ _ _ e =>
            (Prod.mk.inj e).1)).trans
          (pull (W := B.Z) (V := fun i : A.Ω × B.Ω => B.Z i.2) g.right (fun _ _ => rfl) F).le
      refine ⟨_, Z, K, B.b, ?_, ?_, ?_, B.width, B.dn, (down B.K).trans B.size, ?_, ?_⟩
      · intro i hi k hk e
        exact A.fac _ (g.mem _ hi).1 _ (g.mem _ hk).1 (Prod.mk.inj e).2
      · intro _ _ _ _ e
        simp only [M, N, Z, K, pair, Prod.mk.injEq] at e ⊢
        exact ⟨⟨e.2.1, e.1⟩, e.2.2⟩
      · intro _ _ _ _ e
        simp only [M, N, Z, K, pair, Prod.mk.injEq] at e ⊢
        exact ⟨e.1.2, e.1.1, e.2⟩
      · have rel : Factors B.P (B.V ⋈ₑ B.X) (B.Z ⋈ₑ B.X) :=
          fun _ hi _ hk e => Prod.ext (B.base _ hi _ hk (Prod.mk.inj e).1) (Prod.mk.inj e).2
        have pz := learn (P := R) (W := fun i => (W i.1, X i.1)) (Z := fun i => (W i.1, X i.1))
          (U := fun i => (B.Z i.2, B.X i.2)) (V := fun i => (A.M i.1, D i.1)) K
          (fun i hi k hk e => (g.mem i hi).2.2.symm.trans
            ((rel _ (g.mem _ hi).2.1 _ (g.mem _ hk).2.1 e).trans (g.mem k hk).2.2))
          ((independent g (A.M ⋈ₑ D) ((B.Z ⋈ₑ B.X) ⋈ₑ B.K)).trans (congrArg₂ (· + ·)
            (pull (W := W ⋈ₑ X) (V := fun i : A.Ω × B.Ω => (W i.1, X i.1)) g.left (fun _ _ => rfl)
                (A.M ⋈ₑ D)).symm
            (pull (W := B.V ⋈ₑ B.X) (V := fun i : A.Ω × B.Ω => (W i.1, X i.1)) g.right
              (fun _ hi => (g.mem _ hi).2.2.symm) ((B.Z ⋈ₑ B.X) ⋈ₑ B.K)).symm))
        rw [sub_self, sub_nonpos] at pz
        refine B.info.trans ((pull (W := B.Z ⋈ₑ B.X) (V := fun i : A.Ω × B.Ω => (B.Z i.2, B.X i.2))
          g.right (fun _ _ => rfl) B.K).ge.trans (pz.trans (cdrop K ?_)))
        intro i hi k hk e
        simp only [pair, Prod.mk.injEq] at e
        exact Prod.ext (Prod.ext e.1.1 e.2.1) e.2.2
      intro a ha
      refine le_trans (cmono _ ?_) ((down (fun i => B.K i + (a : ℝ) * B.X i)).trans (B.cost a ha))
      intro i hi k hk e
      change B.K i.2 + (a : ℝ) * X i.1 = B.K k.2 + (a : ℝ) * X k.1
      rw [← (ctx i hi).2, ← (ctx k hk).2]
      exact e
    have ne : j ≠ t := fun e => ht (e ▸ old)
    rw [show d j = A.d j by simp [d, ne]]
    obtain ⟨E, Z, K, b, bz, mz, zm, bw, dn, sz, inf, cap⟩ := A.ok j old
    let Y (i : A.Ω × B.Ω) := (Z i.1, N i.2)
    let J (i : A.Ω × B.Ω) := K i.1
    have down (F : A.Ω → ℝ) : Hc R Y (fun i => F i.1) ≤ Hc A.P Z F :=
      (cdrop (P := R) (Y := Y) (fun i => F i.1) (W := fun i => Z i.1) (fun _ _ _ _ e =>
          (Prod.mk.inj e).1)).trans
        (pull (W := Z) (V := fun i : A.Ω × B.Ω => Z i.1) g.left (fun _ _ => rfl) F).le
    refine ⟨E × _, Y, J, b, fun _ hi _ hk e => bz _ (g.mem _ hi).1 _ (g.mem _ hk).1 (Prod.mk.inj
        e).1,
      ?_, ?_, bw, dn, (down K).trans sz, ?_, fun a ha => (down (fun i => K i + (a : ℝ) * L.X (w j)
          (A.f i))).trans (cap a ha)⟩
    · intro i hi k hk e
      have u := Prod.mk.inj (mz _ (g.mem _ hi).1 _ (g.mem _ hk).1 (Prod.mk.inj e).1)
      exact Prod.ext (Prod.ext u.1 (Prod.mk.inj e).2) u.2
    · intro i hi k hk e
      simp only [Y, J, pair, Prod.mk.injEq] at e
      exact Prod.ext (zm _ (g.mem _ hi).1 _ (g.mem _ hk).1 (Prod.ext e.1.1 e.2)) e.1.2
    have rel : Factors A.P (W ⋈ₑ X) (Z ⋈ₑ D) := fun _ hi _ hk e =>
      Prod.ext (bz _ hi _ hk (Prod.mk.inj e).1) (det _ hi _ hk (Prod.mk.inj e).2)
    refine inf.trans ((keepLeft g rel K N).trans (cdrop J ?_))
    intro i hi k hk e
    simp only [pair, Prod.mk.injEq] at e
    exact Prod.ext (Prod.ext e.1.1 e.2) e.1.2

end KatzTao.Adv.Path
