module

public import KatzTao.Balance

@[expose] public section
/-! A refinement attached to a single outer position. -/
noncomputable section
open C3b Real Finset
namespace KatzTao.Adv.Path
open Flow AP

/-- A joint law controlling the cost of adding a shift to the reading at `w`. -/
structure Ticket (L : Family) (w : ℚ) (C : Finset ℚ) where
  /-- Sample space. -/
  Ω : Type
  /-- Type of the conditioning observation. -/
  E : Type
  /-- Probability law on the sample space. -/
  P : FinProb Ω
  /-- Original conditioning observation. -/
  V : Ω → L.E
  /-- Refined conditioning observation. -/
  Z : Ω → E
  /-- Auxiliary shift. -/
  K : Ω → ℝ
  /-- Reading at the chosen node. -/
  X : Ω → ℝ
  key : SameLaw P (V ⋈ₑ X) L.P (L.W ⋈ₑ L.X w)
  base : Factors P V Z
  /-- Upper bound for the entropy of the shift. -/
  b : ℝ
  /-- Allowable loss after adjoining the shift. -/
  d : ℝ
  dn : 0 ≤ d
  width : b ≤ Path.width * L.h
  loss : Hc P V X - Hc P (Z ⋈ₑ K) X ≤ d
  size : Hc P Z K ≤ b
  info : b - d ≤ Hc P (Z ⋈ₑ X) K
  cost : ∀ a ∈ C, Hc P Z (fun j => K j + (a : ℝ) * X j) ≤ b + rate * L.h - 12 * d

variable {L : Family} {F C : Finset ℚ} {p m : ℝ} {i : Site F}

set_option maxHeartbeats 600000

lemma ticket (z : Zone p) (pos : 0 < L.h) (lo : p * L.h ≤ m) (up : m ≤ T p * L.h)
    (cap : L.cap (base i) m) (G : Corner L i.s i.v)
    (top : p * (G.inner i.u 1).h ≤ levelAt p L.h m (i.q L) (Hc G.P G.W (G.Y i.u 1)))
    (pick : 0 < (G.inner i.u 1).h →
      levelAt p L.h m (i.q L) (Hc G.P G.W (G.Y i.u 1)) ≤ 2 * (G.inner i.u 1).h →
      Nonempty (Remote (G.inner i.u 1) i.u C p
        (levelAt p L.h m (i.q L) (Hc G.P G.W (G.Y i.u 1))))) :
    Nonempty (Ticket L i.u C) := by
  let B := G.inner i.u 1
  let y := Hc G.P G.W (G.Y i.u 1)
  let v := y - L.h + loss i L m
  let n := levelAt p L.h m (i.q L) y
  have joint : L.h + L.x i.u - loss i L m ≤ Hc G.P G.W (G.X i.u ⋈ₑ G.Y i.u 1) := by
    unfold loss Site.q
    linarith only [G.joint i.u 1 one_ne_zero, cap i.u (by simp [base]), cap i.v (by simp [base])]
  have yl : L.h - loss i L m ≤ y := by
    have h := csub G.P G.W (G.X i.u) (G.Y i.u 1)
    rw [G.entropy_projection] at h
    unfold y
    linarith only [h, joint]
  have hn : 0 ≤ v := by unfold v; linarith only [yl]
  have mass : 3 * L.h - 2 * m - y ≤ B.h := by
    unfold B y
    linarith only [G.full i.u 1 i.sv one_ne_zero, cap i.s (by simp [base]),
        cap i.v (by simp [base])]
  obtain ⟨bp, bw, en, paid⟩ := balance (q := i.q L) (n := n) z pos lo up
    (sub_nonneg.mp (loss_nonneg cap)) yl mass top rfl
  obtain ⟨R⟩ := pick bp en
  have bound := charge z pos bp bw hn R.pos top paid
  let V (j : R.Ω) := G.W (R.f j)
  let Z (j : R.Ω) := B.W (R.f j)
  let X (j : R.Ω) := B.X i.u (R.f j)
  have law : SameLaw R.P (fun j => G.a (R.f j)) L.P id :=
    chain (R.law.map G.a) G.left
  have a : Hc R.P V X = L.x i.u :=
    pull (W := L.W) (V := V) law (fun _ _ => rfl) (L.X i.u)
  have b : Hc R.P Z X = Hc G.P G.W (G.X i.u ⋈ₑ G.Y i.u 1) - y :=
    (pull (W := B.W) (V := Z) R.law (fun _ _ => rfl) (B.X i.u)).trans
      (cchain G.P G.W (G.Y i.u 1) (G.X i.u))
  have c : B.h - R.r ≤ Hc R.P (Z ⋈ₑ X) R.K := R.info
  have k : Hc R.P Z R.K = B.h := R.size
  refine ⟨_, _, R.P, V, Z, R.K, X, law.map (L.W ⋈ₑ L.X i.u),
    fun _ _ _ _ h => (Prod.mk.inj h).1, B.h, v + R.r, add_nonneg hn R.pos, bw, ?_, k.le, ?_, ?_⟩
  · have w := split R.P Z R.K X
    unfold v
    linarith only [w, a, b, k, c, joint]
  · linarith only [c, hn]
  intro u hu
  have l : Hc R.P Z (fun j => R.K j + (u : ℝ) * X j) ≤ B.h + growth p B.h n R.r := R.small _ hu
  change growth p B.h n R.r + 12 * (v + R.r) ≤ _ at bound
  linarith only [l, bound]

theorem exists_ticket (F : Finset ℚ) (C : ℚ → Finset ℚ) (cn : ∀ t ∉ F, ∀ a ∈ C t, a ≠ 0)
    (good : Available p) (z : Zone p) :
    ∃ S : Finset ℚ, Need F (fun L m => 0 < L.h → p * L.h ≤ m → m ≤ T p * L.h →
      ∃ w ∈ S, w ∉ F ∧ Nonempty (Ticket L w (C w))) := by
  let P (i : Site F) (L : Family) (m : ℝ) := 0 < L.h → p * L.h ≤ m → m ≤ T p * L.h →
    Nonempty (Ticket L i.u (C i.u))
  have test (i : Site F) : ∃ S : Finset (Site F), Need F (fun L m =>
      (∀ j ∈ S, j.q L ≤ i.q L + eps * L.h) → P i L m) := by
    obtain ⟨U, d, run⟩ := remote (mask i) i.u (C i.u) (cn i.u i.fu) good z.range
    obtain ⟨S, A, free, h⟩ := plan good z.range.pos z.range.lt i (one_ne_zero : (1 : ℚ) ≠ 0) U d
    have cp : Need F (fun L m => L.cap A m) := ⟨A, free, fun _ _ a => a⟩
    refine ⟨S, ((Need.atSite i).both cp).mono ?_⟩
    intro L m use mx pos lo up
    obtain ⟨G⟩ := corner L i.s i.v
    have v := h L m (i.q L + eps * L.h) use.2 mx G
    exact ticket z pos lo up use.1 G v.1 (run _ _ v.2)
  obtain ⟨S, h⟩ := peak F P test
  refine ⟨S.image Site.u, h.mono ?_⟩
  intro L m a pos lo up
  obtain ⟨i, hi, k⟩ := a pos (by
    linarith only [pos, up, mul_le_mul_of_nonneg_right z.bounds.2.2 pos.le])
  exact ⟨i.u, mem_image_of_mem _ hi, i.fu, k pos lo up⟩

end KatzTao.Adv.Path
