module

public import KatzTao.Selection
public import KatzTao.Lift

@[expose] public section
/-! Add a fourth line on the left of a Katz–Tao corner. -/
noncomputable section
open C3b Real Finset
namespace KatzTao.Adv.Path
open Flow AP

variable {F : Finset ℚ} {p m q : ℝ} {L : Family} {i : Site F}

/-- Error tolerance in the extension estimate. -/
def eps : ℝ := 1 / 10 ^ 10

open scoped Classical in
/-- A local maximum up to a prescribed tolerance. A test can request any
finite list of successor sites, before the law is known. -/
theorem peak (F : Finset ℚ) (P : Site F → Family → ℝ → Prop)
    (test : ∀ i, ∃ S : Finset (Site F), Need F (fun L m =>
      (∀ j ∈ S, j.q L ≤ i.q L + eps * L.h) → P i L m)) :
    ∃ S : Finset (Site F), Need F (fun L m => 0 < L.h → m ≤ 2 * L.h → ∃ i ∈ S, P i L m) := by
  have visit (n : ℕ) (i : Site F) :
      ∃ S : Finset (Site F), Need F (fun L m =>
        2 * m < i.q L + n * (eps * L.h) → ∃ j ∈ S, P j L m) := by
    induction n generalizing i with
    | zero =>
      refine ⟨∅, (Need.atSite i).mono (fun L m cap hi => ?_)⟩
      exfalso
      unfold Site.q at hi
      rw [Nat.cast_zero, zero_mul, add_zero] at hi
      linarith only [hi, L.q_le i.s i.u i.v, cap i.u (by simp [base]), cap i.v (by simp [base])]
    | succ n ih =>
      obtain ⟨T, h⟩ := test i
      choose S hs using ih
      refine ⟨insert i (T.biUnion S), (h.both (Need.many T (fun j _ => hs j))).mono ?_⟩
      intro L m run hi
      by_cases ok : ∀ j ∈ T, j.q L ≤ i.q L + eps * L.h
      · exact ⟨i, mem_insert_self .., run.1 ok⟩
      push Not at ok
      obtain ⟨j, hj, up⟩ := ok
      rw [Nat.cast_succ, add_mul, one_mul] at hi
      obtain ⟨k, hk, u⟩ := run.2 j hj (by linarith only [hi, up])
      exact ⟨k, mem_insert_of_mem (mem_biUnion.mpr ⟨j, hj, hk⟩), u⟩
  obtain ⟨i⟩ := site_exists F
  obtain ⟨S, h⟩ := visit 50000000000 i
  refine ⟨S, h.mono ?_⟩
  intro L m t pos bd
  apply t
  have hq : 0 ≤ i.q L := cnonneg _ _ _
  unfold eps
  push_cast
  linarith only [pos, bd, hq]

/-- Deficit of the paired entropy from twice the single-reading bound. -/
def loss (i : Site F) (L : Family) (m : ℝ) := 2 * m - i.q L

lemma loss_nonneg (cap : L.cap (base i) m) : 0 ≤ loss i L m := by
  unfold loss Site.q
  linarith only [L.q_le i.s i.u i.v, cap i.u (by simp [base]), cap i.v (by simp [base])]

/-- Remaining entropy budget after applying the corner estimate. -/
def allowance (p h m q : ℝ) := (m + roof p h m q - p * (3 * h - 2 * m)) / (1 - p)

lemma pay (r : Range p) (cap : L.cap (base i) m) (G : Corner L i.s i.v)
    {c : ℚ} (hc : c ≠ 0)
    (up : p * (G.inner i.u c).h ≤ m + roof p L.h m q - Hc G.P G.W (G.Y i.u c)) :
    Hc G.P G.W (G.Y i.u c) ≤ allowance p L.h m q := by
  have lo : 3 * L.h - 2 * m - Hc G.P G.W (G.Y i.u c) ≤ (G.inner i.u c).h := by
    linarith only [G.full i.u c i.sv hc, cap i.s (by simp [base]), cap i.v (by simp [base])]
  apply (le_div_iff₀ (sub_pos.mpr r.lt)).mpr
  linarith only [up, mul_le_mul_of_nonneg_left lo r.pos.le]

/-- The two remote directions see only the dependence between the two
outer observations of the middle pair. -/
structure Link (L : Family) {F : Finset ℚ} (i : Site F) (G : Corner L i.s i.v) where
  /-- Sample space. -/
  Ω : Type
  /-- Probability law on the sample space. -/
  P : FinProb Ω
  /-- Projection to the original line family. -/
  f : Ω → L.Ω
  /-- Projection to the corner. -/
  g : Ω → G.Ω
  mem : ∀ x ∈ P.supp, f x ∈ L.P.supp
  left : SameLaw P f L.P id
  right : SameLaw P g G.P id
  ctx : ∀ x ∈ P.supp, L.W (f x) = G.W (g x)
  meet : ∀ x ∈ P.supp, L.X i.u (f x) = G.X i.u (g x)
  mass : 2 * L.h + i.q L - L.x i.u - L.x i.v ≤
    Hc P (fun x => L.W (f x)) (fun x => (L.D (f x), G.D (g x)))

set_option maxHeartbeats 650000

theorem attach (L : Family) (i : Site F) (G : Corner L i.s i.v) :
    Nonempty (Link L i G) := by
  have law : SameLaw L.P (L.W ⋈ₑ L.X i.u) G.P (G.W ⋈ₑ G.X i.u) :=
    fun t => (G.left.map (L.W ⋈ₑ L.X i.u) t).symm
  obtain ⟨R, h⟩ := glue law
  let V (x : L.Ω × G.Ω) := L.W x.1
  let X (x : L.Ω × G.Ω) := L.X i.u x.1
  let E (x : L.Ω × G.Ω) := (L.D x.1, G.D x.2)
  refine ⟨_, R, Prod.fst, Prod.snd, fun x hx => (h.mem x hx).1, h.left, h.right,
    fun x hx => (Prod.mk.inj (h.mem x hx).2.2).1.symm,
    fun x hx => (Prod.mk.inj (h.mem x hx).2.2).2.symm, ?_⟩
  have ci : Hc R (V ⋈ₑ X) E =
      Hc L.P (L.W ⋈ₑ L.X i.u) L.D + Hc G.P (G.W ⋈ₑ G.X i.u) G.D :=
    independent h L.D G.D
  have xx : Hc R V X = L.x i.u :=
    pull (W := L.W) (V := V) h.left (fun _ _ => rfl) (L.X i.u)
  have f : Hc R V (E ⋈ₑ X) ≤ Hc R V E := cmono _ (fun x hx y hy e =>
    Prod.ext e (L.determines i.u _ (h.mem _ hx).1 _ (h.mem _ hy).1 (Prod.mk.inj e).1))
  have a : L.h ≤ Hc L.P L.W (L.D ⋈ₑ L.X i.u) := cmono _ (fun _ _ _ _ e => (Prod.mk.inj e).1)
  rw [cchain, cchain L.P, cchain G.P, G.entropy_projection, xx] at ci
  change _ ≤ Hc R V E
  unfold Site.q
  have d := G.dense i.u
  unfold Family.x at *
  linarith only [ci, a, f, d]

namespace Link
variable {G : Corner L i.s i.v} (R : Link L i G)

/-- Common information pulled back to the coupled space. -/
def W (x : R.Ω) := L.W (R.f x)

/-- The shift supplied by the remote line. -/
def K (x : R.Ω) := G.D (R.g x)

/-- Reading of the first line in the coupling. -/
def X (w : ℚ) (x : R.Ω) := L.X w (R.f x)

/-- The remote shift plus a multiple of the first reading. -/
def Y (w a : ℚ) (x : R.Ω) := R.K x + (a : ℝ) * R.X w x

/-- First line conditioned on the additional observation. -/
def line (w a : ℚ) : Family :=
  ⟨R.Ω, _, R.P, R.W ⋈ₑ R.Y w a, fun x => L.A (R.f x), fun x => L.D (R.f x),
    fun _ hx _ hy => L.det _ (R.mem _ hx) _ (R.mem _ hy)⟩

lemma size : Hc R.P R.W R.K = L.h :=
  (pull (W := G.W) (V := R.W) R.right R.ctx G.D).trans G.entropy_difference

lemma joint (w : ℚ) (cap : L.cap (base i) m) :
    L.h - loss i L m ≤ Hc R.P (R.W ⋈ₑ R.X w) R.K := by
  have up := cmarginal R.W R.K (P := R.P) (X := R.X w) (Y := fun j => L.D (R.f j))
    (fun _ hj _ hk => L.determines w _ (R.mem _ hj) _ (R.mem _ hk))
  have sp := split R.P R.W R.K (R.X w)
  rw [R.size] at sp
  rw [cchain R.P R.W R.K (fun j => L.D (R.f j)),
    pull (W := L.W) (V := R.W) R.left (fun _ _ => rfl) L.D, R.size] at up
  have a : 2 * L.h + i.q L - L.x i.u - L.x i.v ≤
      Hc R.P R.W ((fun j => L.D (R.f j)) ⋈ₑ R.K) := R.mass
  unfold loss
  unfold Family.h at *
  linarith only [up, sp, a, cap i.u (by simp [base]), cap i.v (by simp [base])]

lemma full (w a : ℚ) (cap : L.cap (base i) m) :
    2 * L.h - loss i L m - Hc R.P R.W (R.Y w a) ≤ (R.line w a).h := by
  change _ ≤ Hc R.P (R.W ⋈ₑ R.Y w a) (fun x => L.D (R.f x))
  rw [cchain]
  apply sub_le_sub_right
  refine le_trans ?_ (le_trans R.mass (cmono _ ?_))
  · unfold loss
    linarith only [cap i.u (by simp [base]), cap i.v (by simp [base])]
  intro x hx y hy e
  have l : R.X w x = R.X w y := L.determines w _ (R.mem _ hx) _ (R.mem _ hy) (Prod.mk.inj e).1
  have h := (Prod.mk.inj e).2
  unfold Y at h
  rw [l] at h
  exact Prod.ext (Prod.mk.inj e).1 (add_right_cancel h)

lemma read {w a t d : ℚ} (ne : t ≠ i.u)
    (eq : d * (a * (t - w)) = t - i.u) :
    (R.line w a).x t ≤ L.x t + Hc G.P G.W (G.Y i.u d) - Hc R.P R.W (R.Y w a) := by
  let J (x : R.Ω) := G.Y i.u d (R.g x)
  have x : Hc R.P R.W (R.X t) = L.x t :=
    pull (W := L.W) (V := R.W) R.left (fun _ _ => rfl) (L.X t)
  have j : Hc R.P R.W J = Hc G.P G.W (G.Y i.u d) :=
    pull (W := G.W) (V := R.W) R.right R.ctx (G.Y i.u d)
  change Hc R.P (R.W ⋈ₑ R.Y w a) (R.X t) ≤ _
  rw [cchain, ← x, ← j]
  apply sub_le_sub_right
  refine le_trans (cmono _ ?_) (csub R.P R.W (R.X t) J)
  intro x hx y hy e
  have o : (d : ℝ) * (a * (t - w)) = (t : ℝ) - i.u := by exact_mod_cast eq
  have b := (Prod.mk.inj e).2
  unfold J Corner.Y at b
  rw [← R.meet x hx, ← R.meet y hy] at b
  refine Prod.ext (Prod.mk.inj e).1 ?_
  apply mul_left_cancel₀ (show (t : ℝ) - i.u ≠ 0 by exact_mod_cast sub_ne_zero.mpr ne)
  have z := (Prod.mk.inj e).1
  unfold Y K X Family.X pos at *
  linear_combination ((a : ℝ) * ((w : ℝ) - i.u)) * z + ((a : ℝ) * (t - w)) * b -
    (G.D (R.g x) - G.D (R.g y)) * o

end Link
end KatzTao.Adv.Path
