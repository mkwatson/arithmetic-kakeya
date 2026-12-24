module

public import KatzTao.Extension

@[expose] public section
/-! One direction controls all the requested translates, with no stopping time. -/
noncomputable section
open C3b Real Finset
namespace KatzTao.Adv.Path
open Flow AP
variable {F : Finset ℚ} {p m q : ℝ} {L : Family} {i : Site F}

/-- Remainder in the cubic estimate at the current exponent. -/
def slack (p h m : ℝ) := (3 + 2 * p - 2 * p ^ 2) * (m - p * h) - cubic p * h

/-- Upper bound for the increase in entropy when adjoining the remote shift. -/
def growth (p h m r : ℝ) :=
  (m - p * h + (slack p h m + eps * h - r) / (1 - p) ^ 2 + p * r) / (1 - p)

lemma allowance_eq (r : Range p) (i : Site F) (L : Family) (m : ℝ) :
    allowance p L.h m (i.q L + eps * L.h) =
      L.h + (slack p L.h m + eps * L.h - loss i L m) / (1 - p) ^ 2 := by
  have d := (sub_pos.mpr r.lt).ne'
  unfold allowance roof slack loss cubic
  field_simp
  ring

set_option maxHeartbeats 700000

open scoped Classical in
lemma third (good : Available p) (r : Range p) (i : Site F)
    (w a : ℚ) (ha : a ≠ 0) :
    ∃ S : Finset (Site F), Need F (fun L m =>
      (∀ j ∈ S, j.q L ≤ i.q L + eps * L.h) →
      ∀ (G : Corner L i.s i.v) (R : Link L i G),
        Hc R.P R.W (R.Y w a) ≤ L.h + growth p L.h m (loss i L m)) := by
  obtain ⟨T, dt, useT⟩ := good (insert w (insert i.u F))
  let d (t : ℚ) := (t - i.u) / (a * (t - w))
  have facts (t) (ht : t ∈ T) : t ≠ w ∧ t ≠ i.u ∧ t ∉ F := by
    simpa only [mem_insert, not_or] using disjoint_left.mp dt ht
  have nz (t) (ht : t ∈ T) : a * (t - w) ≠ 0 :=
    mul_ne_zero ha (sub_ne_zero.mpr (facts t ht).1)
  have ne (t) (ht : t ∈ T) : d t ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (facts t ht).2.1) (nz t ht)
  choose S U dis run using fun t : T => plan good r.pos r.lt i (ne t t.2)
    ∅ (disjoint_empty_left _)
  have tests : Need F (fun L m => ∀ t : T, L.cap (U t) m) := by
    refine ⟨T.attach.biUnion U, disjoint_left.mpr ?_, fun _ _ cap t x hx =>
      cap x (mem_biUnion.mpr ⟨t, mem_attach T t, hx⟩)⟩
    intro x hx
    obtain ⟨t, _, ht⟩ := mem_biUnion.mp hx
    exact disjoint_left.mp (dis t) ht
  have cp : Need F (fun L m => L.cap T m) :=
    ⟨T, disjoint_left.mpr (fun t ht => (facts t ht).2.2), fun _ _ h => h⟩
  refine ⟨T.attach.biUnion S, ((Need.atSite i).both (cp.both tests)).mono ?_⟩
  intro L m cap mx G R
  let z := allowance p L.h m (i.q L + eps * L.h)
  let y := Hc R.P R.W (R.Y w a)
  have top : p * (R.line w a).h ≤ m + z - y := by
    apply useT
    intro t ht
    have u := (run ⟨t, ht⟩ L m (i.q L + eps * L.h) (cap.2.2 _)
      (fun j hj => mx j (mem_biUnion.mpr ⟨⟨t, ht⟩, mem_attach _ _, hj⟩)) G).1
    exact (R.read (w := w) (facts t ht).2.1 (div_mul_cancel₀ _ (nz t ht))).trans
      (sub_le_sub_right (add_le_add (cap.2.1 t ht) (pay r cap.1 G (ne t ht) u)) _)
  have low : p * (2 * L.h - loss i L m - y) ≤ p * (R.line w a).h :=
    mul_le_mul_of_nonneg_left (R.full w a cap.1) r.pos.le
  change y ≤ _
  rw [← sub_le_iff_le_add', growth]
  apply (le_div_iff₀ (sub_pos.mpr r.lt)).mpr
  have eq : z = _ := allowance_eq r i L m
  linarith only [eq, low, top]

/-- A single coupling with a uniform guarantee for a finite set of scalars. -/
structure Remote (L : Family) (w : ℚ) (C : Finset ℚ) (p m : ℝ) where
  /-- Sample space. -/
  Ω : Type
  /-- Probability law on the sample space. -/
  P : FinProb Ω
  /-- Projection to the original line family. -/
  f : Ω → L.Ω
  mem : ∀ j ∈ P.supp, f j ∈ L.P.supp
  law : SameLaw P f L.P id
  /-- Auxiliary shift. -/
  K : Ω → ℝ
  /-- Loss of conditional entropy allowed for the shift. -/
  r : ℝ
  pos : 0 ≤ r
  size : Hc P (fun j => L.W (f j)) K = L.h
  info : L.h - r ≤ Hc P (fun j => (L.W (f j), L.X w (f j))) K
  small : ∀ a ∈ C, Hc P (fun j => L.W (f j)) (fun j => K j + (a : ℝ) * L.X w (f j)) ≤
    L.h + growth p L.h m r

open scoped Classical in
theorem remote (F : Finset ℚ) (w : ℚ) (C : Finset ℚ) (cn : ∀ a ∈ C, a ≠ 0)
    (good : Available p) (r : Range p) :
    Need F (fun L m => 0 < L.h → m ≤ 2 * L.h → Nonempty (Remote L w C p m)) := by
  let P (i : Site F) (L : Family) (m : ℝ) := Nonempty (Remote L w C p m)
  have test (i : Site F) : ∃ S : Finset (Site F), Need F (fun L m =>
      (∀ j ∈ S, j.q L ≤ i.q L + eps * L.h) → P i L m) := by
    choose S run using fun a : C => third good r i w a (cn _ a.2)
    refine ⟨C.attach.biUnion S, ((Need.atSite i).both (Need.many C.attach (fun a _ =>
        run a))).mono ?_⟩
    intro L m h mx
    obtain ⟨G⟩ := corner L i.s i.v
    obtain ⟨R⟩ := attach L i G
    exact ⟨_, R.P, R.f, R.mem, R.left, R.K, loss i L m, loss_nonneg h.1, R.size, R.joint w h.1,
      fun a ha => h.2 ⟨a, ha⟩ (mem_attach ..)
        (fun j hj => mx j (mem_biUnion.mpr ⟨⟨a, ha⟩, mem_attach .., hj⟩)) G R⟩
  obtain ⟨S, h⟩ := peak F P test
  exact h.mono (fun L m a b c => (a b c).choose_spec.2)

end KatzTao.Adv.Path
