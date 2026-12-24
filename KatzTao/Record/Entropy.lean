module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp

@[expose] public section
/-! Finite measures with total mass one. No finiteness assumption on the ambient types. -/
noncomputable section
open Finset Real
namespace C3b
universe u

/-- A probability measure given by finitely many nonnegative weights. -/
structure FinProb (Ω : Type u) where
  /-- Finite set carrying the mass. -/
  supp : Finset Ω
  /-- Weight of an outcome. -/
  w : Ω → ℝ
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x ∈ supp, w x = 1
  outside : ∀ x, x ∉ supp → w x = 0

variable {Ω Λ α β γ : Type u} (P : FinProb Ω)

/-- Expectation with respect to the finite law. -/
def FinProb.avg (f : Ω → ℝ) := ∑ x ∈ P.supp, P.w x * f x

open scoped Classical in
/-- Total weight of the fibre over a value. -/
def FinProb.push (f : Ω → α) (a : α) := ∑ x ∈ P.supp with f x = a, P.w x

open scoped Classical in
/-- Shannon entropy of the image law, using natural logarithms. -/
def ent (f : Ω → α) := -∑ a ∈ P.supp.image f, P.push f a * log (P.push f a)

/-- Agreement of expectations against every real test function. -/
def SameLaw (f : Ω → α) (Q : FinProb Λ) (g : Λ → α) :=
  ∀ t : α → ℝ, P.avg (fun x => t (f x)) = Q.avg (fun y => t (g y))

/-- On the support of the law, the second observation determines the first. -/
def Factors (f : Ω → α) (g : Ω → β) :=
  ∀ x ∈ P.supp, ∀ y ∈ P.supp, g x = g y → f x = f y

lemma FinProb.avg_congr {f g : Ω → ℝ} (h : ∀ x ∈ P.supp, f x = g x) : P.avg f = P.avg g :=
  sum_congr rfl fun x hx => congrArg _ (h x hx)

lemma FinProb.avg_add (f g : Ω → ℝ) : P.avg (fun x => f x + g x) = P.avg f + P.avg g := by
  simp [avg, mul_add, sum_add_distrib]

lemma FinProb.avg_sub (f g : Ω → ℝ) : P.avg (fun x => f x - g x) = P.avg f - P.avg g := by
  simp [avg, mul_sub, sum_sub_distrib]

lemma FinProb.avg_mul (a : ℝ) (f : Ω → ℝ) : P.avg (fun x => a * f x) = a * P.avg f := by
  simp [avg, mul_sum, mul_left_comm]

lemma FinProb.avg_const (a : ℝ) : P.avg (fun _ => a) = a := by
  rw [avg, ← sum_mul, P.total, one_mul]

lemma FinProb.avg_mono {f g : Ω → ℝ} (h : ∀ x ∈ P.supp, 0 < P.w x → f x ≤ g x) :
    P.avg f ≤ P.avg g := by
  apply sum_le_sum
  intro x hx
  rcases (P.nonneg x).eq_or_lt with e | e
  · simp [← e]
  exact mul_le_mul_of_nonneg_left (h x hx e) e.le

open scoped Classical in
lemma FinProb.push_indicator (f : Ω → α) (a : α) :
    P.push f a = P.avg (fun x => if f x = a then 1 else 0) := by
  simp [push, avg, sum_filter]

open scoped Classical in
lemma FinProb.group (f : Ω → α) (t : α → ℝ) :
    (∑ a ∈ P.supp.image f, P.push f a * t a) = P.avg (fun x => t (f x)) := by
  unfold avg
  rw [← sum_fiberwise_of_maps_to (g := f) (t := P.supp.image f)
    (fun x hx => mem_image_of_mem _ hx)]
  apply sum_congr rfl
  intro a _
  rw [push, sum_mul]
  exact sum_congr rfl fun x hx => by dsimp; rw [(mem_filter.mp hx).2]

lemma FinProb.push_nonneg (f : Ω → α) (a : α) : 0 ≤ P.push f a :=
  sum_nonneg fun x _ => P.nonneg x

open scoped Classical in
lemma FinProb.push_total (f : Ω → α) : ∑ a ∈ P.supp.image f, P.push f a = 1 := by
  simpa [P.avg_const] using P.group f (fun _ => 1)

open scoped Classical in
lemma FinProb.push_le (f : Ω → α) (a : α) : P.push f a ≤ 1 := by
  rw [← P.total]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => P.nonneg x

open scoped Classical in
lemma FinProb.push_pos (f : Ω → α) (x : Ω) (hx : x ∈ P.supp) (hp : 0 < P.w x) :
    0 < P.push f (f x) :=
  hp.trans_le (single_le_sum (f := P.w) (fun i _ => P.nonneg i) (mem_filter.mpr ⟨hx, rfl⟩))

open scoped Classical in
lemma FinProb.image_nonempty (f : Ω → α) : (P.supp.image f).Nonempty := by
  by_contra! h
  have := P.push_total f
  simp [h] at this

lemma ent_avg (f : Ω → α) : ent P f = P.avg (fun x => -log (P.push f (f x))) := by
  rw [ent, P.group f (fun a => log (P.push f a))]
  simp [FinProb.avg]

lemma ent_nonneg (f : Ω → α) : 0 ≤ ent P f := by
  rw [ent_avg, ← P.avg_const 0]
  exact P.avg_mono fun x _ _ => neg_nonneg.mpr (log_nonpos (P.push_nonneg _ _) (P.push_le _ _))

open scoped Classical in
/-- Gibbs bound against a possibly unnormalised comparison mass. -/
lemma gibbs (f : Ω → α) (q : α → ℝ) (hn : ∀ a, 0 ≤ q a)
    (hp : ∀ x ∈ P.supp, 0 < P.w x → 0 < q (f x))
    (ht : ∑ a ∈ P.supp.image f, q a ≤ 1) :
    ent P f ≤ P.avg (fun x => -log (q (f x))) := by
  rw [ent, ← P.group f (fun a => -log (q a))]
  have h : ∑ a ∈ P.supp.image f, P.push f a * log (q a) -
      ∑ a ∈ P.supp.image f, P.push f a * log (P.push f a) ≤
      ∑ a ∈ P.supp.image f, q a - ∑ a ∈ P.supp.image f, P.push f a := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro a _
    rcases (P.push_nonneg f a).eq_or_lt with e | e
    · simpa [← e] using hn a
    have hq : 0 < q a := by
      by_contra! hle
      apply e.ne'
      apply sum_eq_zero
      intro x hx
      obtain ⟨hx1, rfl⟩ := mem_filter.mp hx
      exact le_antisymm (le_of_not_gt fun h => (hp x hx1 h).not_ge hle) (P.nonneg x)
    have l := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq e)) e.le
    rwa [log_div hq.ne' e.ne', mul_sub, mul_sub, mul_div_cancel₀ _ e.ne', mul_one] at l
  simp only [mul_neg, sum_neg_distrib]
  rw [P.push_total] at h
  linarith

open scoped Classical in
lemma ent_le_log_card (f : Ω → α) : ent P f ≤ log (P.supp.image f).card := by
  have h : 0 < ((P.supp.image f).card : ℝ) := by exact_mod_cast card_pos.mpr (P.image_nonempty f)
  simpa [log_inv, P.avg_const] using gibbs P f (fun _ => ((P.supp.image f).card : ℝ)⁻¹)
    (fun _ => (inv_pos.mpr h).le) (fun _ _ _ => inv_pos.mpr h)
    (by simp [h.ne'])

open scoped Classical in
lemma ent_eq_log_card_uniform (f : Ω → α) (h : ∀ x ∈ P.supp,
    P.push f (f x) = ((P.supp.image f).card : ℝ)⁻¹) : ent P f = log (P.supp.image f).card := by
  rw [ent_avg, ← P.avg_const (log _)]
  exact P.avg_congr fun x hx => by rw [h x hx, log_inv, neg_neg]

variable {P} {Q : FinProb Λ} {f : Ω → α} {g : Ω → β}
lemma SameLaw.map {l : Λ → α} (h : SameLaw P f Q l) (k : α → β) :
    SameLaw P (fun x => k (f x)) Q (fun y => k (l y)) := fun t => h (fun a => t (k a))

open scoped Classical in
lemma ent_eq_of_same_law {l : Λ → α} (h : SameLaw P f Q l) : ent P f = ent Q l := by
  have e : P.push f = Q.push l := by
    ext a
    rw [P.push_indicator, Q.push_indicator]
    exact h (fun b => if b = a then 1 else 0)
  rw [ent_avg, ent_avg, e]
  exact h (fun a => -log (Q.push l a))

open scoped Classical in
lemma ent_le_of_factor (h : Factors P f g) : ent P f ≤ ent P g := by
  rw [ent_avg, ent_avg]
  apply P.avg_mono
  intro x hx hp
  apply neg_le_neg
  apply log_le_log (P.push_pos g x hx hp)
  apply sum_le_sum_of_subset_of_nonneg _ (fun y _ _ => P.nonneg y)
  intro y hy
  obtain ⟨hy, eq⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy, h y hy x hx eq⟩

lemma ent_eq_of_equiv (h : ∀ x ∈ P.supp, ∀ y ∈ P.supp, f x = f y ↔ g x = g y) :
    ent P f = ent P g :=
  le_antisymm (ent_le_of_factor fun x hx y hy => (h x hx y hy).mpr)
    (ent_le_of_factor fun x hx y hy => (h x hx y hy).mp)

open scoped Classical in
lemma ent_const (a : α) : ent P (fun _ => a) = 0 := by
  simp [ent_avg, FinProb.push, P.total, P.avg_const]

variable (P) (z : Ω → γ)

open scoped Classical in
private def mass (p : Ω × Ω) :=
  if z p.2 = z p.1 then P.w p.1 * P.w p.2 / P.push z (z p.1) else 0

open scoped Classical in
private lemma mass_sum (x : Ω) (hx : x ∈ P.supp) : ∑ y ∈ P.supp, mass P z (x, y) = P.w x := by
  simp only [mass, ← sum_filter, div_eq_mul_inv, ← sum_mul, ← mul_sum]
  rw [← div_eq_mul_inv]
  change P.w x * P.push z (z x) / _ = _
  rcases (P.nonneg x).eq_or_lt with e | e
  · rw [← e, zero_mul, zero_div]
  exact mul_div_cancel_right₀ _ (P.push_pos z x hx e).ne'

open scoped Classical in
private lemma mass_swap (x y : Ω) : mass P z (x, y) = mass P z (y, x) := by
  by_cases h : z x = z y
  · simp [mass, h, mul_comm]
  simp [mass, h, Ne.symm h]

open scoped Classical in
private def cp : FinProb (Ω × Ω) where
  supp := (P.supp ×ˢ P.supp).filter fun p => z p.2 = z p.1
  w := mass P z
  nonneg := by
    intro p
    unfold mass
    split
    · exact div_nonneg (mul_nonneg (P.nonneg _) (P.nonneg _)) (P.push_nonneg _ _)
    exact le_rfl
  total := by
    rw [sum_filter]
    have hh (p : Ω × Ω) : (if z p.2 = z p.1 then mass P z p else 0) = mass P z p := by
      unfold mass; split <;> rfl
    simp only [hh]
    change ∑ p ∈ P.supp ×ˢ P.supp, mass P z p = _
    rw [sum_product, ← P.total]
    exact sum_congr rfl (mass_sum P z)
  outside := by
    intro p hp
    unfold mass
    split
    next h =>
      by_cases a : p.1 ∈ P.supp
      · have b : p.2 ∉ P.supp := fun b => hp (mem_filter.mpr ⟨mem_product.mpr ⟨a, b⟩, h⟩)
        simp [P.outside _ b]
      simp [P.outside _ a]
    rfl

open scoped Classical in
private lemma cp_avg (t : Ω × Ω → ℝ) : (cp P z).avg t =
    ∑ x ∈ P.supp, ∑ y ∈ P.supp, mass P z (x, y) * t (x, y) := by
  simp only [cp, FinProb.avg, sum_filter, sum_product]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  unfold mass; split <;> simp

open scoped Classical in
private lemma cp_iter (t : Ω × Ω → ℝ) : (cp P z).avg t =
    P.avg (fun x => P.avg (fun y => if z y = z x then t (x, y) / P.push z (z x) else 0)) := by
  rw [cp_avg, FinProb.avg]
  apply sum_congr rfl
  intro x _
  rw [FinProb.avg, mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [mass]
  split <;> ring

/-- Exact marginal, swap symmetry, and the conditional product formula. -/
structure Copy (Q : FinProb (Ω × Ω)) : Prop where
  mem : ∀ p ∈ Q.supp, p.1 ∈ P.supp ∧ p.2 ∈ P.supp ∧ z p.2 = z p.1
  left : SameLaw Q Prod.fst P id
  swap : SameLaw Q Prod.swap Q id
  diag : ∀ (s : Ω → Ω), SameLaw P s P id → (∀ x y, z (s x) = z (s y) ↔ z x = z y) →
    SameLaw Q (fun p => (s p.1, s p.2)) Q id
  joint : ∀ {α β : Type u} (f : Ω → α) (g : Ω → β), Factors P z f → Factors P z g →
    ∀ x ∈ P.supp, ∀ y ∈ P.supp, z y = z x →
    Q.push (fun p => (f p.1, g p.2)) (f x, g y) =
      P.push f (f x) * P.push g (g y) / P.push z (z x)

open scoped Classical in
private lemma cp_spec : Copy P z (cp P z) where
  mem := by simp [cp, and_assoc]
  left := by
    intro t
    rw [cp_avg]
    apply sum_congr rfl
    intro x hx
    simp only [← sum_mul, mass_sum P z x hx, id_eq]
  swap := by
    intro t
    rw [cp_avg, cp_avg, sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro x _
    rw [mass_swap]
    rfl
  diag := by
    intro s hs he t
    rw [cp_iter, cp_iter]
    have hm (x : Ω) : P.push z (z (s x)) = P.push z (z x) := by
      rw [P.push_indicator, P.push_indicator]
      exact (hs (fun a => if z a = z (s x) then 1 else 0)).symm.trans
        (P.avg_congr fun y _ => by simp only [he])
    refine Eq.trans ?_ (hs (fun x => P.avg (fun y =>
      if z y = z x then t (x, y) / P.push z (z x) else 0)))
    apply P.avg_congr
    intro x _
    refine Eq.trans ?_ (hs (fun y => if z y = z (s x) then t (s x, y) / P.push z (z (s x)) else 0))
    apply P.avg_congr
    intro y _
    simp only [hm, he]
  joint := by
    intro α β f g hf hg x hx y hy hz
    rw [FinProb.push_indicator, cp_avg]
    rw [FinProb.push, FinProb.push, sum_filter, sum_filter, sum_mul]
    simp only [mul_sum, div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    by_cases a : f i = f x
    · by_cases b : g j = g y
      · simp [mass, a, b, hf i hi x hx a, hg j hj y hy b, hz, div_eq_mul_inv]
      simp [b]
    simp [a]

variable {P z} {R : FinProb (Ω × Ω)}
lemma Copy.right (h : Copy P z R) : SameLaw R Prod.snd P id := by
  intro t
  exact (h.swap (fun p => t p.1)).trans (h.left t)

lemma Copy.entL (h : Copy P z R) (f : Ω → α) : ent R (fun p => f p.1) = ent P f :=
  ent_eq_of_same_law (h.left.map f)

lemma Copy.entR (h : Copy P z R) (f : Ω → α) : ent R (fun p => f p.2) = ent P f :=
  ent_eq_of_same_law (h.right.map f)

lemma Copy.ci (h : Copy P z R) (hf : Factors P z f) (hg : Factors P z g) :
    ent P f + ent P g - ent P z - ent R (fun p => (f p.1, g p.2)) = 0 := by
  rw [ent_avg, ent_avg, ent_avg, ent_avg]
  have hl (t : Ω → ℝ) : P.avg t = R.avg (fun p => t p.1) := (h.left t).symm
  have hr (t : Ω → ℝ) : P.avg t = R.avg (fun p => t p.2) := (h.right t).symm
  rw [hl (fun x => -log (P.push f (f x))), hr (fun x => -log (P.push g (g x))),
    hl (fun x => -log (P.push z (z x))), ← R.avg_add, ← R.avg_sub, sub_eq_zero]
  apply le_antisymm <;> apply R.avg_mono <;> intro p hp hq
  all_goals
    obtain ⟨a, b, c⟩ := h.mem p hp
    have he := h.joint f g hf hg _ a _ b c
    have ht := R.push_pos (fun p => (f p.1, g p.2)) p hp hq
    rw [he] at ht
    have ha : P.push f (f p.1) ≠ 0 := by intro e; simp [e] at ht
    have hb : P.push g (g p.2) ≠ 0 := by intro e; simp [e] at ht
    have hc : P.push z (z p.1) ≠ 0 := by intro e; simp [e] at ht
    simp only [he, log_div (mul_ne_zero ha hb) hc, log_mul ha hb]
    linarith

theorem exists_cond_copy (P : FinProb Ω) (z : Ω → γ) : ∃ R, Copy P z R := ⟨_, cp_spec P z⟩

open scoped Classical in
theorem ent_submod (hf : Factors P z f) (hg : Factors P z g) :
    0 ≤ ent P f + ent P g - ent P z - ent P (fun x => (f x, g x)) := by
  let R := cp P z
  have h := cp_spec P z
  let pair := fun p : Ω × Ω => (f p.1, g p.2)
  have eq (x : Ω) (hx : x ∈ P.supp) := h.joint f g hf hg x hx x hx rfl
  have a := gibbs P (fun x => (f x, g x)) (R.push pair) (R.push_nonneg _)
    (by
      intro x hx hw
      rw [show R.push pair (f x, g x) = _ from eq x hx]
      exact div_pos (mul_pos (P.push_pos _ _ hx hw) (P.push_pos _ _ hx hw))
        (P.push_pos _ _ hx hw))
    (by
      rw [← R.push_total pair]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => R.push_nonneg _ _)
      intro i hi
      obtain ⟨x, hx, rfl⟩ := (show ∃ x ∈ P.supp, (f x, g x) = i from by simpa only [mem_image] using
          hi)
      simp only [mem_image]
      exact ⟨(x, x), by simp [R, cp, hx], rfl⟩)
  rw [sub_nonneg, ent_avg P f, ent_avg P g, ent_avg P z, ← P.avg_add, ← P.avg_sub]
  apply a.trans
  apply P.avg_mono
  intro x hx hw
  have ha := (P.push_pos f x hx hw).ne'
  have hb := (P.push_pos g x hx hw).ne'
  have hc := (P.push_pos z x hx hw).ne'
  dsimp [pair]
  rw [eq x hx, log_div (mul_ne_zero ha hb) hc, log_mul ha hb]
  linarith

end C3b
