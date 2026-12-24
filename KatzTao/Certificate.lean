module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Two obstructions to encoding the conditioning key by edge equalities. -/
open Finset

namespace KatzTao.Epoch

/- For a common denominator h the observation at time t/h, scaled by h,
is h*y + t*(x-y). Use the original integer coordinates throughout. -/

/-- An integer point in the projection problem. -/
abbrev Point := ℤ × ℤ

/-- Difference of the two coordinates. -/
def delta (x : Point) := x.1 - x.2

/-- Integer reading at parameter `t` with common denominator `h`. -/
def obs (h t : ℤ) (x : Point) := h * x.2 + t * delta x

/-- Evaluate the linear form with coefficient vector `v`. -/
def project (v x : Point) := v.1 * x.1 + v.2 * x.2

/-- Three points of the graph satisfying the two corner equalities. -/
def cornerAt (h s v : ℤ) (G : Finset Point) (a : Fin 3 → Point) :=
  (∀ j, a j ∈ G) ∧ obs h s (a 0) = obs h s (a 1) ∧ obs h v (a 1) = obs h v (a 2)

/-- The reading of the first point shifted by a multiple of the third difference. -/
def key (h u c : ℤ) (a : Fin 3 → Point) := obs h u (a 0) + c * delta (a 2)

/-- A pair of indices and the coefficients of the projection on which they agree. -/
abbrev Link := Fin 3 × Fin 3 × Point

/-- All specified pairs agree under their assigned projections. -/
def linked (links : Set Link) (a b : Fin 3 → Point) : Prop :=
  ∀ e ∈ links, project e.2.2 (a e.1) = project e.2.2 (b e.2.1)

private def dir (j : Fin 3) (k : Fin 4) : ℤ :=
  if j = 0 then k.val else (k.val : ℤ) ^ 2 + 10 * j.val

private def intercept (s v u c : ℤ) (k : Fin 4) (j : Fin 3) : ℤ :=
  (if k = 3 then 1 else 0) - u * dir 0 k - c * dir 2 k +
    (if j = 0 then 0 else s * (dir 0 k - dir 1 k)) +
    (if j = 2 then v * (dir 1 k - dir 2 k) else 0)

private def chain (h s v u c : ℤ) (k : Fin 4) (j : Fin 3) : Point :=
  let a := intercept s v u c k j
  (a + h * dir j k, a)

variable (h s v u c : ℤ)

private lemma diff (k : Fin 4) (j : Fin 3) :
    delta (chain h s v u c k j) = h * dir j k := by
  simp [delta, chain]

private lemma meetings (k : Fin 4) :
    obs h s (chain h s v u c k 0) = obs h s (chain h s v u c k 1) ∧
    obs h v (chain h s v u c k 1) = obs h v (chain h s v u c k 2) ∧
    key h u c (chain h s v u c k) = h * (if k = 3 then 1 else 0) := by
  simp only [key, obs, diff]
  by_cases hk : k = 3 <;> norm_num [chain, intercept, hk] <;> constructor <;> try constructor
  all_goals ring

private lemma unique : ∀ (j l : Fin 3) (k m : Fin 4), dir j k = dir l m → j = l ∧ k = m := by
  decide

set_option maxHeartbeats 700000

private lemma varies (su : s ≠ u) (hc : c ≠ 0) (j : Fin 3) (x : Point)
    (p : x.1 + x.2 ≠ 0)
    (e₁ : project x (chain h s v u c 1 j) = project x (chain h s v u c 0 j))
    (e₂ : project x (chain h s v u c 2 j) = project x (chain h s v u c 0 j)) : False := by
  have a := mul_ne_zero p hc
  have b := mul_ne_zero p (sub_ne_zero.mpr su)
  fin_cases j <;> norm_num [chain, project, intercept, dir] at e₁ e₂
  · apply mul_ne_zero (show (2 : ℤ) ≠ 0 by decide) a
    linear_combination 2 * e₁ - e₂
  · apply mul_ne_zero (show (2 : ℤ) ≠ 0 by decide) b
    linear_combination 4 * e₁ - e₂
  · apply mul_ne_zero (show (2 : ℤ) ≠ 0 by decide) b
    linear_combination 4 * e₁ - e₂

/-- Even allowing links between different positions, no conjunction
of proper projection equalities between two copies realizes equality
of the outer conditioning variable on all valid pairs of corners. -/
theorem no_direct_links (hh : h ≠ 0) (su : s ≠ u) (hc : c ≠ 0) :
    ∃ G : Finset Point, G.card = 12 ∧ Set.InjOn delta (G : Set Point) ∧
      ∀ links : Set Link, (∀ e ∈ links, e.2.2.1 + e.2.2.2 ≠ 0) →
        ¬ ∀ a b, cornerAt h s v G a → cornerAt h s v G b →
          (key h u c a = key h u c b ↔ linked links a b) := by
  let A := chain h s v u c
  let f (x : Fin 3 × Fin 4) := A x.2 x.1
  let G := univ.image f
  have inj : Function.Injective (delta ∘ f) := by
    intro x y eq
    change delta (chain h s v u c x.2 x.1) = delta (chain h s v u c y.2 y.1) at eq
    rw [diff, diff] at eq
    have g := unique _ _ _ _ (mul_left_cancel₀ hh eq)
    exact Prod.ext g.1 g.2
  have valid (k : Fin 4) : cornerAt h s v G (A k) :=
    ⟨fun j => mem_image.mpr ⟨(j, k), mem_univ _, rfl⟩, (meetings h s v u c k).1,
      (meetings h s v u c k).2.1⟩
  have label (k : Fin 4) : key h u c (A k) = h * (if k = 3 then 1 else 0) :=
    (meetings h s v u c k).2.2
  refine ⟨G, ?_, ?_, ?_⟩
  · unfold G
    rw [card_image_of_injective _ (Function.Injective.of_comp inj)]
    simp
  · intro x hx y hy eq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact congrArg f (inj eq)
  intro links proper represent
  have ok (k : Fin 4) (hk : k ≠ 3) : linked links (A k) (A 0) :=
    (represent _ _ (valid k) (valid 0)).mp (by rw [label, label]; norm_num [hk])
  have disagree : key h u c (A 3) ≠ key h u c (A 0) := by
    rw [label, label]
    norm_num [hh]
  apply disagree
  apply (represent _ _ (valid 3) (valid 0)).mpr
  intro e he
  exfalso
  have eq (k : Fin 4) (hk : k ≠ 3) :
      project e.2.2 (A k e.1) = project e.2.2 (A 0 e.1) :=
    (ok k hk e he).trans (ok 0 (by decide) e he).symm
  exact varies h s v u c su hc _ _ (proper e he) (eq 1 (by decide)) (eq 2 (by decide))

/-- Arbitrary auxiliary vertices taking values in G. The terminal maps
need not be injective and there are no restrictions on the edge graph. -/
def joins {I : Type} (G : Finset Point) (edges : Set (I × I × Point))
    (l r : Fin 3 → I) (a b : Fin 3 → Point) : Prop :=
  ∃ f : I → Point, (∀ i, f i ∈ G) ∧
    (∀ e ∈ edges, project e.2.2 (f e.1) = project e.2.2 (f e.2.1)) ∧
    (∀ j, f (l j) = a j) ∧ (∀ j, f (r j) = b j)

private lemma rootBound (f : ℤ → ℤ)
    (uniq : ∀ j k, f j = 0 → f k = 0 → j = k) :
    ∃ exceptional : ℤ, ∀ j, f j = 0 → j = exceptional := by
  by_cases e : ∃ j, f j = 0
  · obtain ⟨k, hk⟩ := e
    exact ⟨k, fun j hj => uniq j k hj hk⟩
  exact ⟨0, fun j hj => (e ⟨j, hj⟩).elim⟩

private def firstPt (j : ℤ) : Point := (-u - c * j + h, -u - c * j)
private def lastPt (j : ℤ) : Point := (s - u - (s + c) * j + h * j, s - u - (s + c) * j)

private lemma separated (su : s ≠ u) (hc : c ≠ 0) (X : Finset Point)
    (ok : ∀ x ∈ X, x ≠ (0, 0) → x.1 + x.2 ≠ 0) :
    ∃ j : ℤ, j ≠ 0 ∧ j ≠ 1 ∧ ∀ x ∈ X, x ≠ (0, 0) →
      project x (firstPt h u c j) ≠ 0 ∧ project x (lastPt h s u c j) ≠ 0 := by
  let Y := X.erase (0, 0)
  have proper (x : Y) := ok x (mem_erase.mp x.2).2 (mem_erase.mp x.2).1
  have a (x : Y) : ∃ e : ℤ, ∀ j, project x (firstPt h u c j) = 0 → j = e := by
    apply rootBound (fun j => project x (firstPt h u c j))
    intro j k l r
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (mul_ne_zero (proper x) hc)
    simp only [mul_zero, project, firstPt] at *
    linear_combination r - l
  have b (x : Y) : ∃ e : ℤ, ∀ j, project x (lastPt h s u c j) = 0 → j = e := by
    apply rootBound (fun j => project x (lastPt h s u c j))
    intro j k l r
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (mul_ne_zero (proper x) (sub_ne_zero.mpr su))
    simp only [mul_zero, project, lastPt] at *
    linear_combination j * r - k * l
  choose p hp using a
  choose q hq using b
  obtain ⟨j, avoid⟩ := Infinite.exists_notMem_finset
    (insert 0 (insert 1 (Y.attach.image p ∪ Y.attach.image q)))
  simp only [mem_insert, mem_union, not_or] at avoid
  refine ⟨j, avoid.1, avoid.2.1, fun x hx hn => ?_⟩
  let t : Y := ⟨x, mem_erase.mpr ⟨hn, hx⟩⟩
  exact ⟨fun e => avoid.2.2.1 (mem_image.mpr ⟨t, mem_attach .., (hp t j e).symm⟩),
    fun e => avoid.2.2.2 (mem_image.mpr ⟨t, mem_attach .., (hq t j e).symm⟩)⟩

set_option maxHeartbeats 900000

/-- For any fixed finite label alphabet, even existentially quantified
auxiliary points and arbitrary identifications cannot implement the key
relation using projection equalities alone. The input has three points. -/
theorem no_edge_gadget (hh : h ≠ 0) (su : s ≠ u) (hc : c ≠ 0)
    (X : Finset Point) (ok : ∀ x ∈ X, x ≠ (0, 0) → x.1 + x.2 ≠ 0) :
    ∃ G : Finset Point, G.card = 3 ∧ Set.InjOn delta (G : Set Point) ∧
      ∀ (I : Type) (edges : Set (I × I × Point)) (l r : Fin 3 → I),
        (∀ e ∈ edges, e.2.2 ∈ X) →
        ¬ ∀ a b, cornerAt h s v G a → cornerAt h s v G b →
          (key h u c a = key h u c b ↔ joins G edges l r a b) := by
  obtain ⟨j, h0, h1, sep⟩ := separated h s u c su hc X ok
  let O : Point := (0, 0)
  let P := firstPt h u c j
  let Q := lastPt h s u c j
  let G : Finset Point := {O, P, Q}
  have do' : delta O = 0 := by simp [O, delta]
  have dp : delta P = h := by unfold P firstPt delta; dsimp; ring
  have dq : delta Q = h * j := by unfold Q lastPt delta; dsimp; ring
  have np : delta P ≠ delta O := by rwa [dp, do']
  have nq : delta Q ≠ delta O := by rw [dq, do']; exact mul_ne_zero hh h0
  have ne : delta Q ≠ delta P := by
    rw [dq, dp]
    exact fun e => h1 (mul_left_cancel₀ hh (e.trans (mul_one h).symm))
  have po : P ≠ O := fun e => np (congrArg delta e)
  have qo : Q ≠ O := fun e => nq (congrArg delta e)
  have qp : Q ≠ P := fun e => ne (congrArg delta e)
  refine ⟨G, ?_, ?_, ?_⟩
  · simp [G, po.symm, qo.symm, qp.symm]
  · intro x hx y hy e
    simp only [G, mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first
      | rfl
      | exact (np e).elim
      | exact (nq e).elim
      | exact (ne e).elim
      | exact (np e.symm).elim
      | exact (nq e.symm).elim
      | exact (ne e.symm).elim
  intro I edges l r labels represent
  let a : Fin 3 → Point := fun _ => O
  let b : Fin 3 → Point := fun i => if i = 0 then P else Q
  let d : Fin 3 → Point := fun _ => P
  have ca : cornerAt h s v G a := ⟨fun _ => by simp [G, a], rfl, rfl⟩
  have cb : cornerAt h s v G b := by
    refine ⟨fun i => by unfold b; split <;> simp [G], ?_, rfl⟩
    change obs h s P = obs h s Q
    rw [obs, obs, dp, dq]
    simp only [P, Q, firstPt, lastPt]
    ring
  have cd : cornerAt h s v G d := ⟨fun _ => by simp [G, d], rfl, rfl⟩
  have eq : key h u c a = key h u c b := by
    change obs h u O + c * delta O = obs h u P + c * delta Q
    rw [obs, obs, do', dp, dq]
    simp only [O, P, firstPt]
    ring
  have neq : key h u c a ≠ key h u c d := by
    rw [eq]
    change obs h u P + c * delta Q ≠ obs h u P + c * delta P
    exact fun e => ne (mul_left_cancel₀ hc (add_left_cancel e))
  obtain ⟨f, mem, agree, left, right⟩ := (represent a b ca cb).mp eq
  let g (i : I) := if f i = O then O else P
  apply neq
  apply (represent a d ca cd).mpr
  refine ⟨g, fun i => by unfold g; split <;> simp [G], ?_, ?_, ?_⟩
  · intro e he
    by_cases zero : e.2.2 = (0, 0)
    · simp [zero, project]
    have z (i : I) : project e.2.2 (f i) = 0 ↔ f i = O := by
      obtain ⟨p, q⟩ := sep _ (labels e he) zero
      have m := mem i
      simp only [G, mem_insert, mem_singleton] at m
      rcases m with t | t | t
      · simp [t, O, project]
      · rw [t]; exact iff_of_false p po
      · rw [t]; exact iff_of_false q qo
    have same : f e.1 = O ↔ f e.2.1 = O := by rw [← z, ← z, agree e he]
    simp only [g, same]
  · intro i
    simp [g, left, a]
  · intro i
    simp only [g, right, b, d]
    by_cases hi : i = 0
    · rw [ite_eq_left hi, ite_eq_right po]
    · rw [ite_eq_right hi, ite_eq_right qo]

end KatzTao.Epoch
