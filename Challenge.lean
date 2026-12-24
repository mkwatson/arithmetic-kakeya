/-
Progression definitions adapted from Formal Conjectures.
Copyright 2025-2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See KatzTao/LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card

@[expose] public section
noncomputable section

/-- The set consists of exactly the prescribed number of terms starting at `a` with step `d`. -/
def Set.IsAPOfLengthWith {α : Type*} [AddCommMonoid α] (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/-- The set contains a progression of length `k` and difference `d`. -/
def Set.ContainsAP {α : Type*} [AddCommMonoid α] (A : Set α) (k : ℕ) (d : α) : Prop :=
  ∃ a, ∃ s, s ⊆ A ∧ s.IsAPOfLengthWith (k : ℕ∞) a d

namespace Green37

/-- Every difference from one to `N` occurs in a progression of length `k` in the set. -/
def IsAPCover (A : Set ℕ) (N k : ℕ) : Prop :=
  ∀ d, 1 ≤ d ∧ d ≤ N → Set.ContainsAP A k d

/-- Least cardinality of an arithmetic progression cover. -/
def m (N k : ℕ) : ℕ :=
  sInf {n | ∃ A : Finset ℕ, A.card = n ∧ IsAPCover (A : Set ℕ) N k}

end Green37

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

/-- A common labelling of the graph extending both corners and satisfying every edge constraint.
-/
def joins {I : Type} (G : Finset Point) (edges : Set (I × I × Point))
    (l r : Fin 3 → I) (a b : Fin 3 → Point) : Prop :=
  ∃ f : I → Point, (∀ i, f i ∈ G) ∧
    (∀ e ∈ edges, project e.2.2 (f e.1) = project e.2.2 (f e.2.1)) ∧
    (∀ j, f (l j) = a j) ∧ (∀ j, f (r j) = b j)

end KatzTao.Epoch

open Filter Green37 KatzTao.Epoch
open scoped Asymptotics
namespace Kakeya

theorem arithmetic :
    ∃ X : Finset (ℤ × ℤ), (0, 0) ∈ X ∧ (∀ v ∈ X, v ≠ (0, 0) → v.1 + v.2 ≠ 0) ∧
      ∀ (E : Finset (ℤ × ℤ)) (M : ℕ),
        (∀ v ∈ X, (E.image (fun p => v.1 * p.1 + v.2 * p.2)).card ≤ M) →
        (E.image (fun p => p.1 - p.2)).card ^ 2849 ≤ M ^ 4772 := by
  sorry

theorem newton_bound :
    ∃ r : ℕ, 0 < r ∧ ∀ k ≥ r, ∀ N : ℕ, 0 < N →
      (2 * (N : ℝ) + 1) ^ ((2849 : ℝ) / 4772) + ((k - r : ℕ) : ℝ) ≤ (m N k : ℝ) := by
  sorry

theorem newton_asymptotic :
    ∃ r : ℕ, ∀ k ≥ r, (fun N : ℕ => (N : ℝ) ^ ((2849 : ℝ) / 4772)) =O[atTop] fun N => (m N k : ℝ) :=
        by
  sorry

theorem no_edge_gadget (h s v u c : ℤ) (hh : h ≠ 0) (su : s ≠ u) (hc : c ≠ 0)
    (X : Finset Point) (ok : ∀ x ∈ X, x ≠ (0, 0) → x.1 + x.2 ≠ 0) :
    ∃ G : Finset Point, G.card = 3 ∧ Set.InjOn delta (G : Set Point) ∧
      ∀ (I : Type) (edges : Set (I × I × Point)) (l r : Fin 3 → I),
        (∀ e ∈ edges, e.2.2 ∈ X) →
        ¬ ∀ a b, cornerAt h s v G a → cornerAt h s v G b →
          (key h u c a = key h u c b ↔ joins G edges l r a b) := by
  sorry

theorem no_direct_links (h s v u c : ℤ) (hh : h ≠ 0) (su : s ≠ u) (hc : c ≠ 0) :
    ∃ G : Finset Point, G.card = 12 ∧ Set.InjOn delta (G : Set Point) ∧
      ∀ links : Set Link, (∀ e ∈ links, e.2.2.1 + e.2.2.2 ≠ 0) →
        ¬ ∀ a b, cornerAt h s v G a → cornerAt h s v G b →
          (key h u c a = key h u c b ↔ linked links a b) := by
  sorry

end Kakeya
