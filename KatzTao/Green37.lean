/-
The progression predicates, IsAPCover, m and the interval construction
are adapted from Formal Conjectures, Combinatorics/AP/Basic.lean and
GreensOpenProblems/37.lean.
Copyright 2025-2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See LICENSE in this directory.
This version omits the fixed-length applications.
-/
module

public import KatzTao.FiniteAP
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card

@[expose] public section
/-! The minimum in Green's Problem 37. -/
open Finset Filter Real
open scoped Asymptotics
noncomputable section

/-- The set consists of exactly the prescribed number of terms starting at `a` with step `d`. -/
def Set.IsAPOfLengthWith {α : Type*} [AddCommMonoid α] (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/-- The set contains a progression of length `k` and difference `d`. -/
def Set.ContainsAP {α : Type*} [AddCommMonoid α] (A : Set α) (k : ℕ) (d : α) : Prop :=
  ∃ a, ∃ s, s ⊆ A ∧ s.IsAPOfLengthWith (k : ℕ∞) a d

namespace Green37
open KatzTao.AP

/-- Every difference from one to `N` occurs in a progression of length `k` in the set. -/
def IsAPCover (A : Set ℕ) (N k : ℕ) : Prop :=
  ∀ d, 1 ≤ d ∧ d ≤ N → Set.ContainsAP A k d

/-- Least cardinality of an arithmetic progression cover. -/
def m (N k : ℕ) : ℕ :=
  sInf {n | ∃ A : Finset ℕ, A.card = n ∧ IsAPCover (A : Set ℕ) N k}

variable {N k r a b : ℕ}

/-- Consecutive indexed witnesses. -/
lemma witnesses {C : Finset ℕ} (cover : IsAPCover (C : Set ℕ) N k) :
    ∃ x : ℕ → ℕ, ∀ d, 1 ≤ d ∧ d ≤ N → ∀ j : ℕ, j < k → x d + j * d ∈ C := by
  have h (d : ℕ) : ∃ z : ℕ, 1 ≤ d ∧ d ≤ N → ∀ j : ℕ, j < k → z + j * d ∈ C := by
    by_cases w : 1 ≤ d ∧ d ≤ N
    · obtain ⟨z, S, sub, _, eq⟩ := cover d w
      refine ⟨z, fun _ j hj => sub ?_⟩
      rw [eq]
      exact ⟨j, by exact_mod_cast hj, by simp⟩
    exact ⟨0, fun t => (w t).elim⟩
  exact Classical.skolem.mp h

lemma attained (N k : ℕ) : ∃ A : Finset ℕ, A.card = m N k ∧ IsAPCover (A : Set ℕ) N k := by
  have ex : {n | ∃ A : Finset ℕ, A.card = n ∧ IsAPCover (A : Set ℕ) N k}.Nonempty := by
    refine ⟨_, range (k * N + 1), rfl, ?_⟩
    intro d hd
    refine ⟨0, ((range k).image (fun i => i * d) : Set ℕ), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul (mem_range.mp hi).le hd.2))
    · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard,
        card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hd.1 h), card_range]
    · ext x
      simp
  exact Nat.sInf_mem ex

/-- Removing the largest letter deletes at most the last letter of any
one of the original progressions. Iterate exactly k-r times. -/
theorem trim (hn : 0 < N) (hr : 0 < r) (hk : r ≤ k) :
    ∃ C : Finset ℕ, C.Nonempty ∧ C.card + (k - r) = m N k ∧ Nonempty (Table N r C) := by
  obtain ⟨B, hB, h⟩ := attained N k
  obtain ⟨x, hx⟩ := witnesses h
  suffices ∀ j, r ≤ j → ∀ A : Finset ℕ,
      (∀ d, 1 ≤ d ∧ d ≤ N → ∀ t : ℕ, t < j → x d + t * d ∈ A) →
      ∃ C : Finset ℕ, C.Nonempty ∧ C.card + (j - r) = A.card ∧ Nonempty (Table N r C) by
    rw [← hB]
    exact this k hk B hx
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro A ha
    have ne : A.Nonempty := ⟨_, ha 1 ⟨le_rfl, hn⟩ 0 hr⟩
    exact ⟨A, ne, by simp, table ne x ha⟩
  | succ j hj ih =>
    intro A ha
    have ne : A.Nonempty := ⟨_, ha 1 ⟨le_rfl, hn⟩ 0 (by omega)⟩
    have mem (d : ℕ) (hd : 1 ≤ d ∧ d ≤ N) (t : ℕ) (ht : t < j) :
        x d + t * d ∈ A.erase (A.max' ne) := by
      have upper : x d + (t + 1) * d ≤ A.max' ne := le_max' A _ (ha d hd (t + 1) (by omega))
      rw [Nat.add_mul, one_mul] at upper
      exact mem_erase.mpr ⟨by omega, ha d hd t (by omega)⟩
    obtain ⟨C, hC, e, U⟩ := ih _ mem
    rw [card_erase_of_mem (max'_mem _ _)] at e
    have hnA := card_pos.mpr ne
    exact ⟨C, hC, by omega, U⟩

theorem lower (rule : Rule r a b) (hn : 0 < N) (hr : 0 < r) (hk : r ≤ k) :
    (2 * N + 1) ^ a ≤ (m N k - (k - r)) ^ b := by
  obtain ⟨C, ne, h, ⟨T⟩⟩ := trim hn hr hk
  rw [← h, Nat.add_sub_cancel]
  exact T.power rule ne

theorem lower_real (rule : Rule r a b) (hb : 0 < b) (hn : 0 < N) (hr : 0 < r) (hk : r ≤ k) :
    (2 * (N : ℝ) + 1) ^ ((a : ℝ) / b) + ((k - r : ℕ) : ℝ) ≤ (m N k : ℝ) := by
  obtain ⟨C, ne, h, ⟨T⟩⟩ := trim hn hr hk
  rw [← h, Nat.cast_add]
  refine add_le_add ?_ le_rfl
  have hh := rule T.inj T.cap
  rw [T.size] at hh
  have hp : 0 < (b : ℝ) := by exact_mod_cast hb
  have np : 0 < 2 * (N : ℝ) + 1 := by positivity
  apply (log_le_log_iff (rpow_pos_of_pos np _) (by exact_mod_cast card_pos.mpr ne)).mp
  rw [log_rpow np, div_mul_eq_mul_div]
  exact (div_le_iff₀ hp).mpr (by linarith only [hh])

theorem lower_bigO (rule : Rule r a b) (hb : 0 < b) (hr : 0 < r) (hk : r ≤ k) :
    (fun N : ℕ => (N : ℝ) ^ ((a : ℝ) / b)) =O[atTop] fun N => (m N k : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (N : ℝ) ^ ((a : ℝ) / b)),
    Real.norm_of_nonneg (by positivity : 0 ≤ (m N k : ℝ)), one_mul]
  have le := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ N)
    (show (N : ℝ) ≤ 2 * N + 1 by linarith [Nat.cast_nonneg (α := ℝ) N])
    (by positivity : (0 : ℝ) ≤ (a : ℝ) / b)
  exact le.trans ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (lower_real rule hb hN hr hk))

end Green37
