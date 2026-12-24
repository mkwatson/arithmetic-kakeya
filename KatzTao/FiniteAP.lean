module

public import KatzTao.Bounds
public import KatzTao.Record.Sampling
public import Mathlib.Data.Int.Interval

@[expose] public section
/-! Cardinality, reversal of progressions, and the zero direction. -/
noncomputable section
open Finset C3b Real
namespace KatzTao.AP
open Flow
variable {a b k M : ℕ}

lemma powers {N : ℕ} (hn : 0 < N) (hm : 0 < M)
    (h : (a : ℝ) * log N ≤ (b : ℝ) * log M) : N ^ a ≤ M ^ b := by
  have n : 0 < (N : ℝ) := by exact_mod_cast hn
  have m : 0 < (M : ℝ) := by exact_mod_cast hm
  have w := (log_le_log_iff (pow_pos n a) (pow_pos m b)).mp (by
    rw [log_pow, log_pow]; exact h)
  exact_mod_cast w

theorem Rule.lines (rule : Rule k a b) (S : Finset ℝ) (ne : S.Nonempty)
    (A : ℝ → ℝ) (small : ∀ j : ℕ, j < k → (S.image (pos A id j)).card ≤ M) :
    (a : ℝ) * log S.card ≤ (b : ℝ) * log M := by
  let P := uniform S ne
  have inj : Factors P A id := fun _ _ _ _ h => congrArg A h
  have cap : Band P A id k (log M) := by
    intro j hj
    exact ent_bound P _ _ M (fun _ hi => mem_image_of_mem _ hi) (small j hj)
  have h := rule inj cap
  rw [show ent P id = log S.card from uniform_id S ne] at h
  exact h

/-- The output counts distinct directions even when the line set
contains several lines in the same direction. -/
theorem Rule.graph (rule : Rule k a b) (hk : 0 < k) (ha : 0 < a)
    (E : Finset (ℝ × ℝ)) (M : ℕ)
    (small : ∀ j : ℕ, j < k → (E.image (fun p => p.1 + (j : ℝ) * p.2)).card ≤ M) :
    (E.image Prod.snd).card ^ a ≤ M ^ b := by
  rcases E.eq_empty_or_nonempty with h | ne
  · simp [h, zero_pow ha.ne']
  let S := E.image Prod.snd
  have exists_A (d : ℝ) : ∃ x, d ∈ S → (x, d) ∈ E := by
    by_cases e : d ∈ S
    · obtain ⟨⟨x, y⟩, h, rfl⟩ := mem_image.mp e
      exact ⟨x, fun _ => h⟩
    exact ⟨0, fun h => (e h).elim⟩
  choose A ok using exists_A
  have sm (j : ℕ) (hj : j < k) : (S.image (pos A id j)).card ≤ M := by
    refine le_trans (card_le_card ?_) (small j hj)
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨(A d, d), ok d hd, rfl⟩
  have hS : S.Nonempty := ne.image _
  exact powers (card_pos.mpr hS) ((card_pos.mpr (hS.image _)).trans_le (sm 0 hk))
    (rule.lines S hS A sm)

variable {N : ℕ}

/-- The constant line takes the largest value in the set. -/
structure Table (N k : ℕ) (C : Finset ℕ) where
  /-- Finite set of directions. -/
  S : Finset ℝ
  zero : 0 ∈ S
  forward : 0 < N → 1 ∈ S
  count : S.card = 2 * N + 1
  /-- Starting point chosen for each direction. -/
  A : ℝ → ℝ
  top : ∀ x ∈ C, (x : ℝ) ≤ A 0
  entry : ∀ d ∈ S, ∀ j : ℕ, j < k → ∃ x ∈ C, pos A id j d = (x : ℝ)

theorem table {C : Finset ℕ} (ne : C.Nonempty) (x : ℕ → ℕ)
    (mem : ∀ d, 1 ≤ d ∧ d ≤ N → ∀ j : ℕ, j < k → x d + j * d ∈ C) :
    Nonempty (Table N k C) := by
  let I := Icc (-(N : ℤ)) N
  let S := I.image (fun z : ℤ => (z : ℝ))
  have zero : (0 : ℝ) ∈ S := mem_image.mpr ⟨0, by simp [I], by simp⟩
  have count : S.card = 2 * N + 1 := by
    unfold S I
    rw [card_image_of_injective _ (fun i j h => by exact_mod_cast h), Int.card_Icc]
    omega
  let z := C.max' ne
  have line (d : ℝ) : ∃ a : ℝ, (d = 0 → a = z) ∧
      (d ∈ S → ∀ j : ℕ, j < k → ∃ t ∈ C, a + j * d = (t : ℝ)) := by
    by_cases eq : d = 0
    · exact ⟨z, fun _ => rfl, fun _ _ _ => ⟨z, max'_mem _ _, by simp [eq]⟩⟩
    by_cases hs : d ∈ S
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hs
      obtain ⟨hl, hu⟩ := mem_Icc.mp hw
      have hn : w ≠ 0 := by exact_mod_cast eq
      let e := w.natAbs
      have he : 1 ≤ e ∧ e ≤ N := by unfold e; omega
      rcases lt_or_gt_of_ne hn with neg | posi
      · have heq : (w : ℝ) = -(e : ℝ) := by exact_mod_cast (show w = -(e : ℤ) by unfold e; omega)
        refine ⟨(x e : ℝ) + ((k - 1 : ℕ) : ℝ) * e, fun h => (eq h).elim, fun _ j hj =>
          ⟨_, mem e he (k - 1 - j) (by omega), ?_⟩⟩
        rw [heq, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show j ≤ k - 1 by omega)]
        ring
      · have heq : (w : ℝ) = (e : ℝ) := by exact_mod_cast (show w = (e : ℤ) by unfold e; omega)
        exact ⟨x e, fun h => (eq h).elim, fun _ j hj => ⟨_, mem e he j hj, by simp [heq]⟩⟩
    exact ⟨0, fun h => (eq h).elim, fun h => (hs h).elim⟩
  choose A hA using line
  have forward (h : 0 < N) : (1 : ℝ) ∈ S := mem_image.mpr ⟨1, mem_Icc.mpr (by omega), by simp⟩
  exact ⟨⟨S, zero, forward, count, A, fun i hi => by
    rw [(hA 0).1 rfl]
    exact_mod_cast le_max' _ _ hi,
    fun d => (hA d).2⟩⟩

namespace Table
variable {C : Finset ℕ} (T : Table N k C)

lemma ne : T.S.Nonempty := ⟨0, T.zero⟩

/-- Uniform probability law on the table of directions. -/
def P := uniform T.S T.ne

lemma inj : Factors T.P T.A id := fun _ _ _ _ h => congrArg _ h

lemma size : ent T.P id = log (2 * (N : ℝ) + 1) := by
  rw [P, uniform_id, T.count]
  push_cast
  rfl

lemma cap : Band T.P T.A id k (log C.card) := by
  intro j hj
  refine ent_bound T.P _ (C.image (fun x : ℕ => (x : ℝ))) _ ?_ card_image_le
  intro d hd
  obtain ⟨x, hx, e⟩ := T.entry _ hd j hj
  exact mem_image.mpr ⟨x, hx, e.symm⟩

include T in
theorem power (rule : Rule k a b) (ne : C.Nonempty) : (2 * N + 1) ^ a ≤ C.card ^ b := by
  have h := rule T.inj T.cap
  rw [T.size] at h
  apply powers (by omega) (card_pos.mpr ne)
  push_cast
  exact h

end Table
end KatzTao.AP
