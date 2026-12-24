module

public import KatzTao.Chain

@[expose] public section
/-! Clearing all denominators at once. -/
noncomputable section
open C3b Real Finset
namespace KatzTao.Adv
open Flow AP

lemma interval (S : Finset ℚ) : ∃ d o k : ℕ, 0 < d ∧ 0 < k ∧
    ∀ t ∈ S, ∃ j : ℕ, j < k ∧ (o : ℝ) + d * t = j := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, 0, 1, by decide, by decide, by simp⟩
  | @insert x T _ ih =>
    obtain ⟨d, o, k, hd, hk, fit⟩ := ih
    have den := x.den_pos
    let r : ℤ := d * x.num
    let z := (r.natAbs + r : ℤ).toNat
    have iz : (z : ℤ) = r.natAbs + r := Int.toNat_of_nonneg (by omega)
    have rz : (z : ℝ) = r.natAbs + (r : ℝ) := by
      have h := congrArg (fun n : ℤ => (n : ℝ)) iz
      simpa only [Int.cast_add, Int.cast_natCast] using h
    have q : (x.den : ℝ) * (x : ℝ) = x.num := by
      rw [Rat.cast_def]
      exact mul_div_cancel₀ _ (by positivity)
    refine ⟨d * x.den, o * x.den + r.natAbs, k * x.den + r.natAbs + o * x.den + z + 1,
      Nat.mul_pos hd den, by omega, ?_⟩
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · refine ⟨o * t.den + z, by omega, ?_⟩
      push_cast
      rw [rz]
      unfold r
      push_cast
      linear_combination (d : ℝ) * q
    obtain ⟨j, hj, e⟩ := fit t ht
    refine ⟨j * x.den + r.natAbs, by have := Nat.mul_lt_mul_of_pos_right hj den; omega, ?_⟩
    push_cast
    linear_combination (x.den : ℝ) * e

lemma unconditional {Ω A : Type} (P : FinProb Ω) (X : Ω → A) :
    Hc P (fun _ => ()) X = ent P X := by
  unfold Hc
  rw [ent_const, sub_zero]
  apply ent_eq_of_equiv
  intro i _ j _
  simp [pair]

theorem available_rule {a b : ℕ} (hb : 0 < b) (good : Available ((a : ℝ) / b)) :
    ∃ k : ℕ, 0 < k ∧ Rule k a b := by
  obtain ⟨S, _, ok⟩ := good ∅
  obtain ⟨d, o, k, hd, hk, fit⟩ := interval S
  refine ⟨k, hk, ?_⟩
  intro Ω P A D m det cap
  let B := pos A D o
  let E (i : Ω) := (d : ℝ) * D i
  have nz : (d : ℝ) ≠ 0 := by positivity
  let L : Family := ⟨Ω, Unit, P, fun _ => (), B, E,
    fun i hi j hj eq => translate det o _ hi _ hj (mul_left_cancel₀ nz eq)⟩
  have low : L.h = ent P D := by
    refine (unconditional P E).trans (ent_eq_of_equiv ?_)
    exact fun _ _ _ _ => ⟨mul_left_cancel₀ nz, congrArg ((d : ℝ)*·)⟩
  have bound := ok L m (by
    intro t ht
    obtain ⟨j, hj, e⟩ := fit t ht
    have eq : L.X t = pos A D j := by
      funext i
      change A i + (o : ℝ) * D i + (t : ℝ) * ((d : ℝ) * D i) = A i + (j : ℝ) * D i
      rw [← e]
      ring
    change Hc P (fun _ => ()) (L.X t) ≤ m
    rw [unconditional, eq]
    exact cap _ hj)
  rw [low, div_mul_eq_mul_div] at bound
  have dn : (0 : ℝ) < b := by positivity
  exact ((div_le_iff₀ dn).mp bound).trans_eq (mul_comm ..)

end KatzTao.Adv
