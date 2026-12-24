module

public import KatzTao

public section

open Filter Green37 KatzTao.Epoch
open scoped Asymptotics
namespace Kakeya

theorem arithmetic :
    ∃ X : Finset (ℤ × ℤ), (0, 0) ∈ X ∧ (∀ v ∈ X, v ≠ (0, 0) → v.1 + v.2 ≠ 0) ∧
      ∀ (E : Finset (ℤ × ℤ)) (M : ℕ),
        (∀ v ∈ X, (E.image (fun p => v.1 * p.1 + v.2 * p.2)).card ≤ M) →
        (E.image (fun p => p.1 - p.2)).card ^ 2849 ≤ M ^ 4772 :=
  KatzTao.Adv.Path.arithmetic

theorem newton_bound :
    ∃ r : ℕ, 0 < r ∧ ∀ k ≥ r, ∀ N : ℕ, 0 < N →
      (2 * (N : ℝ) + 1) ^ ((2849 : ℝ) / 4772) + ((k - r : ℕ) : ℝ) ≤ (m N k : ℝ) :=
  Green37.newton_bound

theorem newton_asymptotic :
    ∃ r : ℕ, ∀ k ≥ r, (fun N : ℕ => (N : ℝ) ^ ((2849 : ℝ) / 4772)) =O[atTop] fun N => (m N k : ℝ) :=
  Green37.newton_asymptotic

theorem no_edge_gadget (h s v u c : ℤ) (hh : h ≠ 0) (su : s ≠ u) (hc : c ≠ 0)
    (X : Finset Point) (ok : ∀ x ∈ X, x ≠ (0, 0) → x.1 + x.2 ≠ 0) :
    ∃ G : Finset Point, G.card = 3 ∧ Set.InjOn delta (G : Set Point) ∧
      ∀ (I : Type) (edges : Set (I × I × Point)) (l r : Fin 3 → I),
        (∀ e ∈ edges, e.2.2 ∈ X) →
        ¬ ∀ a b, cornerAt h s v G a → cornerAt h s v G b →
          (key h u c a = key h u c b ↔ joins G edges l r a b) :=
  KatzTao.Epoch.no_edge_gadget h s v u c hh su hc X ok

theorem no_direct_links (h s v u c : ℤ) (hh : h ≠ 0) (su : s ≠ u) (hc : c ≠ 0) :
    ∃ G : Finset Point, G.card = 12 ∧ Set.InjOn delta (G : Set Point) ∧
      ∀ links : Set Link, (∀ e ∈ links, e.2.2.1 + e.2.2.2 ≠ 0) →
        ¬ ∀ a b, cornerAt h s v G a → cornerAt h s v G b →
          (key h u c a = key h u c b ↔ linked links a b) :=
  KatzTao.Epoch.no_direct_links h s v u c hh su hc

end Kakeya
