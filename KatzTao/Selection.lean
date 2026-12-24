module

public import KatzTao.Control

@[expose] public section
/-! Select a pair of nearly maximal entropy using a finite set of tests. -/
noncomputable section
open C3b Real Finset
namespace KatzTao.Adv
open Flow AP
variable {F : Finset ℚ} {p : ℝ}

/-- A finite test set outside the forbidden set suffices to deduce the property. -/
def Need (F : Finset ℚ) (P : Family → ℝ → Prop) :=
  ∃ T : Finset ℚ, Disjoint T F ∧ ∀ L m, L.cap T m → P L m

namespace Need
variable {P Q : Family → ℝ → Prop}

theorem mono (h : Need F P) (imp : ∀ L m, P L m → Q L m) : Need F Q := by
  obtain ⟨T, d, t⟩ := h
  exact ⟨T, d, fun L m cap => imp L m (t L m cap)⟩

theorem both (h : Need F P) (g : Need F Q) : Need F (fun L m => P L m ∧ Q L m) := by
  obtain ⟨T, d, t⟩ := h
  obtain ⟨R, e, u⟩ := g
  exact ⟨T ∪ R, disjoint_union_left.mpr ⟨d, e⟩, fun L m cap =>
    ⟨t L m (fun i hi => cap _ (mem_union_left _ hi)), u L m (fun i hi =>
        cap _ (mem_union_right _ hi))⟩⟩

theorem many {ι : Type} (S : Finset ι) {P : ι → Family → ℝ → Prop}
    (h : ∀ i ∈ S, Need F (P i)) : Need F (fun L m => ∀ i ∈ S, P i L m) := by
  choose f d t using fun i : S => h i i.2
  refine ⟨S.attach.biUnion f, disjoint_left.mpr ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact disjoint_left.mp (d i) hi
  intro L m cap i hi
  exact t ⟨i, hi⟩ L m (fun x hx => cap _ (mem_biUnion.mpr ⟨⟨i, hi⟩, mem_attach _ _, hx⟩))

theorem atSite (i : Site F) : Need F (fun L m => L.cap (base i) m) :=
  ⟨base i, base_free i, fun _ _ c => c⟩

end Need

variable {J : Finset ℚ}

lemma Need.weaken {P : Family → ℝ → Prop} (h : Need J P) (f : F ⊆ J) : Need F P := by
  obtain ⟨T, d, r⟩ := h
  exact ⟨T, d.mono_right f, r⟩

end KatzTao.Adv
