module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.VaughtDenseGDelta
public import Mathlib.GroupTheory.GroupAction.Defs

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.VaughtTransforms

open Set MulAction

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [BaireSpace G] [MulAction G X]

private theorem smul_mem_orbit_iff {x y : X} (g : G) :
    g • y ∈ orbit G x ↔ y ∈ orbit G x := by
  simp only [mem_orbit_iff]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨g⁻¹ * h, by rw [mul_smul, hh, inv_smul_smul]⟩
  · rintro ⟨h, rfl⟩
    exact ⟨g * h, mul_smul _ _ _⟩

theorem mem_delta_univ_of_mem_star_univ {A : Set X} {x : X}
    (h : x ∈ star (univ : Set G) A) : x ∈ delta (univ : Set G) A := by
  change IsMeagre {g : G | g ∈ (univ : Set G) ∧ g • x ∉ A} at h
  intro hSmall
  refine not_isMeagre_of_isOpen isOpen_univ (⟨1, mem_univ _⟩ : (univ : Set G).Nonempty)
    ((hSmall.union h).mono ?_)
  intro g _
  by_cases hg : g • x ∈ A
  · exact Or.inl ⟨mem_univ _, hg⟩
  · exact Or.inr ⟨mem_univ _, hg⟩

theorem delta_univ_subset_orbit {x : X} {A : Set X} (hA : A ⊆ orbit G x) :
    delta (univ : Set G) A ⊆ orbit G x := by
  intro y hy
  by_contra hn
  apply hy
  refine IsMeagre.empty.mono ?_
  intro g hg
  exact (hn ((smul_mem_orbit_iff g).mp (hA hg.2))).elim

theorem delta_univ_eq_orbit {x : X} {A : Set X} (hA : A ⊆ orbit G x)
    (hx : x ∈ delta (univ : Set G) A) : delta (univ : Set G) A = orbit G x := by
  refine (delta_univ_subset_orbit hA).antisymm ?_
  rintro y ⟨g, rfl⟩
  exact (mem_delta_univ_smul_iff A g x).mpr hx

theorem star_univ_eq_orbit {x : X} {A : Set X} (hA : A ⊆ orbit G x)
    (hx : x ∈ star (univ : Set G) A) : star (univ : Set G) A = orbit G x := by
  have hsub : star (univ : Set G) A ⊆ orbit G x :=
    fun _ hy ↦ delta_univ_subset_orbit hA (mem_delta_univ_of_mem_star_univ hy)
  refine hsub.antisymm ?_
  rintro y ⟨g, rfl⟩
  exact (mem_star_univ_smul_iff A g x).mpr hx

theorem mem_star_univ_of_orbit_trace {x : X} {W A : Set X}
    (hx : x ∈ star (univ : Set G) W) (hTrace : orbit G x ∩ W ⊆ A) :
    x ∈ star (univ : Set G) A := by
  refine IsMeagre.mono ?_ hx
  intro g hg
  exact ⟨hg.1, fun hw ↦ hg.2 (hTrace ⟨⟨g, rfl⟩, hw⟩)⟩

theorem orbit_eq_delta_inter_star_of_trace {x : X} {W A B : Set X}
    (hx : x ∈ star (univ : Set G) W)
    (hTrace : orbit G x ∩ W = (A ∩ B) ∩ W) :
    orbit G x = delta (univ : Set G) A ∩ star (univ : Set G) (B ∩ W) := by
  ext y
  constructor
  · rintro ⟨g, rfl⟩
    have hA : x ∈ star (univ : Set G) A := mem_star_univ_of_orbit_trace hx (by
      rw [hTrace]
      exact inter_subset_left.trans inter_subset_left)
    have hB : x ∈ star (univ : Set G) (B ∩ W) := mem_star_univ_of_orbit_trace hx (by
      rw [hTrace]
      exact fun _ hy ↦ ⟨hy.1.2, hy.2⟩)
    exact ⟨(mem_delta_univ_smul_iff A g x).mpr (mem_delta_univ_of_mem_star_univ hA),
      (mem_star_univ_smul_iff (B ∩ W) g x).mpr hB⟩
  · rintro ⟨hyA, hyB⟩
    by_contra hn
    apply hyA
    refine IsMeagre.mono ?_ hyB
    intro g hg
    refine ⟨hg.1, fun hbw ↦ ?_⟩
    have hy : g • y ∈ (A ∩ B) ∩ W := ⟨⟨hg.2, hbw.1⟩, hbw.2⟩
    rw [← hTrace] at hy
    exact hn ((smul_mem_orbit_iff g).mp hy.1)

theorem orbit_eq_delta_or_star_of_trace {x : X} {W A B : Set X}
    (hx : x ∈ star (univ : Set G) W)
    (hTrace : orbit G x ∩ W = (A ∪ B) ∩ W) :
    orbit G x = delta (univ : Set G) (A ∩ W) ∨
      orbit G x = star (univ : Set G) (B ∩ W) := by
  have hA : A ∩ W ⊆ orbit G x := by
    intro y hy
    have hMem : y ∈ (A ∪ B) ∩ W := ⟨Or.inl hy.1, hy.2⟩
    rw [← hTrace] at hMem
    exact hMem.1
  have hB : B ∩ W ⊆ orbit G x := by
    intro y hy
    have hMem : y ∈ (A ∪ B) ∩ W := ⟨Or.inr hy.1, hy.2⟩
    rw [← hTrace] at hMem
    exact hMem.1
  by_cases h : IsMeagre {g : G | g ∈ (univ : Set G) ∧ g • x ∈ A ∩ W}
  · right
    refine (star_univ_eq_orbit hB ?_).symm
    change IsMeagre {g : G | g ∈ (univ : Set G) ∧ g • x ∉ W} at hx
    refine IsMeagre.mono ?_ (hx.union h)
    intro g hg
    by_cases hw : g • x ∈ W
    · have ho : g • x ∈ (A ∪ B) ∩ W := by
        rw [← hTrace]
        exact ⟨⟨g, rfl⟩, hw⟩
      have hna : g • x ∉ B := fun hbg ↦ hg.2 ⟨hbg, hw⟩
      exact Or.inr ⟨hg.1, ho.1.resolve_right hna, hw⟩
    · exact Or.inl ⟨hg.1, hw⟩
  · exact Or.inl (delta_univ_eq_orbit hA h).symm

end Papers.ComplexityPolishSubgroups20261115.VaughtTransforms
