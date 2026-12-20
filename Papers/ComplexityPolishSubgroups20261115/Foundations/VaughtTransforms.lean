module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Baire.BaireMeasurable

/-!
# Actual Vaught transforms and their elementary algebra

For open U these are Gao, Invariant Descriptive Set Theory (2009), Definition3.2.2, p76:
the action section in U is nonmeagre, respectively comeagre in U. Equivalently its
complement within U is meagre in the group. The definitions also handle empty U.
All elementary results below are proved; no pointclass-bound or classification axiom occurs.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set

namespace VaughtTransforms

universe u v

variable {G : Type u} {X : Type v} [TopologicalSpace G] [SMul G X]

/-- The actual nonmeagre action-section transform. -/
def delta (U : Set G) (A : Set X) : Set X :=
  {x | ¬IsMeagre {g : G | g ∈ U ∧ g • x ∈ A}}

/-- The actual comeagre action-section transform for open U. -/
def star (U : Set G) (A : Set X) : Set X :=
  {x | IsMeagre {g : G | g ∈ U ∧ g • x ∉ A}}

theorem compl_delta (U : Set G) (A : Set X) : (delta U A)ᶜ = star U Aᶜ := by
  classical
  ext x
  simp only [delta, star, mem_compl_iff, mem_ofPred_eq, not_not]

theorem compl_star (U : Set G) (A : Set X) : (star U A)ᶜ = delta U Aᶜ := by
  ext x
  simp only [delta, star, mem_compl_iff, mem_ofPred_eq]

theorem delta_mono {U : Set G} {A B : Set X} (h : A ⊆ B) : delta U A ⊆ delta U B := by
  intro x hx hb
  have hs : {g : G | g ∈ U ∧ g • x ∈ A} ⊆ {g : G | g ∈ U ∧ g • x ∈ B} :=
    fun _ hg ↦ ⟨hg.1, h hg.2⟩
  exact hx (IsMeagre.mono hs hb)

theorem star_mono {U : Set G} {A B : Set X} (h : A ⊆ B) : star U A ⊆ star U B := by
  intro x hx
  have hs : {g : G | g ∈ U ∧ g • x ∉ B} ⊆ {g : G | g ∈ U ∧ g • x ∉ A} :=
    fun _ hg ↦ ⟨hg.1, fun ha ↦ hg.2 (h ha)⟩
  exact IsMeagre.mono hs hx

theorem delta_mono_parameter {U V : Set G} {A : Set X} (h : U ⊆ V) :
    delta U A ⊆ delta V A := by
  intro x hx hv
  have hs : {g : G | g ∈ U ∧ g • x ∈ A} ⊆ {g : G | g ∈ V ∧ g • x ∈ A} :=
    fun _ hg ↦ ⟨h hg.1, hg.2⟩
  exact hx (IsMeagre.mono hs hv)

theorem star_antitone_parameter {U V : Set G} {A : Set X} (h : U ⊆ V) :
    star V A ⊆ star U A := by
  intro x hx
  have hs : {g : G | g ∈ U ∧ g • x ∉ A} ⊆ {g : G | g ∈ V ∧ g • x ∉ A} :=
    fun _ hg ↦ ⟨h hg.1, hg.2⟩
  exact IsMeagre.mono hs hx

end VaughtTransforms

/-- Homeomorphisms preserve actual meagreness in both directions. -/
theorem isMeagre_preimage_homeomorph_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (A : Set Y) :
    IsMeagre (e ⁻¹' A) ↔ IsMeagre A := by
  constructor
  · intro h
    have hh := h.preimage_of_isOpenMap e.symm.continuous e.symm.isOpenMap
    have heq : e.symm ⁻¹' (e ⁻¹' A) = A := by
      ext y
      change e (e.symm y) ∈ A ↔ y ∈ A
      rw [e.apply_symm_apply]
    rw [heq] at hh
    exact hh
  · intro h
    exact h.preimage_of_isOpenMap e.continuous e.isOpenMap

namespace VaughtTransforms

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulAction G X]

/-- Full-group transforms are invariant by actual translation of the action sections. -/
theorem mem_delta_univ_smul_iff (A : Set X) (h : G) (x : X) :
    h • x ∈ delta (Set.univ : Set G) A ↔ x ∈ delta (Set.univ : Set G) A := by
  let e : G ≃ₜ G := Homeomorph.mulRight h
  have he : {g : G | g • (h • x) ∈ A} = e ⁻¹' {g : G | g • x ∈ A} := by
    ext g
    simp only [mem_ofPred_eq, mem_preimage, e, Homeomorph.coe_mulRight, mul_smul]
  change (¬IsMeagre {g : G | g ∈ Set.univ ∧ g • (h • x) ∈ A}) ↔
    ¬IsMeagre {g : G | g ∈ Set.univ ∧ g • x ∈ A}
  simp only [mem_univ, true_and]
  rw [he]
  exact not_congr (isMeagre_preimage_homeomorph_iff e _)

theorem mem_star_univ_smul_iff (A : Set X) (h : G) (x : X) :
    h • x ∈ star (Set.univ : Set G) A ↔ x ∈ star (Set.univ : Set G) A := by
  have hc := compl_star (Set.univ : Set G) A
  have hd := mem_delta_univ_smul_iff Aᶜ h x
  simpa only [← hc, mem_compl_iff, not_iff_not] using hd

#print axioms compl_delta
#print axioms delta_mono
#print axioms isMeagre_preimage_homeomorph_iff
#print axioms mem_delta_univ_smul_iff
#print axioms mem_star_univ_smul_iff

end VaughtTransforms

end Papers.ComplexityPolishSubgroups20261115
