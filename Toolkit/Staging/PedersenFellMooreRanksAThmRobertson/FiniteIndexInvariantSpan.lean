module

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RepresentationTheory.Basic

/-!
# Spanning by translates across a finite index subgroup

A finite dimensional subspace invariant under a finite index subgroup lies in a finite
dimensional subspace invariant under the whole group. This algebraic step does not require
the subgroup to be open or closed. It is separated from the analytic problem of finding
such a subspace in a restricted unitary representation.
-/

public section

universe u v w

namespace Toolkit.Tricks.Topology

/-- For [a group](hyp:G,hGroup) acting linearly on
[a vector space over a division ring](hyp:𝕜,hField,E,hAdd,hModule) through
[a representation](hyp:ρ), [a finite index subgroup](hyp:H,hIndex) preserving
[a subspace](hyp:W,hInvariant) of [finite dimension](hyp:hFinite) guarantees
[a finite dimensional subspace containing it that is invariant under the entire group](goal).

Take the sum of all translates of W. Choose representatives of the finite left coset
space G/H. Subgroup invariance identifies each translate with the translate by its coset
representative, so only finitely many finite dimensional subspaces are needed.
No normality assumption, topology, induction/coinduction equivalence, or irreducible
decomposition is used in this lemma.
-/
theorem exists_finiteDimensional_invariant_extension_of_finiteIndex
    {𝕜 : Type u} [hField : DivisionRing 𝕜] {G : Type v} [hGroup : Group G]
    {E : Type w} [hAdd : AddCommGroup E] [hModule : Module 𝕜 E]
    (ρ : Representation 𝕜 G E) (H : Subgroup G) (hIndex : H.FiniteIndex)
    (W : Submodule 𝕜 E)
    (hInvariant : ∀ (h : H) (v : E), v ∈ W → ρ h v ∈ W)
    (hFinite : FiniteDimensional 𝕜 W) :
    ∃ V : Submodule 𝕜 E, W ≤ V ∧ FiniteDimensional 𝕜 V ∧
      ∀ (g : G) (v : E), v ∈ V → ρ g v ∈ V := by
  classical
  have : H.FiniteIndex := hIndex
  have : FiniteDimensional 𝕜 W := hFinite
  let V : Submodule 𝕜 E := ⨆ q : G ⧸ H, W.map (ρ q.out)
  have hmap (g : G) : W.map (ρ g) ≤ V := by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
    rintro _ ⟨v, hv, rfl⟩
    apply Submodule.mem_iSup_of_mem (g : G ⧸ H)
    refine ⟨ρ (h⁻¹ : H) v, hInvariant h⁻¹ v hv, ?_⟩
    rw [hh, map_mul]
    simp
  refine ⟨V, ?_, inferInstance, ?_⟩
  · intro v hv
    apply hmap 1
    exact ⟨v, hv, by simp⟩
  · intro g v hv
    have hle : V.map (ρ g) ≤ V := by
      dsimp only [V]
      rw [Submodule.map_iSup]
      apply iSup_le
      intro q
      rw [← Submodule.map_comp]
      simpa only [map_mul, Module.End.mul_eq_comp] using hmap (g * q.out)
    exact hle ⟨v, hv, rfl⟩

end Toolkit.Tricks.Topology
