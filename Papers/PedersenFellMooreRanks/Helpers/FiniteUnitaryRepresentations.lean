module
public import Papers.PedersenFellMooreRanks.Helpers.FullGroupCStarTypes
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
@[expose] public section
namespace Papers.PedersenFellMooreRanks
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [Finite G]
/-- If [a strongly continuous unitary representation of a finite group is
irreducible](hyp:hπ), then [its complex representation space is finite-dimensional](goal). -/
lemma finiteGroupUnitary_finiteDimensional
    (π : StronglyContinuousUnitaryRepresentation.{u,v} G) (hπ : π.IsIrreducible) :
    FiniteDimensional ℂ π.H := by
  classical
  let : Nontrivial π.H := hπ.1
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : π.H)
  let V : Submodule ℂ π.H := Submodule.span ℂ (Set.range (fun g : G ↦ π.op g ξ))
  have hfd : FiniteDimensional ℂ V :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range (fun g : G ↦ π.op g ξ))
  let := hfd
  have hclosed : IsClosed (V : Set π.H) := V.closed_of_finiteDimensional
  have hinv (g : G) (x : π.H) (hx : x ∈ V) : π.op g x ∈ V := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨h, rfl⟩ := hx
        have hmul : π.op g (π.op h ξ) = π.op (g*h) ξ :=
          (congrArg (fun T ↦ T ξ) (π.map_mul g h)).symm
        rw [hmul]
        exact Submodule.subset_span ⟨g*h, rfl⟩
    | zero => simpa only [map_zero] using V.zero_mem
    | add x y hx hy ihx ihy => simpa only [map_add] using V.add_mem ihx ihy
    | smul c x hx ih => simpa only [map_smul] using V.smul_mem c ih
  have hξV : ξ ∈ V := by
    have heq : π.op 1 ξ = ξ := by rw [π.map_one]; rfl
    exact heq ▸ (Submodule.subset_span (show π.op 1 ξ ∈ Set.range (fun g : G ↦ π.op g ξ)
      from ⟨1, rfl⟩))
  have htop : V = ⊤ := by
    rcases hπ.2 V hclosed hinv with hbot | htop
    · have hz : ξ = 0 := by simpa only [hbot, Submodule.mem_bot] using hξV
      exact (hξ hz).elim
    · exact htop
  exact FiniteDimensional.of_surjective V.subtype (fun x ↦ ⟨⟨x, by simp [htop]⟩, rfl⟩)
end Papers.PedersenFellMooreRanks


