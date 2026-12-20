module

public import Papers.LiminaryCharacterization20261113.Helpers.FiberRepresentations

/-! # The topology on the constructed finite-fiber spectrum points

Kernel nonvanishing pulls back to nonvanishing of continuous fields. Conversely,
neighborhood-supported matrix fields recover every base open set, so the evaluation
representations embed the base with exactly its original topology.
-/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

open Set Helpers TopologicalSpace

variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

-- @node: diagonalHereditary_fiberPoint_preimage_kernelOpen
/-- If [a is positive](hyp:ha), [a is diagonal with positive coefficients exactly on
the first w coordinates at each point](hyp:hdiag), and [w is lower semicontinuous and
at least one everywhere](hyp:hw), then [the inverse image of the spectrum's basic open
set where b is outside the representation kernel is exactly the set of base points
where b does not vanish](goal). -/
lemma diagonalHereditary_fiberPoint_preimage_kernelOpen (w : X → ℕ)
    {a : CompactOperatorFields X} (ha : Positive a) (hdiag : IsDiagonalField X w a)
    (hw : FellOneFunction X w) (b : hereditaryAlgebra a) :
    diagonalHereditary_fiberPoint w ha hdiag hw ⁻¹' kernelOpen b =
      {x | b.1 x ≠ 0} := by
  ext x
  change b ∉ algebraKernel (diagonalHereditary_fiberPoint w ha hdiag hw x) ↔ _
  rw [diagonalHereditary_fiberPoint_kernel]
  rfl

-- @node: diagonalHereditary_fiberPoint_continuous
/-- If [a is positive](hyp:ha), [a is diagonal with positive coefficients exactly on
the first w coordinates at each point](hyp:hdiag), and [w is lower semicontinuous and
at least one everywhere](hyp:hw), then [the map sending a base point to its irreducible
evaluation representation class is continuous](goal). -/
@[fun_prop] lemma diagonalHereditary_fiberPoint_continuous (w : X → ℕ)
    {a : CompactOperatorFields X} (ha : Positive a) (hdiag : IsDiagonalField X w a)
    (hw : FellOneFunction X w) :
    Continuous (diagonalHereditary_fiberPoint w ha hdiag hw) := by
  apply (primitiveKernelMap_isInducing (A := hereditaryAlgebra a)).continuous_iff.mpr
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨b, rfl⟩
  rw [Set.preimage_comp, primitiveKernelMap_preimage_open,
    diagonalHereditary_fiberPoint_preimage_kernelOpen]
  exact isOpen_ne.preimage b.1.continuous

-- @node: diagonalHereditary_fiberPoint_open_lift
/-- If [a is positive](hyp:ha), [a is diagonal with positive coefficients exactly on
the first w coordinates at each point](hyp:hdiag), [w is lower semicontinuous and at
least one everywhere](hyp:hw), and [U is open in the base space](hyp:hU), then [there
is an open subset of the spectrum whose inverse image under the evaluation-class map
is exactly U](goal). -/
lemma diagonalHereditary_fiberPoint_open_lift (w : X → ℕ)
    {a : CompactOperatorFields X} (ha : Positive a) (hdiag : IsDiagonalField X w a)
    (hw : FellOneFunction X w) {U : Set X} (hU : IsOpen U) :
    ∃ V : Set (Spectrum (hereditaryAlgebra a)), IsOpen V ∧
      diagonalHereditary_fiberPoint w ha hdiag hw ⁻¹' V = U := by
  classical
  let C := {b : hereditaryAlgebra a | ∀ y, y ∉ U → b.1 y = 0}
  refine ⟨⋃ b : C, kernelOpen b.1, isOpen_iUnion (fun b ↦
    spectrum_kernelOpen_isOpen b.1), ?_⟩
  ext x
  simp only [mem_preimage, mem_iUnion]
  constructor
  · rintro ⟨b, hb⟩
    have hne : b.1.1 x ≠ 0 := by
      change x ∈ diagonalHereditary_fiberPoint w ha hdiag hw ⁻¹' kernelOpen b.1 at hb
      rwa [diagonalHereditary_fiberPoint_preimage_kernelOpen] at hb
    by_contra hx
    exact hne (b.2 x hx)
  · intro hx
    obtain ⟨b, hb, hs⟩ := (diagonalHereditary_isOpen_iff_local_nonzero
      w hdiag hw U).mp hU x hx
    refine ⟨⟨b, hs⟩, ?_⟩
    change x ∈ diagonalHereditary_fiberPoint w ha hdiag hw ⁻¹' kernelOpen b
    rwa [diagonalHereditary_fiberPoint_preimage_kernelOpen]

-- @node: diagonalHereditary_fiberPoint_isInducing
/-- If [a is positive](hyp:ha), [a is diagonal with positive coefficients exactly on
the first w coordinates at each point](hyp:hdiag), and [w is lower semicontinuous and
at least one everywhere](hyp:hw), then [the original base topology equals the topology
induced from the spectrum by the evaluation-class map](goal). -/
lemma diagonalHereditary_fiberPoint_isInducing (w : X → ℕ)
    {a : CompactOperatorFields X} (ha : Positive a) (hdiag : IsDiagonalField X w a)
    (hw : FellOneFunction X w) :
    Topology.IsInducing (diagonalHereditary_fiberPoint w ha hdiag hw) := by
  constructor
  apply (diagonalHereditary_fiberPoint_continuous w ha hdiag hw).le_induced.antisymm
  intro U hU
  exact diagonalHereditary_fiberPoint_open_lift w ha hdiag hw hU

-- @node: diagonalHereditary_fiberPoint_isEmbedding
/-- If [a is positive](hyp:ha), [a is diagonal with positive coefficients exactly on
the first w coordinates at each point](hyp:hdiag), and [w is lower semicontinuous and
at least one everywhere](hyp:hw), then [the evaluation-class map is a topological
embedding of the base space into the spectrum](goal). -/
lemma diagonalHereditary_fiberPoint_isEmbedding (w : X → ℕ)
    {a : CompactOperatorFields X} (ha : Positive a) (hdiag : IsDiagonalField X w a)
    (hw : FellOneFunction X w) :
    Topology.IsEmbedding (diagonalHereditary_fiberPoint w ha hdiag hw) :=
  ⟨diagonalHereditary_fiberPoint_isInducing w ha hdiag hw,
    diagonalHereditary_fiberPoint_injective w ha hdiag hw⟩

-- @node: diagonalHereditary_fiberPoint_homeomorphRange
/-- For [a natural-number-valued weight w](hyp:w) on [a locally compact Hausdorff space
X](hyp:X), assume [a is positive](hyp:ha), [a is diagonal with positive coefficients
exactly on the first w coordinates at each point](hyp:hdiag), and
[w is lower semicontinuous and at least one everywhere](hyp:hw). The [homeomorphism
onto the evaluation classes](goal) identifies X with the subspace of the spectrum
formed by its irreducible evaluation representation classes. -/
noncomputable def diagonalHereditary_fiberPoint_homeomorphRange (w : X → ℕ)
    {a : CompactOperatorFields X} (ha : Positive a) (hdiag : IsDiagonalField X w a)
    (hw : FellOneFunction X w) :
    X ≃ₜ Set.range (diagonalHereditary_fiberPoint w ha hdiag hw) :=
  (diagonalHereditary_fiberPoint_isEmbedding w ha hdiag hw).toHomeomorph

-- @node: diagonalHereditary_fiberPoint_homeomorphRange_dimension
/-- If [a is positive](hyp:ha), [a is diagonal with positive coefficients exactly on
the first w coordinates at each point](hyp:hdiag), and [w is lower semicontinuous and
at least one everywhere](hyp:hw), then [the dimension weight at the image of x under
the homeomorphism onto the evaluation classes equals w(x)](goal). -/
lemma diagonalHereditary_fiberPoint_homeomorphRange_dimension (w : X → ℕ)
    {a : CompactOperatorFields X} (ha : Positive a) (hdiag : IsDiagonalField X w a)
    (hw : FellOneFunction X w) (x : X) :
    dimensionWeight (hereditaryAlgebra a)
      (diagonalHereditary_fiberPoint_homeomorphRange w ha hdiag hw x).1 =
      (w x : ℕ∞) := by
  exact diagonalHereditary_fiberPoint_dimension w ha hdiag hw x

end Papers.LiminaryCharacterization20261113
