module
public import Papers.PedersenFellMooreRanks.Helpers.Representations
public import Papers.PedersenFellMooreRanks.Helpers.NonUnitalCStarQuotients
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Weak containment and primitive ideals
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

open scoped CStarAlgebra

-- @env: S2
variable (A : Type u) [NonUnitalCStarAlgebra A] -- @realizes A(scope)

/-- For [a complex C-star algebra, possibly without an identity](hyp:A), the
[primitive spectrum](goal) is the set of closed star ideals that are kernels of
irreducible Hilbert space representations. -/
def PrimitiveSpectrum := {J : ClosedStarIdeal A //
  ∃ π : IrreducibleHilbertRepresentation.{u, u} A, π.1.kernel = (J.ideal : Set A)}
  -- @realizes \Prim(A)(actual closed primitive star ideals)

-- @node: primitiveIdeal_exists
/-- For a complex C-star algebra, possibly without an identity and
[a unitary-equivalence class of irreducible representations](hyp:t), [there is a
primitive ideal whose underlying set equals the kernel of that class](goal). -/
lemma primitiveIdeal_exists (t : AlgebraDual.{u, u} A) :
    ∃ J : PrimitiveSpectrum A, (J.1.ideal : Set A) = algebraKernel t := by
  let π := (Quotient.out t).1
  let K := TwoSidedIdeal.ker π.ρ
  have hK : (K : Set A) = π.kernel := by
    ext a
    exact TwoSidedIdeal.mem_ker π.ρ
  have hclosed : IsClosed (K : Set A) := by
    rw [hK]
    have hc : Continuous π.ρ := map_continuous π.ρ
    exact isClosed_singleton.preimage hc
  let J : ClosedStarIdeal A :=
    { ideal := K
      isClosed := hclosed
      star_mem := by
        intro a ha
        apply (TwoSidedIdeal.mem_ker π.ρ).mpr
        simp only [map_star, (TwoSidedIdeal.mem_ker π.ρ).mp ha, star_zero]
      smul_mem := by
        intro c a ha
        apply (TwoSidedIdeal.mem_ker π.ρ).mpr
        simp only [map_smul, (TwoSidedIdeal.mem_ker π.ρ).mp ha, smul_zero] }
  refine ⟨⟨J, ⟨Quotient.out t, hK.symm⟩⟩, ?_⟩
  change (K : Set A) = algebraKernel t
  rw [hK]
  exact congrArg algebraKernel (Quotient.out_eq t)

/-- For [a complex C-star algebra, possibly without an identity](hyp:A) and
[a unitary-equivalence class of irreducible representations](hyp:t), the
[primitive kernel](goal) is a primitive ideal with the same underlying set as the
kernel of that class. -/
noncomputable def primitiveKernel (t : AlgebraDual.{u, u} A) : PrimitiveSpectrum A :=
  Classical.choose (primitiveIdeal_exists A t)

/-- For [a complex C-star algebra, possibly without an identity](hyp:A), the
[topology on its primitive spectrum](goal) is the finest topology making the map
from an irreducible representation class to its primitive kernel continuous. -/
noncomputable instance primitiveSpectrumTopology : TopologicalSpace (PrimitiveSpectrum A) :=
  TopologicalSpace.coinduced (primitiveKernel A) inferInstance

-- @node: weaklyContained_iff_representatives
/-- For a complex C-star algebra, possibly without an identity,
[an irreducible representation class](hyp:π), and [a set of such classes](hyp:S),
[the class is weakly contained in the set if and only if its chosen representative
is weakly contained in the chosen representatives of the set](goal). -/
lemma weaklyContained_iff_representatives (π : AlgebraDual.{u, u} A)
    (S : Set (AlgebraDual.{u, u} A)) :
    WeaklyContained π S ↔ HilbertRepresentation.WeaklyContained (Quotient.out π).1
      ((fun σ : AlgebraDual.{u, u} A ↦ (Quotient.out σ).1) '' S) := by
  have hk (q : AlgebraDual.{u, u} A) :
      (Quotient.out q).1.kernel = algebraKernel q :=
    congrArg algebraKernel (Quotient.out_eq q)
  constructor
  · intro h a ha
    rw [hk]
    apply h a
    intro σ hσ
    rw [← hk σ]
    exact ha _ ⟨σ, hσ, rfl⟩
  · intro h a ha
    rw [← hk π]
    apply h a
    rintro σ ⟨q, hq, rfl⟩
    rw [hk]
    exact ha q hq

-- @node: def:weak-containment
/-- For [a complex C-star algebra, possibly without an identity](hyp:A), the
[weak containment data](goal) collect [weak containment for Hilbert space
representations](step:1), [weak containment for irreducible representation
classes](step:2), [the topology on those classes](step:3), [the primitive spectrum
topology](step:4), and [the map assigning each class its primitive kernel](step:5). -/
noncomputable def weakContainmentData :=
  (HilbertRepresentation.WeaklyContained.{u, u} (A := A), WeaklyContained (A := A),
    (inferInstance : TopologicalSpace (AlgebraDual.{u, u} A)),
    (inferInstance : TopologicalSpace (PrimitiveSpectrum A)), primitiveKernel A)


end Papers.PedersenFellMooreRanks
