module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelHierarchy

/-!
# Borel classes of inverses on operator ranges

The inverse-class predicate is stated on the actual range with its subspace topology. At index
zero, continuous inverses have closed preimages, hence belong to the multiplicative first Borel
class exactly as in the manuscript's definition.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

namespace CountableOrdinal

/-- The zero ordinal, regarded as a countable ordinal. -/
def zero : CountableOrdinal :=
  ⟨0, by
    exact (zero_lt_one' Ordinal).trans
      (Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one)⟩

end CountableOrdinal

/-- The inverse has Borel class at most `ξ` when every closed target set has a `Π⁰_(1+ξ)`
preimage in the range, equipped with the subspace topology. The map's domain is explicitly the
subset range of `A`. -/
def InverseBorelClassLE {X Y Z : Type*} [TopologicalSpace Y]
    {A : X → Y} (g : Set.range A → Z) (ξ : CountableOrdinal)
    [TopologicalSpace Z] : Prop :=
  ∀ C : Set Z, IsClosed C →
    BorelHierarchy.IsPi (Set.range A) (1 + ξ.val) (g ⁻¹' C)

/-- A continuous inverse has Borel class at most zero in the manuscript's closed-preimage
formulation: the relevant preimages are closed, hence `Π⁰₁`. -/
theorem inverseBorelClassLE_zero_of_continuous {X Y Z : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z] {A : X → Y}
    (g : Set.range A → Z) (hg : Continuous g) :
    InverseBorelClassLE g CountableOrdinal.zero := by
  intro C hC
  have hclosed : IsClosed (g ⁻¹' C) := hC.preimage hg
  have hpi : BorelHierarchy.IsPi (Set.range A) 1 (g ⁻¹' C) :=
    (BorelHierarchy.isPi_one_iff (X := Set.range A)).2 hclosed
  simpa [InverseBorelClassLE, CountableOrdinal.zero] using hpi

end Papers.ComplexityPolishSubgroups20261115

end

/-!
Saint-Raymond's function-class convention is preimages of open sets in the
additive Borel class at the same source index. The paper's additive class 0 is
open sets, while the local hierarchy starts at `IsSigma 1`; this adapter records
that shift explicitly as `IsSigma (1 + ξ.val)`. It does not assert Corollary 42.
-/

namespace Papers.ComplexityPolishSubgroups20261115

@[expose] public section

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Source Baire class at most `ξ`, written in the local Borel hierarchy's indexing. -/
def SourceBaireClassLE (f : X → Y) (ξ : CountableOrdinal) : Prop :=
  ∀ U : Set Y, IsOpen U →
    BorelHierarchy.IsSigma X (1 + ξ.val) (f ⁻¹' U)

/-- The Baire-class preimage convention is exactly the open-preimage `Σ` predicate. -/
theorem sourceBaireClassLE_iff_exactSigma (f : X → Y)
    (ξ : CountableOrdinal) :
    SourceBaireClassLE f ξ ↔
      ∀ U : Set Y, IsOpen U →
        BorelHierarchy.IsSigma X (1 + ξ.val) (f ⁻¹' U) := Iff.rfl

/-- On the actual range subtype, this source convention is equivalent to the
manuscript's closed-preimage inverse-class predicate. -/
theorem sourceBaireClassLE_range_iff_inverseBorelClassLE
    {E F : Type*} [TopologicalSpace F] (A : E → F)
    (f : Set.range A → ℝ) (ξ : CountableOrdinal) :
    SourceBaireClassLE f ξ ↔ InverseBorelClassLE (A := A) f ξ := by
  constructor
  · intro hb C hC
    have hs := hb Cᶜ hC.isOpen_compl
    change BorelHierarchy.IsSigma (Set.range A) (1 + ξ.val)
      ((f ⁻¹' C)ᶜ)
    simpa only [Set.preimage_compl] using hs
  · intro hi U hU
    have hp := hi Uᶜ hU.isClosed_compl
    simpa [BorelHierarchy.IsPi, Set.preimage_compl] using hp

#check SourceBaireClassLE
#check sourceBaireClassLE_iff_exactSigma
#check sourceBaireClassLE_range_iff_inverseBorelClassLE
#print axioms sourceBaireClassLE_range_iff_inverseBorelClassLE

end

end Papers.ComplexityPolishSubgroups20261115

