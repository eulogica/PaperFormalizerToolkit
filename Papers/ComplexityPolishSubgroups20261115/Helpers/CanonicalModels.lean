module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorRanges
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeBeforeFrechet
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelOperations

/-!
# Canonical-model source bridges

The local source hierarchy is used directly for the published L_ξ:
sourceFormPullbackImage u (sourceLinearClassHierarchy u ξ). The source package below
binds one Theorem 31 model family jointly to the Theorem 36 and successor part of
Theorem 38. Theorem 36 and Theorem 38 outputs are never assumed for an arbitrary
`SaintRaymondModel31` value. The identification of the completion of range A with the
closure of range A in the target, and the transfer from this source L_ξ to the
manuscript's derived subspace, remain separate local proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.CanonicalModels

universe u

section RangeRestrict

variable {E F : Type u}
variable [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
variable [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]

/-- The operator into its actual range is surjective by construction and injective whenever
the original operator is injective. It is the continuous linear bijection needed for the
Saint-Raymond setup with V = range A. -/
theorem rangeRestrict_bijective_of_injective
    (A : E →L[ℝ] F) (hA : Function.Injective A) :
    Function.Bijective A.rangeRestrict := by
  constructor
  · intro x y hxy
    apply hA
    exact congrArg Subtype.val hxy
  · exact LinearMap.surjective_rangeRestrict A.toLinearMap

end RangeRestrict

section Baire

/-- The open-preimage Baire-class convention and the closed-preimage inverse-class convention
are equivalent on the actual range for any topological codomain. This extends the real-valued
instance to the arbitrary N_xi codomain in Saint-Raymond's Theorem 36. -/
theorem sourceBaireClassLE_range_iff_inverseBorelClassLE
    {E F Z : Type u} [TopologicalSpace F] [TopologicalSpace Z]
    (A : E → F) (f : Set.range A → Z) (ξ : CountableOrdinal) :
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

end Baire

/-- A bundled separable Frechet real vector space for the ordinal-indexed source family.
The single FrechetSpace field supplies the compatible additive uniformity, continuous scalar
action, completeness, metrizability, and local convexity; the topology is recorded explicitly
because continuous linear maps use it. Metrizability supplies the Hausdorff separation required
of Saint-Raymond's Frechet models via the pinned Mathlib implication from
`TopologicalSpace.MetrizableSpace` to `T2Space`. The bundle and every paper space in this file
are universe-polymorphic over a common universe `u`; the manuscript's usual realization is
obtained at `u = 0`. -/
structure SeparableFrechetSpace where
  Carrier : Type u
  [instAddCommGroup : AddCommGroup Carrier]
  [instModule : Module ℝ Carrier]
  [instUniformSpace : UniformSpace Carrier]
  [instTopologicalSpace : TopologicalSpace Carrier]
  [instFrechetSpace : BanachTree.FrechetSpace Carrier]
  [instSeparableSpace : TopologicalSpace.SeparableSpace Carrier]
  topology_eq_uniform : instTopologicalSpace = instUniformSpace.toTopologicalSpace

attribute [local instance]
  SeparableFrechetSpace.instAddCommGroup
  SeparableFrechetSpace.instModule
  SeparableFrechetSpace.instUniformSpace
  SeparableFrechetSpace.instTopologicalSpace
  SeparableFrechetSpace.instFrechetSpace
  SeparableFrechetSpace.instSeparableSpace

/-- Continuous linear maps with bundled Frechet source and target structures installed locally. -/
abbrev ModelCLM (X Y : SeparableFrechetSpace.{u}) : Type u :=
  letI : AddCommGroup X.Carrier := X.instAddCommGroup
  letI : Module ℝ X.Carrier := X.instModule
  letI : UniformSpace X.Carrier := X.instUniformSpace
  letI : TopologicalSpace X.Carrier := X.instTopologicalSpace
  letI : BanachTree.FrechetSpace X.Carrier := X.instFrechetSpace
  letI : AddCommGroup Y.Carrier := Y.instAddCommGroup
  letI : Module ℝ Y.Carrier := Y.instModule
  letI : UniformSpace Y.Carrier := Y.instUniformSpace
  letI : TopologicalSpace Y.Carrier := Y.instTopologicalSpace
  letI : BanachTree.FrechetSpace Y.Carrier := Y.instFrechetSpace
  X.Carrier →L[ℝ] Y.Carrier

/-- Continuous linear equivalences whose source is one of the bundled models. -/
abbrev ModelLinearEquiv (X : SeparableFrechetSpace.{u}) {Y : Type u} [AddCommGroup Y]
    [Module ℝ Y] [UniformSpace Y] : Type u :=
  letI : AddCommGroup X.Carrier := X.instAddCommGroup
  letI : Module ℝ X.Carrier := X.instModule
  letI : UniformSpace X.Carrier := X.instUniformSpace
  letI : TopologicalSpace X.Carrier := X.instTopologicalSpace
  letI : BanachTree.FrechetSpace X.Carrier := X.instFrechetSpace
  X.Carrier ≃L[ℝ] Y

/-- Completion of a locally convex topological additive group, using its canonical group
uniformity. This uniformity induces the given topology, so it introduces no extra source datum. -/
abbrev ModelCompletion {V : Type u} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] : Type u :=
  letI : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace V
  letI : IsUniformAddGroup V := isUniformAddGroup_of_addCommGroup
  letI : UniformContinuousConstSMul ℝ V :=
    uniformContinuousConstSMul_of_continuousConstSMul ℝ V
  UniformSpace.Completion V

/-- The canonical map from a locally convex topological additive group to its uniform completion. -/
def modelCompletionCoee {V : Type u} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    (x : V) : ModelCompletion (V := V) := by
  letI : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace V
  letI : IsUniformAddGroup V := isUniformAddGroup_of_addCommGroup
  letI : UniformContinuousConstSMul ℝ V :=
    uniformContinuousConstSMul_of_continuousConstSMul ℝ V
  exact (x : UniformSpace.Completion V)

/-- A bundled model is continuously linearly equivalent to the completion of the given locally
convex topological additive group, with the canonical group uniformity installed locally. -/
abbrev ModelCompletionEquiv {V : Type u} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    (X : SeparableFrechetSpace.{u}) : Type u :=
  letI : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace V
  letI : IsUniformAddGroup V := isUniformAddGroup_of_addCommGroup
  letI : UniformContinuousConstSMul ℝ V :=
    uniformContinuousConstSMul_of_continuousConstSMul ℝ V
  ModelLinearEquiv X (Y := UniformSpace.Completion V)

/-- Continuous linear maps from the fixed Banach domain into a bundled Frechet model. -/
abbrev DomainToModelCLM {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : SeparableFrechetSpace.{u}) : Type u :=
  letI : AddCommGroup Y.Carrier := Y.instAddCommGroup
  letI : Module ℝ Y.Carrier := Y.instModule
  letI : UniformSpace Y.Carrier := Y.instUniformSpace
  letI : TopologicalSpace Y.Carrier := Y.instTopologicalSpace
  letI : BanachTree.FrechetSpace Y.Carrier := Y.instFrechetSpace
  E →L[ℝ] Y.Carrier

/-- Dense range into a bundled model, with its recorded topology installed locally. -/
def ModelDenseRange {E : Type u} [TopologicalSpace E] (Y : SeparableFrechetSpace.{u}) (f : E → Y.Carrier) : Prop := by
  letI : TopologicalSpace Y.Carrier := Y.instTopologicalSpace
  exact DenseRange f

/-- The continuous dual of a bundled model, with its recorded locally convex structure installed. -/
abbrev ModelStrongDual (X : SeparableFrechetSpace.{u}) : Type u :=
  letI : AddCommGroup X.Carrier := X.instAddCommGroup
  letI : Module ℝ X.Carrier := X.instModule
  letI : UniformSpace X.Carrier := X.instUniformSpace
  letI : TopologicalSpace X.Carrier := X.instTopologicalSpace
  letI : BanachTree.FrechetSpace X.Carrier := X.instFrechetSpace
  X.Carrier →L[ℝ] ℝ

/-- The transpose range of a continuous map from the fixed Banach domain, expressed by
pointwise composition and weakification of continuous linear functionals. -/
def ModelTransposeRange {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : SeparableFrechetSpace.{u}) (r : DomainToModelCLM (E := E) X) : Set (WeakDual ℝ E) :=
  {φ | ∃ ψ : ModelStrongDual X, ∀ x, ψ (r x) = WeakDual.toStrongDual φ x}

/-- The exact source linear class L_ξ from Definition 12, pulled back to the Banach domain. -/
def saintRaymondL {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    (u : E →L[ℝ] V) (ξ : CountableOrdinal) : Set (WeakDual ℝ E) :=
  WeakStarDerivative.sourceFormPullbackImage u
    (WeakStarDerivative.sourceLinearClassHierarchy u ξ)

section OperatorModelBridge

variable {E F : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [BanachTree.FrechetSpace E]
  [TopologicalSpace.SeparableSpace E]
variable [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [BanachTree.FrechetSpace F] [PolynormableSpace ℝ F]

/-- The published source class pulled back from the actual range is the manuscript's
adjoint-derived hierarchy, with the same ordinal index. This is a local bridge: it uses the
checked Definition 12 recurrence, its pullback-image theorem, and extension of forms on
`range A`; it assumes no Saint-Raymond model conclusion. -/
theorem saintRaymondL_eq_adjointDerived (A : E →L[ℝ] F) (ξ : CountableOrdinal) :
    saintRaymondL A.rangeRestrict ξ =
      WeakStarDerivative.transfinite (E := E) (WeakStarDerivative.adjointImage A) ξ := by
  change
    WeakStarDerivative.sourceFormPullbackImage A.rangeRestrict
      (WeakStarDerivative.sourceLinearClassHierarchy A.rangeRestrict ξ) = _
  have hsurj : Function.Surjective A.rangeRestrict :=
    LinearMap.surjective_rangeRestrict A.toLinearMap
  calc
    _ = WeakStarDerivative.sourceStyleTransfinite (E := E)
        (WeakStarDerivative.sourceContinuousDualPullback A.rangeRestrict) ξ :=
      WeakStarDerivative.sourceLinearClassHierarchy_pullbackImage_eq
        A.rangeRestrict hsurj ξ
    _ = WeakStarDerivative.transfinite (E := E)
        (WeakStarDerivative.sourceContinuousDualPullback A.rangeRestrict) ξ :=
      WeakStarDerivative.sourceStyleTransfinite_eq_transfinite
        (WeakStarDerivative.sourceContinuousDualPullback A.rangeRestrict) ξ
    _ = WeakStarDerivative.transfinite (E := E)
        (WeakStarDerivative.rangeContinuousDualPullback A) ξ := by
      rfl
    _ = WeakStarDerivative.transfinite (E := E)
        (WeakStarDerivative.adjointImage A) ξ := by
      rw [WeakStarDerivative.rangeContinuousDualPullback_eq_adjointImage A]

end OperatorModelBridge
section SourceModel31

variable {E V : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace.SeparableSpace E] [BanachTree.FrechetSpace E]
variable [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  [TopologicalSpace.MetrizableSpace V] [LocallyConvexSpace ℝ V]

/-- The family data in Saint-Raymond's Theorem 31 for a continuous linear bijection
u : E → V, with the published L_ξ represented by the local Definition 12 recurrence.
This structure deliberately contains no transport to derivedSubspace or to a closed range.
The paper states transition maps for strict α < β; the `≤` indexing here is their identity
extension on the diagonal, and `v_refl` below verifies that normalization from injectivity and
coherence. -/
structure SaintRaymondModel31
    (u : E →L[ℝ] V) (hu : Function.Bijective u) where
  N : CountableOrdinal → SeparableFrechetSpace.{u}
  r : ∀ ξ, DomainToModelCLM (E := E) (N ξ)
  r_injective : ∀ ξ, Function.Injective (r ξ)
  r_dense : ∀ ξ, ModelDenseRange (E := E) (N ξ) (r ξ)
  v : ∀ α β, α ≤ β → ModelCLM (N β) (N α)
  v_injective : ∀ α β (hαβ : α ≤ β), Function.Injective (v α β hαβ)
  v_comp : ∀ α β γ (hαβ : α ≤ β) (hβγ : β ≤ γ) (hαγ : α ≤ γ)
    (x : (N γ).Carrier),
      v α β hαβ (v β γ hβγ x) = v α γ hαγ x
  v_r : ∀ α β (hαβ : α ≤ β) (x : E),
      v α β hαβ (r β x) = r α x
  n0_equiv : ModelCompletionEquiv (V := V) (N CountableOrdinal.zero)
  n0_r : ∀ x : E,
      n0_equiv (r CountableOrdinal.zero x) = modelCompletionCoee (u x)
  transpose_range : ∀ ξ,
      ModelTransposeRange (E := E) (N ξ) (r ξ) = saintRaymondL u ξ

/-- The diagonal transition is the identity. This is the canonical totalization of the source's
strictly indexed transition maps; it follows from the source-interface injectivity and coherence
fields. -/
theorem SaintRaymondModel31.v_refl {E V : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] [BanachTree.FrechetSpace E]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [TopologicalSpace.MetrizableSpace V] [LocallyConvexSpace ℝ V]
    (u : E →L[ℝ] V) (hu : Function.Bijective u)
    (M : SaintRaymondModel31 u hu) (ξ : CountableOrdinal) (x : (M.N ξ).Carrier) :
    M.v ξ ξ (le_rfl) x = x := by
  apply M.v_injective ξ ξ le_rfl
  exact M.v_comp ξ ξ ξ le_rfl le_rfl le_rfl x

end SourceModel31
section SourceTheoremExtensions

/-- The inverse on the actual range of a map, represented by classical choice. Injectivity makes
this the unique inverse of the map onto its range. -/
noncomputable def modelRangeInverse {X Y : Type u} (f : X → Y) : Set.range f → X :=
  fun y => Classical.choose y.property

theorem modelRangeInverse_leftInverse {X Y : Type u} (f : X → Y)
    (hf : Function.Injective f) (x : X) :
    modelRangeInverse f ⟨f x, ⟨x, rfl⟩⟩ = x := by
  apply hf
  exact Classical.choose_spec (show ∃ z, f z = f x from ⟨x, rfl⟩)

/-- The Baire-class bound for the inverse on the actual range, with the topologies of the
bundled source and target models installed. -/
def ModelInverseBaireClassLE (X Y : SeparableFrechetSpace.{u})
    (f : X.Carrier → Y.Carrier) (ξ : CountableOrdinal) : Prop := by
  letI : TopologicalSpace X.Carrier := X.instTopologicalSpace
  letI : TopologicalSpace Y.Carrier := Y.instTopologicalSpace
  exact Papers.ComplexityPolishSubgroups20261115.SourceBaireClassLE
    (modelRangeInverse f) ξ

/-- The chosen inverse is a right inverse on every point of the actual range. -/
theorem modelRangeInverse_apply_spec {X Y : Type u} (f : X → Y)
    (y : Set.range f) :
    f (modelRangeInverse f y) = y.1 :=
  Classical.choose_spec y.property

/-- For an injective map, the chosen inverse is the unique two-sided inverse on its actual range. -/
theorem modelRangeInverse_unique {X Y : Type u} (f : X → Y)
    (hf : Function.Injective f) (g : Set.range f → X)
    (hg : ∀ y, f (g y) = y.1) :
    g = modelRangeInverse f := by
  funext y
  apply hf
  calc
    f (g y) = y.1 := hg y
    _ = f (modelRangeInverse f y) :=
      (modelRangeInverse_apply_spec f y).symm

/-- The manuscript's closed-preimage formulation of the inverse Borel class, with the
topologies of the bundled model and target installed. -/
def ModelInverseBorelClassLE (X Y : SeparableFrechetSpace.{u})
    (f : X.Carrier → Y.Carrier) (ξ : CountableOrdinal) : Prop := by
  letI : TopologicalSpace X.Carrier := X.instTopologicalSpace
  letI : TopologicalSpace Y.Carrier := Y.instTopologicalSpace
  exact InverseBorelClassLE (A := f) (modelRangeInverse f) ξ

/-- Saint-Raymond's open-preimage Baire convention and the manuscript's closed-preimage
inverse-class convention agree for every topological codomain. This reuses the generic
actual-range bridge and does not specialize the target model to the reals. -/
theorem ModelInverseBaireClassLE_iff_inverseBorelClassLE
    (X Y : SeparableFrechetSpace.{u}) (f : X.Carrier → Y.Carrier)
    (ξ : CountableOrdinal) :
    ModelInverseBaireClassLE X Y f ξ ↔ ModelInverseBorelClassLE X Y f ξ := by
  letI : TopologicalSpace X.Carrier := X.instTopologicalSpace
  letI : TopologicalSpace Y.Carrier := Y.instTopologicalSpace
  change Papers.ComplexityPolishSubgroups20261115.SourceBaireClassLE
      (modelRangeInverse f) ξ ↔
    InverseBorelClassLE (A := f) (modelRangeInverse f) ξ
  exact sourceBaireClassLE_range_iff_inverseBorelClassLE
    f (modelRangeInverse f) ξ
/-- A Banach presentation of a bundled Frechet model: a complete real normed space linearly
homeomorphic to the model with its specified topology. -/
structure ModelBanachPresentation (X : SeparableFrechetSpace.{u}) where
  Carrier : Type u
  [instNormedAddCommGroup : NormedAddCommGroup Carrier]
  [instNormedSpace : NormedSpace ℝ Carrier]
  [instCompleteSpace : CompleteSpace Carrier]
  linearEquiv : ModelLinearEquiv X (Y := Carrier)

/-- One jointly specified Saint-Raymond witness for the Banach-domain application. It fixes a
single family from Theorem 31 and states the Theorem 36 and Theorem 38 outputs for that exact
family. In particular, this is not a universally quantified Theorem 36/38 assertion over every
bundle satisfying the bare Theorem 31 fields. The proposed source-existence signature is
`Nonempty (SaintRaymondSourcePackage u hu)`; this file does not assume that proposition.

The published common setup permits any separable Frechet model E; this package specializes it
to the paper's separable Banach domain. Theorem 38's first conclusion is recorded as an exact
projection: every successor model is Banach when E is Banach. The same Theorem 38 also has a
limit-ordinal stabilization conclusion; the manuscript's Proposition `Proposition:Banachable-limit` proves
the corresponding statement locally, so this package does not import that second clause. -/
structure SaintRaymondSourcePackage {E V : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] [BanachTree.FrechetSpace E]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [TopologicalSpace.MetrizableSpace V] [LocallyConvexSpace ℝ V]
    (u : E →L[ℝ] V) (hu : Function.Bijective u) where
  model31 : SaintRaymondModel31 u hu
  model36 : ∀ ξ : CountableOrdinal,
    ModelInverseBaireClassLE (model31.N ξ) (model31.N CountableOrdinal.zero)
      (fun x => model31.v CountableOrdinal.zero ξ (show (0 : Ordinal.{0}) ≤ ξ.val from zero_le) x) ξ
  model38_successor_banach : ∀ ξ,
    Nonempty (ModelBanachPresentation (model31.N (CountableOrdinal.succ ξ)))

/-- The joint package's Theorem 36 field, translated from Saint-Raymond's degree convention to
the manuscript's closed-preimage inverse-class convention on the same actual range. -/
theorem SaintRaymondSourcePackage.model36_inverseBorelClassLE {E V : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] [BanachTree.FrechetSpace E]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [TopologicalSpace.MetrizableSpace V] [LocallyConvexSpace ℝ V]
    (u : E →L[ℝ] V) (hu : Function.Bijective u)
    (M : SaintRaymondSourcePackage u hu) (ξ : CountableOrdinal) :
    ModelInverseBorelClassLE (M.model31.N ξ) (M.model31.N CountableOrdinal.zero)
      (fun x => M.model31.v CountableOrdinal.zero ξ (show (0 : Ordinal.{0}) ≤ ξ.val from zero_le) x) ξ :=
  (ModelInverseBaireClassLE_iff_inverseBorelClassLE
    (M.model31.N ξ) (M.model31.N CountableOrdinal.zero)
    (fun x => M.model31.v CountableOrdinal.zero ξ (show (0 : Ordinal.{0}) ≤ ξ.val from zero_le) x) ξ).mp
    (M.model36 ξ)

end SourceTheoremExtensions


section ModelDerivedBridge

variable {E F : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [BanachTree.FrechetSpace E]
  [TopologicalSpace.SeparableSpace E]
variable [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [BanachTree.FrechetSpace F] [PolynormableSpace ℝ F]

/-- Conditional on the exact Theorem 31 package, its transpose-range conclusion is the
manuscript's derived-subspace stage. The model family itself is not assumed globally: `M` is an
explicit parameter until the published-source interface is registered and checked. -/
theorem SaintRaymondModel31.transpose_range_eq_adjointDerived
    (A : E →L[ℝ] F) (hA : Function.Injective A)
    (M : SaintRaymondModel31 A.rangeRestrict
      (rangeRestrict_bijective_of_injective A hA)) (ξ : CountableOrdinal) :
    ModelTransposeRange (E := E) (M.N ξ) (M.r ξ) =
      WeakStarDerivative.transfinite (E := E) (WeakStarDerivative.adjointImage A) ξ := by
  calc
    ModelTransposeRange (E := E) (M.N ξ) (M.r ξ) = saintRaymondL A.rangeRestrict ξ :=
      M.transpose_range ξ
    _ = WeakStarDerivative.transfinite (E := E)
        (WeakStarDerivative.adjointImage A) ξ :=
      saintRaymondL_eq_adjointDerived A ξ

end ModelDerivedBridge

section CompletionRangeBridge

variable {E F : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [AddCommGroup F] [Module ℝ F] [UniformSpace F] [BanachTree.FrechetSpace F]

/-- The equivalence type from the canonical group completion of a space to a uniform space.
Here the group uniformity and the induced vector structure on the completion are definitional. -/
abbrev ModelCompletionTo {V Z : Type u} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [AddCommGroup Z] [Module ℝ Z] [UniformSpace Z] : Type u :=
  letI : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace V
  letI : IsUniformAddGroup V := isUniformAddGroup_of_addCommGroup
  letI : UniformContinuousConstSMul ℝ V :=
    uniformContinuousConstSMul_of_continuousConstSMul ℝ V
  UniformSpace.Completion V ≃L[ℝ] Z

/-- The canonical group completion of a subspace of a Fréchet space is its closure, through
a continuous linear equivalence extending the actual subspace inclusion. -/
theorem modelCompletion_closure (S : Submodule ℝ F) :
    ∃ e : ModelCompletionTo (V := S) (Z := S.topologicalClosure),
      ∀ x : S, e (modelCompletionCoee x) = rangeIntoClosure S x := by
  let T := S.topologicalClosure
  let j : S →L[ℝ] T := rangeIntoClosure S
  have hjTop : Topology.IsInducing j := by
    change Topology.IsInducing (Set.inclusion (Submodule.le_topologicalClosure S))
    exact (isUniformEmbedding_set_inclusion (Submodule.le_topologicalClosure S)).isEmbedding.isInducing
  letI : UniformSpace S := IsTopologicalAddGroup.rightUniformSpace S
  letI : IsUniformAddGroup S := isUniformAddGroup_of_addCommGroup
  letI : UniformContinuousConstSMul ℝ S :=
    uniformContinuousConstSMul_of_continuousConstSMul ℝ S
  let : IsUniformAddGroup T := IsUniformAddGroup.comap T.toAddSubgroup.subtype
  let : CompleteSpace T := S.isClosed_topologicalClosure.completeSpace_coe
  let : UniformContinuousConstSMul ℝ T :=
    uniformContinuousConstSMul_of_continuousConstSMul ℝ T
  have hjUniform : IsUniformInducing j :=
    AddMonoidHom.isUniformInducing_of_isInducing (f := j.toAddMonoidHom) hjTop
  let pkg : AbstractCompletion S :=
    { space := T
      coe := j
      uniformStruct := inferInstance
      complete := inferInstance
      separation := inferInstance
      isUniformInducing := hjUniform
      dense := rangeIntoClosure_denseRange S }
  let cPkg := UniformSpace.Completion.cPkg (α := S)
  let ce : UniformSpace.Completion S ≃ᵤ T := cPkg.compareEquiv pkg
  let f : UniformSpace.Completion S →L[ℝ] T := j.fromCompletion
  have hf (x : S) : f (x : UniformSpace.Completion S) = j x :=
    ContinuousLinearMap.fromCompletion_apply_coe _ _
  have hfun : (f : UniformSpace.Completion S → T) = ce := by
    apply cPkg.funext f.continuous ce.uniformContinuous_toFun.continuous
    intro x
    exact (hf x).trans (cPkg.compare_coe pkg x).symm
  have hbij : Function.Bijective f := by
    rw [hfun]
    exact ce.bijective
  let lin : UniformSpace.Completion S ≃ₗ[ℝ] T :=
    LinearEquiv.ofBijective f.toLinearMap hbij
  have hsymm : (lin.symm : T → UniformSpace.Completion S) = ce.symm := by
    funext y
    apply hbij.1
    calc
      f (lin.symm y) = y := lin.apply_symm_apply y
      _ = ce (ce.symm y) := (ce.apply_symm_apply y).symm
      _ = f (ce.symm y) := by rw [← hfun]
  have hhomeo : IsHomeomorph lin := by
    rw [LinearEquiv.isHomeomorph_iff]
    constructor
    · exact f.continuous
    · rw [hsymm]
      exact ce.uniformContinuous_invFun.continuous
  exact ⟨ContinuousLinearEquiv.ofIsHomeomorph lin hhomeo, hf⟩

/-- The source's completion of the operator range is identified with the closed range. -/
noncomputable def completionRangeClosureEquiv (A : E →L[ℝ] F) :
    ModelCompletionTo (V := LinearMap.range A.toLinearMap) (Z := zeroIndexModelSpace A) :=
  (modelCompletion_closure (LinearMap.range A.toLinearMap)).choose

/-- The equivalence sends the completion image of each range point to that same point
inside the closed range. -/
@[simp] theorem completionRangeClosureEquiv_apply_coe (A : E →L[ℝ] F)
    (x : LinearMap.range A.toLinearMap) :
    completionRangeClosureEquiv A (modelCompletionCoee x) =
      rangeIntoClosure (LinearMap.range A.toLinearMap) x :=
  (modelCompletion_closure (LinearMap.range A.toLinearMap)).choose_spec x

end CompletionRangeBridge

section ModelToClosurePointwise

theorem canonicalZero_le (ξ : CountableOrdinal) : CountableOrdinal.zero ≤ ξ := by
  change (0 : Ordinal.{0}) ≤ ξ.val
  exact zero_le

variable {E F : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [BanachTree.FrechetSpace E]
  [TopologicalSpace.SeparableSpace E]
variable [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [BanachTree.FrechetSpace F] [PolynormableSpace ℝ F]

/-- The transported transition followed by the dense map agrees pointwise with the original
operator into its closed range. -/
theorem SaintRaymondModel31.toClosedRange_v_r
    (A : E →L[ℝ] F) (hA : Function.Injective A)
    (M : SaintRaymondModel31 A.rangeRestrict (rangeRestrict_bijective_of_injective A hA))
    (ξ : CountableOrdinal) (x : E) :
    completionRangeClosureEquiv A
      (M.n0_equiv (M.v CountableOrdinal.zero ξ (canonicalZero_le ξ)
        (M.r ξ x))) = zeroIndexR A x := by
  calc
    _ = completionRangeClosureEquiv A (M.n0_equiv (M.r CountableOrdinal.zero x)) :=
      congrArg (fun y : (M.N CountableOrdinal.zero).Carrier =>
        completionRangeClosureEquiv A (M.n0_equiv y))
        (M.v_r CountableOrdinal.zero ξ (canonicalZero_le ξ) x)
    _ = completionRangeClosureEquiv A (modelCompletionCoee (A.rangeRestrict x)) :=
      congrArg (completionRangeClosureEquiv A) (M.n0_r x)
    _ = zeroIndexR A x :=
      completionRangeClosureEquiv_apply_coe A (A.rangeRestrict x)

/-- The same expression, included into the ambient space, equals the original operator. -/
theorem SaintRaymondModel31.toAmbient_v_r
    (A : E →L[ℝ] F) (hA : Function.Injective A)
    (M : SaintRaymondModel31 A.rangeRestrict (rangeRestrict_bijective_of_injective A hA))
    (ξ : CountableOrdinal) (x : E) :
    zeroIndexV A (completionRangeClosureEquiv A
      (M.n0_equiv (M.v CountableOrdinal.zero ξ (canonicalZero_le ξ)
        (M.r ξ x)))) = A x := by
  rw [M.toClosedRange_v_r A hA ξ x]
  exact DFunLike.congr_fun (zeroIndex_factorization A) x

end ModelToClosurePointwise

section ModelToAmbient

variable {E F : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace.SeparableSpace E] [BanachTree.FrechetSpace E]
variable [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [BanachTree.FrechetSpace F] [TopologicalSpace.SeparableSpace F]
  [PolynormableSpace ℝ F]

local instance operatorRangeMetrizableSpace (A : E →L[ℝ] F) :
    TopologicalSpace.MetrizableSpace (LinearMap.range A.toLinearMap) :=
  TopologicalSpace.MetrizableSpace.subtype (LinearMap.range A.toLinearMap : Set F)

/-- The Saint-Raymond package for the actual bijection `A : E → range A`. The target of the
published construction is the operator range itself, not the whole ambient space. -/
abbrev OperatorSaintRaymondPackage (A : E →L[ℝ] F) (hA : Function.Injective A) :=
  SaintRaymondSourcePackage A.rangeRestrict (rangeRestrict_bijective_of_injective A hA)

/-- Continuous linear maps from a bundled model into the closed range model of `A`. -/
abbrev ModelToClosureCLM (X : SeparableFrechetSpace.{u}) (A : E →L[ℝ] F) : Type u :=
  letI : AddCommGroup X.Carrier := X.instAddCommGroup
  letI : Module ℝ X.Carrier := X.instModule
  letI : UniformSpace X.Carrier := X.instUniformSpace
  letI : TopologicalSpace X.Carrier := X.instTopologicalSpace
  letI : BanachTree.FrechetSpace X.Carrier := X.instFrechetSpace
  X.Carrier →L[ℝ] zeroIndexModelSpace A

/-- Continuous linear maps from a bundled model to the manuscript's ambient target. -/
abbrev ModelToAmbientCLM (X : SeparableFrechetSpace.{u}) (F : Type u)
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] : Type u :=
  letI : AddCommGroup X.Carrier := X.instAddCommGroup
  letI : Module ℝ X.Carrier := X.instModule
  letI : UniformSpace X.Carrier := X.instUniformSpace
  letI : TopologicalSpace X.Carrier := X.instTopologicalSpace
  letI : BanachTree.FrechetSpace X.Carrier := X.instFrechetSpace
  X.Carrier →L[ℝ] F

/-- The completion equivalence identifies the source's zero model with the closed range of `A`. -/
noncomputable def operatorModelZeroEquiv (A : E →L[ℝ] F) (hA : Function.Injective A)
    (M : OperatorSaintRaymondPackage A hA) :
    ModelLinearEquiv (M.model31.N CountableOrdinal.zero)
      (Y := zeroIndexModelSpace A) := by
  let S := LinearMap.range A.toLinearMap
  letI : UniformSpace S := IsTopologicalAddGroup.rightUniformSpace S
  letI : IsUniformAddGroup S := isUniformAddGroup_of_addCommGroup
  letI : UniformContinuousConstSMul ℝ S :=
    uniformContinuousConstSMul_of_continuousConstSMul ℝ S
  exact M.model31.n0_equiv.trans (completionRangeClosureEquiv A)

/-- Transport `v₀ξ` through the source's `N₀ ≃ Completion(range A)` and then to
`closure(range A)`. -/
noncomputable def operatorModelToClosure (A : E →L[ℝ] F)
    (hA : Function.Injective A) (M : OperatorSaintRaymondPackage A hA)
    (ξ : CountableOrdinal) : ModelToClosureCLM (M.model31.N ξ) A :=
  (operatorModelZeroEquiv A hA M).toContinuousLinearMap.comp
    (M.model31.v CountableOrdinal.zero ξ (canonicalZero_le ξ))

/-- Compose the transported model map with the closed-subspace inclusion into `F`. -/
noncomputable def operatorModelToAmbient (A : E →L[ℝ] F)
    (hA : Function.Injective A) (M : OperatorSaintRaymondPackage A hA)
    (ξ : CountableOrdinal) : ModelToAmbientCLM (M.model31.N ξ) F :=
  (zeroIndexV A).comp
    (operatorModelToClosure A hA M ξ)

/-- Factorization of `A` through every source model, with the exact continuous-linear maps. -/
theorem operatorModelToClosure_comp_r (A : E →L[ℝ] F)
    (hA : Function.Injective A) (M : OperatorSaintRaymondPackage A hA)
    (ξ : CountableOrdinal) :
    (operatorModelToClosure A hA M ξ).comp (M.model31.r ξ) =
      zeroIndexR A := by
  apply ContinuousLinearMap.ext
  intro x
  simpa only [ContinuousLinearMap.comp_apply, operatorModelToClosure,
    ContinuousLinearEquiv.coe_coe, operatorModelZeroEquiv, ContinuousLinearEquiv.trans_apply]
    using M.model31.toClosedRange_v_r A hA ξ x

/-- The local map from each source model to the closed range has dense range. Its range contains
`A(E)` by factorization, and `A(E)` is dense in `closure(range A)`. -/
theorem operatorModelToClosure_denseRange (A : E →L[ℝ] F)
    (hA : Function.Injective A) (M : OperatorSaintRaymondPackage A hA)
    (ξ : CountableOrdinal) :
    DenseRange (operatorModelToClosure A hA M ξ) := by
  change Dense (Set.range (operatorModelToClosure A hA M ξ))
  apply Dense.mono ?_ (zeroIndexR_denseRange A)
  rintro y ⟨x, rfl⟩
  refine ⟨M.model31.r ξ x, ?_⟩
  simpa only [ContinuousLinearMap.comp_apply] using
    congrArg (fun f : E →L[ℝ]
      zeroIndexModelSpace A => f x)
      (operatorModelToClosure_comp_r A hA M ξ)

/-- The map from each source model into the manuscript target factors `A` through `rξ`. -/
theorem operatorModelToAmbient_comp_r (A : E →L[ℝ] F)
    (hA : Function.Injective A) (M : OperatorSaintRaymondPackage A hA)
    (ξ : CountableOrdinal) :
    (operatorModelToAmbient A hA M ξ).comp (M.model31.r ξ) = A := by
  calc
    (operatorModelToAmbient A hA M ξ).comp (M.model31.r ξ) =
        (zeroIndexV A).comp
          ((operatorModelToClosure A hA M ξ).comp (M.model31.r ξ)) := by
      simp [operatorModelToAmbient, ContinuousLinearMap.comp_assoc]
    _ = (zeroIndexV A).comp
        (zeroIndexR A) := by
      rw [operatorModelToClosure_comp_r A hA M ξ]
    _ = A := zeroIndex_factorization A

/-- Pointwise form of the operator factorization. -/
theorem operatorModelToAmbient_factorization_apply (A : E →L[ℝ] F)
    (hA : Function.Injective A) (M : OperatorSaintRaymondPackage A hA)
    (ξ : CountableOrdinal) (x : E) :
    operatorModelToAmbient A hA M ξ (M.model31.r ξ x) = A x := by
  have h := congrArg (fun f : E →L[ℝ] F => f x)
    (operatorModelToAmbient_comp_r A hA M ξ)
  simpa only [ContinuousLinearMap.comp_apply] using h

/-- Each model map into the closed range remains injective, by injectivity of `v₀ξ` and the two
completion equivalences. -/
theorem operatorModelToClosure_injective (A : E →L[ℝ] F)
    (hA : Function.Injective A) (M : OperatorSaintRaymondPackage A hA)
    (ξ : CountableOrdinal) :
    Function.Injective (operatorModelToClosure A hA M ξ) := by
  intro x y h
  apply M.model31.v_injective CountableOrdinal.zero ξ (canonicalZero_le ξ)
  apply (operatorModelZeroEquiv A hA M).injective
  simpa only [operatorModelToClosure, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe] using h

/-- The ambient canonical map is injective as well, since `zeroIndexV` is the subtype inclusion. -/
theorem operatorModelToAmbient_injective (A : E →L[ℝ] F)
    (hA : Function.Injective A) (M : OperatorSaintRaymondPackage A hA)
    (ξ : CountableOrdinal) :
    Function.Injective (operatorModelToAmbient A hA M ξ) := by
  intro x y h
  apply operatorModelToClosure_injective A hA M ξ
  apply zeroIndexV_injective A
  change zeroIndexV A (operatorModelToClosure A hA M ξ x) =
    zeroIndexV A (operatorModelToClosure A hA M ξ y) at h
  exact h

/-- The source dual-range equality is the manuscript's adjoint-derived hierarchy for `A`, with
the same ordinal index. This is the local Lξ/derived-subspace transport. -/
theorem operatorModelTransposeRange_eq_adjointDerived (A : E →L[ℝ] F)
    (hA : Function.Injective A) (M : OperatorSaintRaymondPackage A hA)
    (ξ : CountableOrdinal) :
    ModelTransposeRange (E := E) (M.model31.N ξ) (M.model31.r ξ) =
      WeakStarDerivative.transfinite (E := E)
        (WeakStarDerivative.adjointImage A) ξ :=
  SaintRaymondModel31.transpose_range_eq_adjointDerived A hA M.model31 ξ

/-- The zero model is linearly homeomorphic to the manuscript's `closure(range A)`. -/
theorem operatorModelZero_is_closure (A : E →L[ℝ] F)
    (hA : Function.Injective A) (M : OperatorSaintRaymondPackage A hA) :
    Nonempty (ModelLinearEquiv (M.model31.N CountableOrdinal.zero)
      (Y := zeroIndexModelSpace A)) :=
  ⟨operatorModelZeroEquiv A hA M⟩

/-- The positive-successor models have their published complete normed presentations. -/
theorem operatorModel_successor_banach (A : E →L[ℝ] F)
    (hA : Function.Injective A) (M : OperatorSaintRaymondPackage A hA)
    (ξ : CountableOrdinal) :
    Nonempty (ModelBanachPresentation (M.model31.N (CountableOrdinal.succ ξ))) :=
  M.model38_successor_banach ξ

/-- The transition range `range(v₀ξ)` is homeomorphic to the actual ambient range
`range(vξ)`. This is the restriction of the zero-model homeomorphism followed by the
closed-range inclusion; it does not assert that `v₀ξ` itself is a topological embedding. -/
noncomputable def operatorModelRangeHomeomorph (A : E →L[ℝ] F)
    (hA : Function.Injective A) (M : OperatorSaintRaymondPackage A hA)
    (ξ : CountableOrdinal) :
    letI : AddCommGroup (M.model31.N ξ).Carrier := (M.model31.N ξ).instAddCommGroup
    letI : Module ℝ (M.model31.N ξ).Carrier := (M.model31.N ξ).instModule
    letI : UniformSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instUniformSpace
    letI : TopologicalSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instTopologicalSpace
    letI : BanachTree.FrechetSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instFrechetSpace
    letI : AddCommGroup (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instAddCommGroup
    letI : Module ℝ (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instModule
    letI : UniformSpace (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instUniformSpace
    letI : TopologicalSpace (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instTopologicalSpace
    letI : BanachTree.FrechetSpace (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instFrechetSpace
    Set.range (fun x => M.model31.v CountableOrdinal.zero ξ (show (0 : Ordinal.{0}) ≤ ξ.val from zero_le) x) ≃ₜ
      Set.range (operatorModelToAmbient A hA M ξ) := by
  letI : AddCommGroup (M.model31.N ξ).Carrier := (M.model31.N ξ).instAddCommGroup
  letI : Module ℝ (M.model31.N ξ).Carrier := (M.model31.N ξ).instModule
  letI : UniformSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instUniformSpace
  letI : TopologicalSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instTopologicalSpace
  letI : BanachTree.FrechetSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instFrechetSpace
  letI : AddCommGroup (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instAddCommGroup
  letI : Module ℝ (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instModule
  letI : UniformSpace (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instUniformSpace
  letI : TopologicalSpace (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instTopologicalSpace
  letI : BanachTree.FrechetSpace (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instFrechetSpace
  let p : (M.model31.N ξ).Carrier → (M.model31.N CountableOrdinal.zero).Carrier :=
    M.model31.v CountableOrdinal.zero ξ (show (0 : Ordinal.{0}) ≤ ξ.val from zero_le)
  let w : (M.model31.N ξ).Carrier → F := operatorModelToAmbient A hA M ξ
  let H : (M.model31.N CountableOrdinal.zero).Carrier ≃ₜ
      Set.range (zeroIndexV A) :=
    (operatorModelZeroEquiv A hA M).toHomeomorph.trans
      (zeroIndexVRangeHomeomorph A)
  let f0 : (M.model31.N CountableOrdinal.zero).Carrier → F := fun x => H x
  have hEmb : Topology.IsEmbedding f0 :=
    Topology.IsEmbedding.subtypeVal.comp H.isEmbedding
  have hfun : ∀ x, f0 (p x) = w x := by
    intro x
    rfl
  have hImage : f0 '' Set.range p = Set.range w := by
    ext y
    constructor
    · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, (hfun x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨p x, ⟨x, rfl⟩, hfun x⟩
  exact (hEmb.homeomorphImage (Set.range p)).trans (Homeomorph.setCongr hImage)

/-- On the actual range subtype, the restricted homeomorphism has the ambient map's value. -/
@[simp] theorem operatorModelRangeHomeomorph_apply_coe (A : E →L[ℝ] F)
    (hA : Function.Injective A) (M : OperatorSaintRaymondPackage A hA)
    (ξ : CountableOrdinal)
    (x : Set.range (fun z => M.model31.v CountableOrdinal.zero ξ (show (0 : Ordinal.{0}) ≤ ξ.val from zero_le) z)) :
    letI : AddCommGroup (M.model31.N ξ).Carrier := (M.model31.N ξ).instAddCommGroup
    letI : Module ℝ (M.model31.N ξ).Carrier := (M.model31.N ξ).instModule
    letI : UniformSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instUniformSpace
    letI : TopologicalSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instTopologicalSpace
    letI : BanachTree.FrechetSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instFrechetSpace
    letI : AddCommGroup (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instAddCommGroup
    letI : Module ℝ (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instModule
    letI : UniformSpace (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instUniformSpace
    letI : TopologicalSpace (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instTopologicalSpace
    letI : BanachTree.FrechetSpace (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instFrechetSpace
    ((operatorModelRangeHomeomorph A hA M ξ x :
      Set.range (operatorModelToAmbient A hA M ξ)) : F) =
        zeroIndexV A
          (operatorModelZeroEquiv A hA M x.1) := by
  letI : AddCommGroup (M.model31.N ξ).Carrier := (M.model31.N ξ).instAddCommGroup
  letI : Module ℝ (M.model31.N ξ).Carrier := (M.model31.N ξ).instModule
  letI : UniformSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instUniformSpace
  letI : TopologicalSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instTopologicalSpace
  letI : BanachTree.FrechetSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instFrechetSpace
  letI : AddCommGroup (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instAddCommGroup
  letI : Module ℝ (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instModule
  letI : UniformSpace (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instUniformSpace
  letI : TopologicalSpace (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instTopologicalSpace
  letI : BanachTree.FrechetSpace (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instFrechetSpace
  rfl

/-- Applying the restricted range homeomorphism to the image of a model point gives the ambient
canonical map on that point. -/
@[simp] theorem operatorModelRangeHomeomorph_apply_range (A : E →L[ℝ] F)
    (hA : Function.Injective A) (M : OperatorSaintRaymondPackage A hA)
    (ξ : CountableOrdinal) (x : (M.model31.N ξ).Carrier) :
    letI : AddCommGroup (M.model31.N ξ).Carrier := (M.model31.N ξ).instAddCommGroup
    letI : Module ℝ (M.model31.N ξ).Carrier := (M.model31.N ξ).instModule
    letI : UniformSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instUniformSpace
    letI : TopologicalSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instTopologicalSpace
    letI : BanachTree.FrechetSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instFrechetSpace
    letI : AddCommGroup (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instAddCommGroup
    letI : Module ℝ (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instModule
    letI : UniformSpace (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instUniformSpace
    letI : TopologicalSpace (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instTopologicalSpace
    letI : BanachTree.FrechetSpace (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instFrechetSpace
    ((operatorModelRangeHomeomorph A hA M ξ
      ⟨M.model31.v CountableOrdinal.zero ξ (show (0 : Ordinal.{0}) ≤ ξ.val from zero_le) x, ⟨x, rfl⟩⟩ :
        Set.range (operatorModelToAmbient A hA M ξ)) : F) =
      operatorModelToAmbient A hA M ξ x := by
  letI : AddCommGroup (M.model31.N ξ).Carrier := (M.model31.N ξ).instAddCommGroup
  letI : Module ℝ (M.model31.N ξ).Carrier := (M.model31.N ξ).instModule
  letI : UniformSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instUniformSpace
  letI : TopologicalSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instTopologicalSpace
  letI : BanachTree.FrechetSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instFrechetSpace
  letI : AddCommGroup (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instAddCommGroup
  letI : Module ℝ (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instModule
  letI : UniformSpace (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instUniformSpace
  letI : TopologicalSpace (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instTopologicalSpace
  letI : BanachTree.FrechetSpace (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instFrechetSpace
  rfl

/-- The unique inverse of the ambient model map is obtained by transporting the inverse of
`v₀ξ` along the restricted range homeomorphism. -/
theorem operatorModelRangeInverse_eq (A : E →L[ℝ] F)
    (hA : Function.Injective A) (M : OperatorSaintRaymondPackage A hA)
    (ξ : CountableOrdinal) :
    letI : AddCommGroup (M.model31.N ξ).Carrier := (M.model31.N ξ).instAddCommGroup
    letI : Module ℝ (M.model31.N ξ).Carrier := (M.model31.N ξ).instModule
    letI : UniformSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instUniformSpace
    letI : TopologicalSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instTopologicalSpace
    letI : BanachTree.FrechetSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instFrechetSpace
    letI : AddCommGroup (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instAddCommGroup
    letI : Module ℝ (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instModule
    letI : UniformSpace (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instUniformSpace
    letI : TopologicalSpace (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instTopologicalSpace
    letI : BanachTree.FrechetSpace (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instFrechetSpace
    modelRangeInverse (operatorModelToAmbient A hA M ξ) =
      fun y => modelRangeInverse
        (fun x => M.model31.v CountableOrdinal.zero ξ (show (0 : Ordinal.{0}) ≤ ξ.val from zero_le) x)
        ((operatorModelRangeHomeomorph A hA M ξ).symm y) := by
  letI : AddCommGroup (M.model31.N ξ).Carrier := (M.model31.N ξ).instAddCommGroup
  letI : Module ℝ (M.model31.N ξ).Carrier := (M.model31.N ξ).instModule
  letI : UniformSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instUniformSpace
  letI : TopologicalSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instTopologicalSpace
  letI : BanachTree.FrechetSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instFrechetSpace
  letI : AddCommGroup (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instAddCommGroup
  letI : Module ℝ (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instModule
  letI : UniformSpace (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instUniformSpace
  letI : TopologicalSpace (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instTopologicalSpace
  letI : BanachTree.FrechetSpace (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instFrechetSpace
  let p : (M.model31.N ξ).Carrier → (M.model31.N CountableOrdinal.zero).Carrier :=
    M.model31.v CountableOrdinal.zero ξ (show (0 : Ordinal.{0}) ≤ ξ.val from zero_le)
  let K := operatorModelRangeHomeomorph A hA M ξ
  let g : Set.range (operatorModelToAmbient A hA M ξ) → (M.model31.N ξ).Carrier :=
    fun y => modelRangeInverse p (K.symm y)
  have hg : ∀ y, operatorModelToAmbient A hA M ξ (g y) = y.1 := by
    intro y
    let z := K.symm y
    let x := modelRangeInverse p z
    have hz : z = ⟨p x, ⟨x, rfl⟩⟩ := by
      apply Subtype.ext
      exact (modelRangeInverse_apply_spec p z).symm
    calc
      operatorModelToAmbient A hA M ξ (g y) =
          ((K ⟨p x, ⟨x, rfl⟩⟩ : Set.range (operatorModelToAmbient A hA M ξ)) : F) := by
        rw [operatorModelRangeHomeomorph_apply_range]
      _ = (K z : Set.range (operatorModelToAmbient A hA M ξ)) := by rw [← hz]
      _ = y.1 := congrArg Subtype.val (K.apply_symm_apply y)
  exact (modelRangeInverse_unique (operatorModelToAmbient A hA M ξ)
    (operatorModelToAmbient_injective A hA M ξ) g hg).symm

/-- Theorem 36 transfers to the actual range of the ambient canonical map. The source and target
are the exact range subtypes with their inherited topologies, and the ordinal index is unchanged. -/
theorem operatorModelToAmbient_inverseBorelClassLE (A : E →L[ℝ] F)
    (hA : Function.Injective A) (M : OperatorSaintRaymondPackage A hA)
    (ξ : CountableOrdinal) :
    letI : AddCommGroup (M.model31.N ξ).Carrier := (M.model31.N ξ).instAddCommGroup
    letI : Module ℝ (M.model31.N ξ).Carrier := (M.model31.N ξ).instModule
    letI : UniformSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instUniformSpace
    letI : TopologicalSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instTopologicalSpace
    letI : BanachTree.FrechetSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instFrechetSpace
    letI : AddCommGroup (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instAddCommGroup
    letI : Module ℝ (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instModule
    letI : UniformSpace (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instUniformSpace
    letI : TopologicalSpace (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instTopologicalSpace
    letI : BanachTree.FrechetSpace (M.model31.N CountableOrdinal.zero).Carrier :=
      (M.model31.N CountableOrdinal.zero).instFrechetSpace
    InverseBorelClassLE (A := operatorModelToAmbient A hA M ξ)
      (modelRangeInverse (operatorModelToAmbient A hA M ξ)) ξ := by
  letI : AddCommGroup (M.model31.N ξ).Carrier := (M.model31.N ξ).instAddCommGroup
  letI : Module ℝ (M.model31.N ξ).Carrier := (M.model31.N ξ).instModule
  letI : UniformSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instUniformSpace
  letI : TopologicalSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instTopologicalSpace
  letI : BanachTree.FrechetSpace (M.model31.N ξ).Carrier := (M.model31.N ξ).instFrechetSpace
  letI : AddCommGroup (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instAddCommGroup
  letI : Module ℝ (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instModule
  letI : UniformSpace (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instUniformSpace
  letI : TopologicalSpace (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instTopologicalSpace
  letI : BanachTree.FrechetSpace (M.model31.N CountableOrdinal.zero).Carrier :=
    (M.model31.N CountableOrdinal.zero).instFrechetSpace
  let p : (M.model31.N ξ).Carrier → (M.model31.N CountableOrdinal.zero).Carrier :=
    M.model31.v CountableOrdinal.zero ξ (show (0 : Ordinal.{0}) ≤ ξ.val from zero_le)
  let K := operatorModelRangeHomeomorph A hA M ξ
  have hsource : InverseBorelClassLE (A := p) (modelRangeInverse p) ξ := by
    change InverseBorelClassLE (A := p) (modelRangeInverse p) ξ
    exact SaintRaymondSourcePackage.model36_inverseBorelClassLE A.rangeRestrict
      (rangeRestrict_bijective_of_injective A hA) M ξ
  let g : Set.range (operatorModelToAmbient A hA M ξ) → (M.model31.N ξ).Carrier :=
    fun y => modelRangeInverse p (K.symm y)
  have hg : ∀ y, operatorModelToAmbient A hA M ξ (g y) = y.1 := by
    intro y
    let z := K.symm y
    let x := modelRangeInverse p z
    have hz : z = ⟨p x, ⟨x, rfl⟩⟩ := by
      apply Subtype.ext
      exact (modelRangeInverse_apply_spec p z).symm
    calc
      operatorModelToAmbient A hA M ξ (g y) =
          ((K ⟨p x, ⟨x, rfl⟩⟩ : Set.range (operatorModelToAmbient A hA M ξ)) : F) := by
        rw [operatorModelRangeHomeomorph_apply_range]
      _ = (K z : Set.range (operatorModelToAmbient A hA M ξ)) := by rw [← hz]
      _ = y.1 := congrArg Subtype.val (K.apply_symm_apply y)
  have hinv : modelRangeInverse (operatorModelToAmbient A hA M ξ) = g :=
    (modelRangeInverse_unique (operatorModelToAmbient A hA M ξ)
      (operatorModelToAmbient_injective A hA M ξ) g hg).symm
  intro C hC
  change BorelHierarchy.IsPi
    (Set.range (operatorModelToAmbient A hA M ξ)) (1 + ξ.val)
    (modelRangeInverse (operatorModelToAmbient A hA M ξ) ⁻¹' C)
  rw [hinv]
  have hpre := (hsource C hC).preimage K.symm.continuous
  convert hpre using 1 <;> ext y <;> rfl

end ModelToAmbient
end Papers.ComplexityPolishSubgroups20261115.CanonicalModels

end

#print axioms Papers.ComplexityPolishSubgroups20261115.CanonicalModels.SaintRaymondSourcePackage
#print axioms Papers.ComplexityPolishSubgroups20261115.CanonicalModels.operatorModelToClosure_comp_r
#print axioms Papers.ComplexityPolishSubgroups20261115.CanonicalModels.operatorModelToAmbient_comp_r
#print axioms Papers.ComplexityPolishSubgroups20261115.CanonicalModels.operatorModelToClosure_denseRange
#print axioms Papers.ComplexityPolishSubgroups20261115.CanonicalModels.operatorModelToAmbient_injective
#print axioms Papers.ComplexityPolishSubgroups20261115.CanonicalModels.operatorModelTransposeRange_eq_adjointDerived
#print axioms Papers.ComplexityPolishSubgroups20261115.CanonicalModels.operatorModelZero_is_closure
#print axioms Papers.ComplexityPolishSubgroups20261115.CanonicalModels.operatorModel_successor_banach
#print axioms Papers.ComplexityPolishSubgroups20261115.CanonicalModels.operatorModelToAmbient_inverseBorelClassLE

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open CanonicalModels

universe u

theorem realBanachFrechet (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : BanachTree.FrechetSpace E := by
  constructor

namespace Literature

/-- One tower from Saint-Raymond, Ann. Inst. Fourier 26 (1976), pp. 233–237.
Theorem 31 supplies the family, Theorem 36 bounds the inverse degree on its own images, and the
first clause of Theorem 38 supplies a Banach presentation at each successor for a Banach
domain. The three clauses refer to the same family. -/
def saintRaymondCanonicalFamilyStatement : Prop :=
  ∀ (E V : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [TopologicalSpace.MetrizableSpace V]
    [LocallyConvexSpace ℝ V] (f : E →L[ℝ] V) (hf : Function.Bijective f),
      letI : BanachTree.FrechetSpace E := realBanachFrechet E
      Nonempty (SaintRaymondSourcePackage f hf)

/-- The published joint existence input with the hypothesis and witness scope above. -/
axiom saintRaymondCanonicalFamily : saintRaymondCanonicalFamilyStatement.{u}

end Literature

namespace CanonicalModels

/-- Choose a single source family on the operator's actual range. The auxiliary Lean instances
are derived from the stated Banach and Fréchet hypotheses. The local operator theorems give all
the model outputs from this witness at every countable ordinal. -/
-- @node: def:canonical-models
noncomputable def canonicalModel {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [BanachTree.FrechetSpace F] [TopologicalSpace.SeparableSpace F]
    (A : E →L[ℝ] F) (hA : Function.Injective A) :
    letI : BanachTree.FrechetSpace E := realBanachFrechet E
    letI : PolynormableSpace ℝ F := LocallyConvexSpace.toPolynormableSpace
    OperatorSaintRaymondPackage A hA := by
  letI : BanachTree.FrechetSpace E := realBanachFrechet E
  letI : PolynormableSpace ℝ F := LocallyConvexSpace.toPolynormableSpace
  let V := LinearMap.range A.toLinearMap
  letI : TopologicalSpace.MetrizableSpace V :=
    TopologicalSpace.MetrizableSpace.subtype (V : Set F)
  exact Classical.choice (Literature.saintRaymondCanonicalFamily E V A.rangeRestrict
    (rangeRestrict_bijective_of_injective A hA))

end CanonicalModels
end Papers.ComplexityPolishSubgroups20261115

#print Papers.ComplexityPolishSubgroups20261115.Literature.saintRaymondCanonicalFamilyStatement
#print axioms Papers.ComplexityPolishSubgroups20261115.Literature.saintRaymondCanonicalFamily
#print axioms Papers.ComplexityPolishSubgroups20261115.CanonicalModels.canonicalModel

end
