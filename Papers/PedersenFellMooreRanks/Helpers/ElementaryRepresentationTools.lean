module

public import Papers.PedersenFellMooreRanks.Helpers.GroupAlgebras
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.RepresentationTheory.SU2.PaperBridge
public import Papers.PedersenFellMooreRanks.Helpers.FiniteUnitaryRepresentations

/-!
# Elementary finite-dimensional representation bridges

Closed-subspace irreducibility agrees with algebraic irreducibility in finite dimension.
This permits direct reuse of the pinned Mathlib theorem that an irreducible representation
of an abelian group over the complex numbers has dimension one. Maschke and commutative
Schur supply an invariant line for finite abelian groups; its quotient translates give the
sharp quotient-order upper bound for finite semidirect products.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- For [a topological group](hyp:G) and [a strongly continuous unitary representation of
that group](hyp:π), the
[underlying algebraic representation](goal) retains the same action as complex linear maps. -/
def StronglyContinuousUnitaryRepresentation.toAlgebraicRepresentation
    (π : GroupUnitaryRepresentation G) : Representation ℂ G π.H where
  toFun g := (π.op g).toLinearMap
  map_one' := congrArg ContinuousLinearMap.toLinearMap π.map_one
  map_mul' g h := congrArg ContinuousLinearMap.toLinearMap (π.map_mul g h)

/-- If a unitary representation on a finite-dimensional complex space
[has no nonzero proper closed invariant subspaces](hyp:hi), then
[its underlying algebraic representation is irreducible](goal). -/
lemma toAlgebraicRepresentation_isIrreducible (π : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ π.H] (hi : π.IsIrreducible) :
    π.toAlgebraicRepresentation.IsIrreducible := by
  have : Nontrivial π.H := hi.1
  refine { eq_bot_or_eq_top := fun W ↦ ?_ }
  rcases hi.2 W.toSubmodule W.toSubmodule.closed_of_finiteDimensional
    (fun g x hx ↦ W.apply_mem_toSubmodule g hx) with hbot | htop
  · left
    exact Subrepresentation.toSubmodule_injective
      (hbot.trans (Subrepresentation.toSubmodule_bot _).symm)
  · right
    exact Subrepresentation.toSubmodule_injective
      (htop.trans (Subrepresentation.toSubmodule_top _).symm)

/-- [Every finite-dimensional irreducible unitary representation of an abelian group has
complex dimension one](goal). -/
lemma abelian_irreducible_finrank_eq_one [IsMulCommutative G]
    (π : GroupIrreducibleRepresentation G) [FiniteDimensional ℂ π.1.H] :
    Module.finrank ℂ π.1.H = 1 := by
  have := toAlgebraicRepresentation_isIrreducible π.1 π.2
  exact Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative
    π.1.toAlgebraicRepresentation


/-- [Every irreducible unitary representation of a finite group is finite dimensional](goal). -/
lemma finiteGroup_irreducible_finiteDimensional [Finite G]
    (π : GroupIrreducibleRepresentation G) : FiniteDimensional ℂ π.1.H :=
  finiteGroupUnitary_finiteDimensional π.1 π.2

/-- [Every finite group is a Moore group: all its irreducible unitary representations are
finite dimensional](goal). -/
lemma finiteGroup_isMoore [Finite G] : IsMooreGroup G :=
  finiteGroup_irreducible_finiteDimensional


section FiniteBasedModels

variable [Finite G] [DiscreteTopology G]
  {V : Type u} [AddCommGroup V] [Module ℂ V]
  {ι : Type u} [Fintype ι]

/-- For [a complex vector space](hyp:V) and [a finite index set](hyp:ι),
[a basis indexed by that set](hyp:b) determines [a linear identification with the standard
complex Euclidean space on the same index set](goal), sending basis vectors to coordinate
vectors. -/
noncomputable def finiteBasisHilbertEquiv (b : Module.Basis ι ℂ V) :
    V ≃ₗ[ℂ] EuclideanSpace ℂ ι :=
  b.equiv (EuclideanSpace.basisFun ι ℂ).toBasis (Equiv.refl ι)

/-- For [a finite discrete group](hyp:G) acting on [a complex vector space](hyp:V) through
[an algebraic representation](hyp:ρ), and [a finite index set](hyp:ι) with
[an indexed basis of the vector space](hyp:b), the [continuous coordinate representation](goal)
transports the action to the standard complex Euclidean space using that basis. -/
noncomputable def finiteBasisContModel (ρ : Representation ℂ G V) (b : Module.Basis ι ℂ V) :
    ContRepresentation ℂ G (EuclideanSpace ℂ ι) :=
  .ofMonoidHom
    { toFun g := LinearMap.toContinuousLinearMap ((finiteBasisHilbertEquiv b).conj (ρ g))
      map_one' := by ext x; simp [LinearEquiv.conj_apply]
      map_mul' g h := by ext x; simp [LinearEquiv.conj_apply] }

omit [TopologicalSpace G] [Finite G] [DiscreteTopology G] in
/-- [Expressing the action of any group element on any vector in basis coordinates gives the
same result as applying the coordinate representation to the coordinates of that vector](goal).
-/
lemma finiteBasisContModel_equivariant (ρ : Representation ℂ G V) (b : Module.Basis ι ℂ V)
    (g : G) (v : V) :
    finiteBasisHilbertEquiv b (ρ g v) =
      finiteBasisContModel ρ b g (finiteBasisHilbertEquiv b v) := by
  change finiteBasisHilbertEquiv b (ρ g v) =
    finiteBasisHilbertEquiv b (ρ g ((finiteBasisHilbertEquiv b).symm
      (finiteBasisHilbertEquiv b v)))
  rw [LinearEquiv.symm_apply_apply]

/-- For [a finite discrete group](hyp:G), [a complex vector space](hyp:V),
[an algebraic representation on that space](hyp:ρ), [a finite index set](hyp:ι), and
[a basis indexed by that set](hyp:b), [irreducibility of the representation](hyp:hi) yields
[an irreducible strongly continuous unitary representation on the corresponding complex
Euclidean space](goal). The construction [forms the continuous coordinate model](step:1),
[chooses a change of coordinates making the action unitary](step:2), and
regards the resulting action as a unitary irreducible representation.
-/
noncomputable def finiteAlgebraicIrrepToPaper (ρ : Representation ℂ G V)
    (b : Module.Basis ι ℂ V) (hi : ρ.IsIrreducible) :
    GroupIrreducibleRepresentation G := by
  let π := finiteBasisContModel ρ b
  have hc : Continuous π := continuous_of_discreteTopology
  have hmodel : π.toRepresentation.IsIrreducible :=
    Representation.isIrreducible_of_linearEquiv (finiteBasisHilbertEquiv b)
      (finiteBasisContModel_equivariant ρ b) hi
  let e := Classical.choose (ContRepresentation.exists_isUnitary_congr π hc)
  have he := Classical.choose_spec (ContRepresentation.exists_isUnitary_congr π hc)
  exact ⟨contUnitaryToPaper (ContinuousLinearEquiv.congr e π)
      (ContinuousLinearEquiv.continuous_congr e hc) he,
    contUnitaryToPaper_irreducible _ _ _
      (ContinuousLinearEquiv.isIrreducible_congr e hmodel)⟩

-- keep: Preserve finiteAlgebraicIrrepToPaper_finrank as an independent law or endpoint of the draft's concrete RepresentationTools model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- If [the algebraic representation is irreducible](hyp:hi), then
[the unitary representation constructed from a finite basis has complex dimension equal to
the number of basis indices](goal). -/
lemma finiteAlgebraicIrrepToPaper_finrank (ρ : Representation ℂ G V)
    (b : Module.Basis ι ℂ V) (hi : ρ.IsIrreducible) :
    Module.finrank ℂ (finiteAlgebraicIrrepToPaper ρ b hi).1.H = Fintype.card ι := by
  change Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι
  simp

end FiniteBasedModels

end Papers.PedersenFellMooreRanks



open scoped MonoidAlgebra

namespace Papers.PedersenFellMooreRanks

/-- [Every representation of a finite abelian group on a nonzero finite-dimensional complex
vector space has a one-dimensional subspace preserved by every group element](goal). -/
theorem finiteAbelian_invariantLine
    {H V : Type*} [CommGroup H] [Finite H] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (ρ : Representation ℂ H V) :
    ∃ W : Submodule ℂ V, Module.finrank ℂ W = 1 ∧
      ∀ h v, v ∈ W → ρ h v ∈ W := by
  have : NeZero (Nat.card H : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩)⟩
  have : Nontrivial ρ.asModule := ρ.asModuleEquiv.toEquiv.nontrivial
  obtain ⟨m, hm⟩ := IsSemisimpleModule.exists_simple_submodule (ℂ[H]) ρ.asModule
  have : IsSimpleModule (ℂ[H]) m := hm
  let : Module ℂ m := inferInstanceAs (Module ℂ (m.restrictScalars ℂ))
  have : FiniteDimensional ℂ m :=
    inferInstanceAs (FiniteDimensional ℂ (m.restrictScalars ℂ))
  have hd : Module.finrank ℂ m = 1 :=
    IsSimpleModule.finrank_eq_one_of_isMulCommutative (A := ℂ[H]) (V := m) (k := ℂ)
  let f : m →ₗ[ℂ] V :=
    ρ.asModuleEquiv.toLinearMap.comp (m.restrictScalars ℂ).subtype
  have hf : Function.Injective f :=
    ρ.asModuleEquiv.injective.comp Subtype.coe_injective
  refine ⟨f.range, ?_, ?_⟩
  · exact (LinearMap.finrank_range_of_inj hf).trans hd
  · intro h v hv
    obtain ⟨x, rfl⟩ := hv
    refine ⟨MonoidAlgebra.of ℂ H h • x, ?_⟩
    apply ρ.asModuleEquiv.symm.injective
    change (MonoidAlgebra.of ℂ H h) • (x : ρ.asModule) =
      ρ.asModuleEquiv.symm (ρ h (ρ.asModuleEquiv x))
    simpa only [LinearEquiv.symm_apply_apply] using
      (ρ.asModuleEquiv_symm_map_rho h (ρ.asModuleEquiv x)).symm

end Papers.PedersenFellMooreRanks



namespace Papers.PedersenFellMooreRanks

/-- For a semidirect product of a finite abelian group by a finite group, if
[a finite-dimensional complex representation is irreducible](hyp:hi), then
[its dimension is at most the order of the second group](goal). -/
theorem finiteAbelianSemidirect_finrank_le
    {N F V : Type*} [CommGroup N] [Finite N] [Group F] [Finite F]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (φ : F →* MulAut N) (ρ : Representation ℂ (SemidirectProduct N F φ) V)
    (hi : ρ.IsIrreducible) : Module.finrank ℂ V ≤ Nat.card F := by
  classical
  have : Nontrivial V := hi.nontrivial
  have : ρ.IsIrreducible := hi
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨W, hWd, hWi⟩ := finiteAbelian_invariantLine (ρ.comp SemidirectProduct.inl)
  have hWne : W ≠ ⊥ := by
    intro he
    have hz : Module.finrank ℂ W = 0 :=
      (congrArg (fun P : Submodule ℂ V ↦ Module.finrank ℂ P) he).trans (by simp)
    exact Nat.zero_ne_one (hz.symm.trans hWd)
  obtain ⟨w, hw, hwne⟩ := W.ne_bot_iff.mp hWne
  have hWspan := eq_span_singleton_of_mem_of_finrank_eq_one hWd hw hwne
  let b : F → V := fun f ↦ ρ (SemidirectProduct.inr f) w
  let U := Submodule.span ℂ (Set.range b)
  have htrans (f : F) (x : V) (hx : x ∈ W) :
      ρ (SemidirectProduct.inr f) x ∈ U := by
    rw [hWspan] at hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simpa only [map_smul] using U.smul_mem c (Submodule.subset_span ⟨f, rfl⟩)
  have hinv (g : SemidirectProduct N F φ) (x : V) (hx : x ∈ U) : ρ g x ∈ U := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      let n := (φ (g.right * t))⁻¹ g.left
      have hg : g * SemidirectProduct.inr t =
          SemidirectProduct.inr (g.right * t) * SemidirectProduct.inl n := by
        ext <;> simp [n]
      have heq : ρ g (ρ (SemidirectProduct.inr t) w) =
          ρ (SemidirectProduct.inr (g.right * t)) (ρ (SemidirectProduct.inl n) w) := by
        simpa only [map_mul, Module.End.mul_apply] using
          congrArg (fun a ↦ ρ a w) hg
      change ρ g (ρ (SemidirectProduct.inr t) w) ∈ U
      rw [heq]
      exact htrans (g.right * t) _ (hWi n w hw)
    | zero => simpa only [map_zero] using U.zero_mem
    | add x y hx hy ihx ihy => simpa only [map_add] using U.add_mem ihx ihy
    | smul c x hx ih => simpa only [map_smul] using U.smul_mem c ih
  have hwU : w ∈ U := by
    have hm : b 1 ∈ U := Submodule.subset_span ⟨1, rfl⟩
    simpa only [b, map_one, Module.End.one_apply] using hm
  let T : Subrepresentation ρ := ⟨U, hinv⟩
  have hTne : T ≠ ⊥ := by
    intro he
    have hz : w = 0 := by
      have hmem : w ∈ T.toSubmodule := hwU
      simpa only [he, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] using hmem
    exact hwne hz
  have hUtop : U = ⊤ := by
    have ht : T = ⊤ := (eq_bot_or_eq_top T).resolve_left hTne
    exact congrArg Subrepresentation.toSubmodule ht
  have hd : Module.finrank ℂ U ≤ Fintype.card F := finrank_range_le_card b
  have heq : Module.finrank ℂ U = Module.finrank ℂ V :=
    (congrArg (fun P : Submodule ℂ V ↦ Module.finrank ℂ P) hUtop).trans (by simp)
  exact heq ▸ (by simpa only [Fintype.card_eq_nat_card] using hd)

end Papers.PedersenFellMooreRanks

