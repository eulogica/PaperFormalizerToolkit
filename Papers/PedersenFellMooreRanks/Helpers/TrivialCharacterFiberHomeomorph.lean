module
public import Papers.PedersenFellMooreRanks.Helpers.TrivialCharacterFiber
public import Papers.PedersenFellMooreRanks.Helpers.SemidirectInflation

/-! # The actual trivial-character fiber is the finite quotient dual

Restriction and inflation give a bijection; both verified finite T1 spaces are discrete.
-/
@[expose] public section

namespace Papers.PedersenFellMooreRanks
open Set
universe u
variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F)

-- @node: helper:trivialCharacterFiberRestriction
/-- For [a locally compact second-countable Hausdorff abelian group](hyp:B), [a finite
discrete group](hyp:F), [its continuous action on the abelian group](hyp:φ), and [a unitary
representation class in the trivial-character fiber](hyp:q), [the restriction class](goal)
is obtained by restricting a representative to the finite factor. -/
noncomputable def trivialCharacterFiberRestriction
    (q : ↥(trivialCharacterDualFiber B F φ)) : UnitaryDual F :=
  Quotient.mk _ ⟨restrictUnitary (Quotient.out q.1).1 SemidirectProduct.inr
    continuous_of_discreteTopology,
    (trivialCharacter_factor_representation B F φ (Quotient.out q.1) q.2).2⟩

-- @node: helper:trivialCharacterFiberRestriction-injective
/-- [Restriction to the finite factor is injective on the trivial-character fiber:
equal restriction classes imply equal semidirect-product representation classes](goal). -/
lemma trivialCharacterFiberRestriction_injective :
    Function.Injective (trivialCharacterFiberRestriction B F φ) := by
  intro q p hqp
  let πq := Quotient.out q.1
  let πp := Quotient.out p.1
  have hfacq := trivialCharacter_factor_representation B F φ πq q.2
  have hfacp := trivialCharacter_factor_representation B F φ πp p.2
  have hrel := Quotient.exact hqp
  change GroupRepresentationUnitaryEquivalent F
    (restrictUnitary πq.1 SemidirectProduct.inr continuous_of_discreteTopology)
    (restrictUnitary πp.1 SemidirectProduct.inr continuous_of_discreteTopology) at hrel
  obtain ⟨U, hU⟩ := hrel
  have hG : GroupRepresentationUnitaryEquivalent (SemidirectGroup B F φ) πq.1 πp.1 := by
    refine ⟨U, ?_⟩
    intro g ξ
    have hqg := semidirectOperator_eq_right_of_trivialB B F φ πq.1 hfacq.1 g ξ
    have hpg := semidirectOperator_eq_right_of_trivialB B F φ πp.1 hfacp.1 g (U ξ)
    exact (congrArg U hqg).trans ((hU g.right ξ).trans hpg.symm)
  apply Subtype.ext
  exact (Quotient.out_eq q.1).symm.trans ((Quotient.sound hG).trans (Quotient.out_eq p.1))

-- @node: helper:trivialCharacterFiberRestriction-surjective
/-- [Every irreducible unitary representation class of the finite factor is the restriction
of a class in the semidirect product's trivial-character fiber](goal). -/
lemma trivialCharacterFiberRestriction_surjective :
    Function.Surjective (trivialCharacterFiberRestriction B F φ) := by
  intro q
  let σ := Quotient.out q
  let π := semidirectInflateIrreducible B F φ σ
  have hπ : (Quotient.mk _ π : UnitaryDual (SemidirectGroup B F φ)) ∈
      trivialCharacterDualFiber B F φ :=
    (classLiesOver_mk_iff B F φ π (1 : PontryaginDual B)).mpr
      (semidirectInflateIrreducible_liesOver B F φ σ)
  let s : ↥(trivialCharacterDualFiber B F φ) := ⟨Quotient.mk _ π, hπ⟩
  refine ⟨s, ?_⟩
  have hG : GroupRepresentationUnitaryEquivalent (SemidirectGroup B F φ)
      (Quotient.out s.1).1 π.1 := Quotient.exact (Quotient.out_eq s.1)
  obtain ⟨U, hU⟩ := hG
  have hF : GroupRepresentationUnitaryEquivalent F
      (restrictUnitary (Quotient.out s.1).1 SemidirectProduct.inr continuous_of_discreteTopology)
      σ.1 := ⟨U, fun f ξ ↦ hU (SemidirectProduct.inr f) ξ⟩
  exact (Quotient.sound hF).trans (Quotient.out_eq q)

-- @node: helper:trivialCharacterFiberHomeomorph
/-- For [a locally compact second-countable Hausdorff abelian group](hyp:B), [a finite
discrete group](hyp:F), and [a continuous action of the latter on the former](hyp:φ),
[the trivial-character fiber homeomorphism](goal) identifies that fiber in the semidirect
product's unitary dual with the finite group's unitary dual by restriction. -/
noncomputable def trivialCharacterFiberHomeomorph :
    ↥(trivialCharacterDualFiber B F φ) ≃ₜ UnitaryDual F := by
  let := (trivialCharacterDualFiber_closed_discrete B F φ).2
  let : Finite (UnitaryDual F) := finiteGroup_unitaryDual_finite
  have hMoore : IsMooreGroup F := fun π ↦ finiteGroupUnitary_finiteDimensional π.1 π.2
  have hpre := groupDual_preliminary F ⟨inferInstance, hMoore⟩
  let := preliminarySpace_t1Space (groupNaturalWeight F) hpre
  let : DiscreteTopology (UnitaryDual F) := inferInstance
  exact {
    toEquiv := Equiv.ofBijective (trivialCharacterFiberRestriction B F φ)
      ⟨trivialCharacterFiberRestriction_injective B F φ,
        trivialCharacterFiberRestriction_surjective B F φ⟩
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }
end Papers.PedersenFellMooreRanks

