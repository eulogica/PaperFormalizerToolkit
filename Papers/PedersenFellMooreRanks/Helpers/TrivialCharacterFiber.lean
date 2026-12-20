module
public import Papers.PedersenFellMooreRanks.Helpers.FiniteGroupDual
public import Papers.PedersenFellMooreRanks.Helpers.TrivialCharacterRestriction
public import Papers.PedersenFellMooreRanks.Helpers.PreliminarySeparation

/-! # The finite closed discrete trivial-character fiber

Restriction injects the actual fiber into the finite unitary dual of F. The established
preliminary-space T1 property then makes this finite fiber closed and discrete.
No quotient-Cstar or topological identification is assumed.
-/
@[expose] public section
namespace Papers.PedersenFellMooreRanks
open Set
universe u
variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F)

omit [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [DiscreteTopology F] [Finite F] in
/-- For [a unitary representation of the semidirect product](hyp:π), if [every element of
the normal abelian factor fixes every vector](hyp:hB), then [the action of any group element
on any vector equals the action of its finite-factor component](goal). -/
lemma semidirectOperator_eq_right_of_trivialB
    (π : GroupUnitaryRepresentation (SemidirectGroup B F φ))
    (hB : ∀ (b : B) (ξ : π.H), π.op (SemidirectProduct.inl b) ξ = ξ)
    (g : SemidirectGroup B F φ) (ξ : π.H) :
    π.op g ξ = π.op (SemidirectProduct.inr g.right) ξ := by
  calc
    _ = π.op (SemidirectProduct.inl g.left * SemidirectProduct.inr g.right) ξ :=
      congrArg (fun a : SemidirectGroup B F φ ↦ π.op a ξ)
        (SemidirectProduct.inl_left_mul_inr_right g).symm
    _ = π.op (SemidirectProduct.inl g.left) (π.op (SemidirectProduct.inr g.right) ξ) :=
      congrArg (fun T : π.H →L[ℂ] π.H ↦ T ξ) (π.map_mul _ _)
    _ = _ := hB _ _

/-- For [a locally compact second-countable Hausdorff abelian group](hyp:B), [a finite
discrete group](hyp:F), and [a continuous action of the latter on the former](hyp:φ),
[the trivial-character fiber](goal) is the set of irreducible unitary representation classes
of the semidirect product lying over the trivial character of the abelian factor. -/
def trivialCharacterDualFiber : Set (UnitaryDual (SemidirectGroup B F φ)) :=
  {q | classLiesOver B F φ q (1 : PontryaginDual B)}

/-- [The fiber over the trivial character of the abelian factor in the unitary dual of
the semidirect product is finite](goal). -/
lemma trivialCharacterDualFiber_finite : Finite ↥(trivialCharacterDualFiber B F φ) := by
  classical
  let I := ↥(trivialCharacterDualFiber B F φ)
  let π (q : I) : GroupIrreducibleRepresentation (SemidirectGroup B F φ) := Quotient.out q.1
  have hfac (q : I) := trivialCharacter_factor_representation B F φ (π q) q.2
  let σ (q : I) : GroupIrreducibleRepresentation F :=
    ⟨restrictUnitary (π q).1 SemidirectProduct.inr continuous_of_discreteTopology, (hfac q).2⟩
  let f : I → UnitaryDual F := fun q ↦ Quotient.mk (irreducibleGroupRepresentationSetoid F) (σ q)
  have hf : Function.Injective f := by
    intro q p hqp
    have hrel := @Quotient.exact _ (irreducibleGroupRepresentationSetoid F) (σ q) (σ p) hqp
    change GroupRepresentationUnitaryEquivalent F (σ q).1 (σ p).1 at hrel
    obtain ⟨U, hU⟩ := hrel
    change ∀ (g : F) (ξ : (π q).1.H),
      U ((π q).1.op (SemidirectProduct.inr g) ξ) =
        (π p).1.op (SemidirectProduct.inr g) (U ξ) at hU
    have hG : GroupRepresentationUnitaryEquivalent (SemidirectGroup B F φ) (π q).1 (π p).1 := by
      refine ⟨U, ?_⟩
      intro g ξ
      have hqg := semidirectOperator_eq_right_of_trivialB B F φ (π q).1 (hfac q).1 g ξ
      have hpg := semidirectOperator_eq_right_of_trivialB B F φ (π p).1 (hfac p).1 g (U ξ)
      exact (congrArg U hqg).trans ((hU g.right ξ).trans hpg.symm)
    have hc : Quotient.mk (irreducibleGroupRepresentationSetoid (SemidirectGroup B F φ)) (π q) =
        Quotient.mk (irreducibleGroupRepresentationSetoid (SemidirectGroup B F φ)) (π p) :=
      Quotient.sound hG
    apply Subtype.ext
    exact (Quotient.out_eq q.1).symm.trans (hc.trans (Quotient.out_eq p.1))
  let : Finite (UnitaryDual F) := finiteGroup_unitaryDual_finite
  exact Finite.of_injective f hf

/-- If [singletons in the unitary dual of the semidirect product are closed](hyp:hT1),
then [the fiber over the trivial character of the abelian factor is closed](goal). -/
lemma trivialCharacterDualFiber_isClosed
    (hT1 : T1Space (UnitaryDual (SemidirectGroup B F φ))) :
    IsClosed (trivialCharacterDualFiber B F φ) := by
  let := hT1
  exact (Set.finite_coe_iff.mp (trivialCharacterDualFiber_finite B F φ)).isClosed

/-- If [singletons in the unitary dual of the semidirect product are closed](hyp:hT1),
then [the fiber over the trivial character of the abelian factor has the discrete
subspace topology](goal). -/
lemma trivialCharacterDualFiber_discrete
    (hT1 : T1Space (UnitaryDual (SemidirectGroup B F φ))) :
    DiscreteTopology ↥(trivialCharacterDualFiber B F φ) := by
  let := hT1
  let := trivialCharacterDualFiber_finite B F φ
  infer_instance


/-- [The fiber over the trivial character of the abelian factor is closed in the unitary
dual of the semidirect product and has the discrete subspace topology](goal). -/
lemma trivialCharacterDualFiber_closed_discrete :
    IsClosed (trivialCharacterDualFiber B F φ) ∧
      DiscreteTopology ↥(trivialCharacterDualFiber B F φ) := by
  have hpre := groupDual_preliminary (SemidirectGroup B F φ)
    ⟨inferInstance, semidirectGroup_moore B F φ⟩
  have hT1 := preliminarySpace_t1Space (groupNaturalWeight (SemidirectGroup B F φ)) hpre
  exact ⟨trivialCharacterDualFiber_isClosed B F φ hT1,
    trivialCharacterDualFiber_discrete B F φ hT1⟩

end Papers.PedersenFellMooreRanks
