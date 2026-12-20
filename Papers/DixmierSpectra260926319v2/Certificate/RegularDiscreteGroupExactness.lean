module

public import Papers.DixmierSpectra260926319v2.Certificate.RegularHilbertCovariance
public import Papers.DixmierSpectra260926319v2.Certificate.PublishedExactnessInputs

/-!
# Exactness of the reduced crossed-product functor

Use faithful Hilbert-space representations for the coefficient algebras.
The induced maps on the actual regular operator closures are specified on
the regular monomials. Kirchberg–Wassermann's quoted implication applies
to these maps and their short exact sequences.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open scoped CStarAlgebra

universe u v w

/-- A coefficient algebra, its group action and a faithful representation for
the reduced norm. The coefficient carrier is an external parameter. -/
structure FaithfulRegularSystem (Γ : Type u) (A : Type v) [Group Γ] [NonUnitalCStarAlgebra A] where
  H : Type w
  [normedAddCommGroup : NormedAddCommGroup H]
  [innerProductSpace : InnerProductSpace ℂ H]
  [completeSpace : CompleteSpace H]
  action : Γ →* (A →⋆ₙₐ[ℂ] A)
  representation : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)
  faithful : Function.Injective representation

attribute [instance] FaithfulRegularSystem.normedAddCommGroup
  FaithfulRegularSystem.innerProductSpace FaithfulRegularSystem.completeSpace

namespace FaithfulRegularSystem

variable {Γ A B : Type*} [Group Γ] [DecidableEq Γ]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The norm closure of the finite regular operator sums. -/
abbrev Algebra (s : FaithfulRegularSystem Γ A) :=
  ↥(regularHilbertOperatorClosure s.action s.representation)

/-- The operator of one coefficient supported at a single group element. -/
def monomial (s : FaithfulRegularSystem Γ A) (g : Γ) (a : A) : s.Algebra :=
  ⟨regularHilbertCoefficient s.action s.representation a * regularHilbertShift g, by
    change _ ∈ (regularHilbertFiniteRange s.action s.representation).topologicalClosure
    apply (regularHilbertFiniteRange s.action s.representation).le_topologicalClosure
    exact ⟨Finsupp.single g a, regularHilbertFiniteOperator_single s.action s.representation g a⟩⟩

/-- Coefficient maps intertwine the two actions. -/
def Equivariant (s : FaithfulRegularSystem Γ A) (t : FaithfulRegularSystem Γ B)
    (f : A →⋆ₙₐ[ℂ] B) : Prop :=
  ∀ g a, f (s.action g a) = t.action g (f a)

/-- A map of regular closures is induced by the coefficient map when it applies
that map coefficientwise to each regular monomial. -/
def IsInducedMap (s : FaithfulRegularSystem Γ A) (t : FaithfulRegularSystem Γ B)
    (f : A →⋆ₙₐ[ℂ] B) (F : s.Algebra →⋆ₙₐ[ℂ] t.Algebra) : Prop :=
  ∀ g a, F (s.monomial g a) = t.monomial g (f a)

end FaithfulRegularSystem

/-- Exactness of the reduced crossed-product functor on short exact sequences
of equivariant C*-algebra maps. All three maps act on concrete regular
operator closures from faithful coefficient representations. -/
def RegularDiscreteGroupExact (Γ : Type u) [Group Γ] [DecidableEq Γ] : Prop :=
  ∀ (I D Q : Type v)
    [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra Q]
    (sI : FaithfulRegularSystem.{u,v,w} Γ I)
    (sD : FaithfulRegularSystem.{u,v,w} Γ D)
    (sQ : FaithfulRegularSystem.{u,v,w} Γ Q)
    (i : I →⋆ₙₐ[ℂ] D) (q : D →⋆ₙₐ[ℂ] Q),
    sI.Equivariant sD i → sD.Equivariant sQ q → CStarShortExactPair i q →
      ∃ (iR : sI.Algebra →⋆ₙₐ[ℂ] sD.Algebra) (qR : sD.Algebra →⋆ₙₐ[ℂ] sQ.Algebra),
        sI.IsInducedMap sD i iR ∧ sD.IsInducedMap sQ q qR ∧ CStarShortExactPair iR qR

/-- Kirchberg and Wassermann, *Exact groups and continuous bundles of
C*-algebras*, Math. Ann. **315** (1999), 169–203, Definition on p. 170
and Theorem 5.2. This is the forward implication used in §6.2.
DOI: 10.1007/s002080050364. -/
axiom kirchbergWassermann1999_theorem_5_2_exact_regular_action_sequences
    (Γ : Type u) [Group Γ] [DecidableEq Γ] :
    CStarExact.{u,v} (ReducedRegularGroupAlgebra Γ) → RegularDiscreteGroupExact.{u,v,w} Γ

theorem sl3Integer_regularExact [DecidableEq SL3Integer] :
    RegularDiscreteGroupExact.{0,0,0} SL3Integer :=
  kirchbergWassermann1999_theorem_5_2_exact_regular_action_sequences SL3Integer
    sl3Integer_reducedGroupAlgebra_exact

#print axioms sl3Integer_regularExact

end Papers.DixmierSpectra260926319v2.Certificate
