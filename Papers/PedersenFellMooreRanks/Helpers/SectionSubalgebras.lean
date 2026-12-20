module
public import Papers.PedersenFellMooreRanks.Helpers.Sections
public import Mathlib.Topology.Algebra.NonUnitalStarAlgebra
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Closed ideals and hereditary section subalgebras
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

open Set
open scoped CStarAlgebra
-- @env: S2
variable (A : Type u) [NonUnitalCStarAlgebra A]

/-- For [a closed star ideal](hyp:I), [the associated nonunital star subalgebra](goal)
has exactly the same elements as the ideal. -/
def idealAsSubalgebra {A : Type u} [NonUnitalCStarAlgebra A]
    (I : ClosedStarIdeal A) : NonUnitalStarSubalgebra ℂ A where
  carrier := I.ideal
  zero_mem' := I.ideal.zero_mem
  add_mem' := I.ideal.add_mem
  mul_mem' := fun _ hy ↦ I.ideal.mul_mem_left _ _ hy
  smul_mem' := I.smul_mem
  star_mem' := fun hx ↦ I.star_mem hx

/-- For [a closed star ideal](hyp:I), [its associated nonunital star subalgebra is
closed in the norm topology](goal). -/
instance idealAsSubalgebra_closed {A : Type u} [NonUnitalCStarAlgebra A]
    (I : ClosedStarIdeal A) : IsClosed (idealAsSubalgebra I : Set A) := I.isClosed

-- @node: idealOfDualSet_exists
/-- For a C*-algebra and [a subset of its irreducible representation
classes](hyp:U), [there exists a closed star ideal consisting exactly of the elements
annihilated by every irreducible representation whose class lies outside that subset](goal). -/
lemma idealOfDualSet_exists (U : Set (AlgebraDual.{u, u} A)) :
    ∃ I : ClosedStarIdeal A, (I.ideal : Set A) =
      {a | ∀ t : AlgebraDual.{u, u} A, t ∉ U → a ∈ algebraKernel t} := by
  let K (t : AlgebraDual.{u, u} A) := TwoSidedIdeal.ker (Quotient.out t).1.ρ
  have hK (t : AlgebraDual.{u, u} A) (a : A) :
      a ∈ K t ↔ a ∈ algebraKernel t := by
    have ht : algebraKernel t = (Quotient.out t).1.kernel :=
      (congrArg algebraKernel (Quotient.out_eq t)).symm
    rw [ht]
    exact TwoSidedIdeal.mem_ker (Quotient.out t).1.ρ
  let I : TwoSidedIdeal A := ⨅ t : {t : AlgebraDual.{u, u} A // t ∉ U}, K t.1
  have hI (a : A) : a ∈ I ↔ ∀ t : AlgebraDual.{u, u} A, t ∉ U → a ∈ K t := by
    simp only [I, TwoSidedIdeal.mem_iInf]
    exact ⟨fun h t ht ↦ h ⟨t, ht⟩, fun h t ↦ h t.1 t.2⟩
  have hcarrier : (I : Set A) = ⋂ t, ⋂ (_ : t ∉ U), (K t : Set A) := by
    ext a
    simp only [mem_iInter, hI, SetLike.mem_coe]
  refine ⟨⟨I, ?_, ?_, ?_⟩, ?_⟩
  · rw [hcarrier]
    apply isClosed_iInter
    intro t
    apply isClosed_iInter
    intro _
    have hker : (K t : Set A) = {a : A | (Quotient.out t).1.ρ a = 0} := by
      ext a
      exact TwoSidedIdeal.mem_ker (Quotient.out t).1.ρ
    rw [hker]
    have hc : Continuous (Quotient.out t).1.ρ := map_continuous (Quotient.out t).1.ρ
    exact isClosed_singleton.preimage hc
  · intro a ha
    apply (hI _).mpr
    intro t ht
    have ha' := (TwoSidedIdeal.mem_ker (Quotient.out t).1.ρ).mp ((hI a).mp ha t ht)
    apply (TwoSidedIdeal.mem_ker (Quotient.out t).1.ρ).mpr
    simp only [map_star, ha', star_zero]
  · intro c a ha
    apply (hI _).mpr
    intro t ht
    have ha' := (TwoSidedIdeal.mem_ker (Quotient.out t).1.ρ).mp ((hI a).mp ha t ht)
    apply (TwoSidedIdeal.mem_ker (Quotient.out t).1.ρ).mpr
    simp only [map_smul, ha', smul_zero]
  · ext a
    simp only [SetLike.mem_coe, hI, hK, mem_ofPred_eq]

/-- For [a C*-algebra](hyp:A) and [a subset of its irreducible representation
classes](hyp:U), [the corresponding closed star ideal](goal) consists of the elements
annihilated by every irreducible representation whose class lies outside that subset. -/
noncomputable def idealOfDualSet (U : Set (AlgebraDual.{u, u} A)) : ClosedStarIdeal A :=
  Classical.choose (idealOfDualSet_exists A U) -- @realizes I(ideal corresponding to U)

-- @node: sandwichSubalgebra_laws
/-- In a C*-algebra, if [an element](hyp:a) [is positive](hyp:ha),
[the elements obtained by multiplying an arbitrary element on both sides by it contain
zero and are closed under addition, multiplication, complex scaling, and adjoints](goal). -/
lemma sandwichSubalgebra_laws (a : A) (ha : IsPositive A a) :
    (0 ∈ range (fun b : A ↦ a * b * a)) ∧
    (∀ {x y : A}, x ∈ range (fun b : A ↦ a * b * a) →
      y ∈ range (fun b : A ↦ a * b * a) → x + y ∈ range (fun b : A ↦ a * b * a)) ∧
    (∀ {x y : A}, x ∈ range (fun b : A ↦ a * b * a) →
      y ∈ range (fun b : A ↦ a * b * a) → x * y ∈ range (fun b : A ↦ a * b * a)) ∧
    (∀ (c : ℂ) {x : A}, x ∈ range (fun b : A ↦ a * b * a) →
      c • x ∈ range (fun b : A ↦ a * b * a)) ∧
    (∀ {x : A}, x ∈ range (fun b : A ↦ a * b * a) →
      star x ∈ range (fun b : A ↦ a * b * a)) := by
  have hstar : star a = a := by
    obtain ⟨b, rfl⟩ := ha
    simp only [star_mul, star_star]
  refine ⟨⟨0, by simp⟩, ?_, ?_, ?_, ?_⟩
  · rintro x y ⟨b, rfl⟩ ⟨c, rfl⟩
    exact ⟨b + c, by simp only [mul_add, add_mul]⟩
  · rintro x y ⟨b, rfl⟩ ⟨c, rfl⟩
    exact ⟨b * a * a * c, by simp only [mul_assoc]⟩
  · rintro c x ⟨b, rfl⟩
    exact ⟨c • b, by simp only [mul_smul_comm, smul_mul_assoc]⟩
  · rintro x ⟨b, rfl⟩
    exact ⟨star b, by simp only [star_mul, hstar, mul_assoc]⟩

/-- In [a C*-algebra](hyp:A), for [an element](hyp:a) that [is positive](hyp:ha),
[the sandwich subalgebra](goal) consists of all products obtained by multiplying an
arbitrary algebra element on both sides by that positive element. -/
def sandwichSubalgebra (a : A) (ha : IsPositive A a) : NonUnitalStarSubalgebra ℂ A where
  carrier := range (fun b : A ↦ a * b * a)
  zero_mem' := (sandwichSubalgebra_laws A a ha).1
  add_mem' := (sandwichSubalgebra_laws A a ha).2.1
  mul_mem' := (sandwichSubalgebra_laws A a ha).2.2.1
  smul_mem' := (sandwichSubalgebra_laws A a ha).2.2.2.1
  star_mem' := (sandwichSubalgebra_laws A a ha).2.2.2.2

-- @node: hereditarySubalgebra_exists
/-- In a C*-algebra, if [an element](hyp:a) [is positive](hyp:ha),
[there exists a closed nonunital star subalgebra whose underlying set is the norm closure
of the products obtained by multiplying arbitrary elements on both sides by it](goal). -/
lemma hereditarySubalgebra_exists (a : A) (ha : IsPositive A a) :
    ∃ S : NonUnitalStarSubalgebra ℂ A, IsClosed (S : Set A) ∧
      (S : Set A) = closure (range (fun b : A ↦ a * b * a)) := by
  exact ⟨(sandwichSubalgebra A a ha).topologicalClosure, isClosed_closure, rfl⟩

/-- In [a C*-algebra](hyp:A), for [an element](hyp:a), [the associated hereditary
subalgebra](goal) is [the norm closure of its sandwich subalgebra when the element is
positive](step:1), and [the zero subalgebra otherwise](step:2). -/
noncomputable def hereditarySubalgebra (a : A) : NonUnitalStarSubalgebra ℂ A := by
  classical
  exact if ha : IsPositive A a then (sandwichSubalgebra A a ha).topologicalClosure else ⊥

-- @node: hereditarySubalgebra_isClosed
/-- In a C*-algebra, for [any element](hyp:a), [its associated hereditary
subalgebra is closed in the norm topology](goal). -/
lemma hereditarySubalgebra_isClosed (a : A) :
    IsClosed (hereditarySubalgebra A a : Set A) := by
  classical
  unfold hereditarySubalgebra
  split
  · exact NonUnitalStarSubalgebra.isClosed_topologicalClosure _
  · rw [NonUnitalStarAlgebra.coe_bot]
    exact isClosed_singleton

/-- In [a C*-algebra](hyp:A), for [any element](hyp:a), [its associated hereditary
subalgebra is closed in the norm topology](goal). -/
instance hereditarySubalgebra_closed (a : A) :
    IsClosed (hereditarySubalgebra A a : Set A) := hereditarySubalgebra_isClosed A a

-- @node: hereditarySubalgebra_carrier
/-- In a C*-algebra, if [an element](hyp:a) [is positive](hyp:ha),
[its associated hereditary subalgebra consists exactly of the norm limits of products
obtained by multiplying arbitrary algebra elements on both sides by it](goal). -/
lemma hereditarySubalgebra_carrier (a : A) (ha : IsPositive A a) :
    (hereditarySubalgebra A a : Set A) = closure (range (fun b : A ↦ a * b * a)) := by
  classical
  rw [hereditarySubalgebra, dif_pos ha]
  rfl

-- @node: sectionSubalgebra_exists
/-- For a C*-algebra and [a positive local section at an irreducible
representation class](hyp:s), [there exists a closed nonunital star subalgebra consisting
exactly of the intersection of the ideal corresponding to the section's domain and the
hereditary subalgebra associated with its positive element](goal). -/
lemma sectionSubalgebra_exists {t : AlgebraDual.{u, u} A} (s : PositiveLocalSection A t) :
    ∃ S : NonUnitalStarSubalgebra ℂ A, IsClosed (S : Set A) ∧
      (S : Set A) = ((idealOfDualSet A s.U).ideal : Set A) ∩ (hereditarySubalgebra A s.element
        : Set A) :=
  by
  refine ⟨idealAsSubalgebra (idealOfDualSet A s.U) ⊓ hereditarySubalgebra A s.element,
    ?_, rfl⟩
  exact (idealOfDualSet A s.U).isClosed.inter (hereditarySubalgebra_isClosed A s.element)

-- @node: def:local-section-subalgebra
/-- For [a C*-algebra](hyp:A) and [a positive local section at an irreducible
representation class](hyp:s), [the local section subalgebra](goal) is the intersection
of the ideal corresponding to the section's domain and the hereditary subalgebra
associated with its positive element. -/
noncomputable def localSectionSubalgebra {t : AlgebraDual.{u, u} A}
    (s : PositiveLocalSection A t) : NonUnitalStarSubalgebra ℂ A :=
  idealAsSubalgebra (idealOfDualSet A s.U) ⊓ hereditarySubalgebra A s.element
  -- @realizes B(intersection I and closure aAa)

/-- For [a C*-algebra](hyp:A) and [a positive local section at an irreducible
representation class](hyp:s), [the local section subalgebra is closed in the norm
topology](goal). -/
instance localSectionSubalgebra_closed {t : AlgebraDual.{u, u} A}
    (s : PositiveLocalSection A t) : IsClosed (localSectionSubalgebra A s : Set A) :=
  (idealOfDualSet A s.U).isClosed.inter (hereditarySubalgebra_isClosed A s.element)

/-- In [a C*-algebra](hyp:A), [a nonunital star subalgebra](hyp:S) [is hereditary](goal)
if it contains every positive element that lies below one of its own positive elements
in the order defined by positivity of their difference. -/
def IsHereditary (S : NonUnitalStarSubalgebra ℂ A) : Prop :=
  ∀ a b : A, a ∈ S → IsPositive A a → IsPositive A b → IsPositive A (a - b) → b ∈ S

-- @node: generatedClosedIdeal_exists
/-- For a C*-algebra and [a subset of its elements](hyp:S), [there exists
a closed star ideal whose members are exactly the elements belonging to every closed
star ideal containing that subset](goal). -/
lemma generatedClosedIdeal_exists (S : Set A) :
    ∃ I : ClosedStarIdeal A, ∀ a : A, a ∈ I.ideal ↔
      ∀ J : ClosedStarIdeal A, S ⊆ (J.ideal : Set A) → a ∈ J.ideal := by
  let I : TwoSidedIdeal A :=
    ⨅ J : {J : ClosedStarIdeal A // S ⊆ (J.ideal : Set A)}, J.1.ideal
  have hI (a : A) : a ∈ I ↔
      ∀ J : ClosedStarIdeal A, S ⊆ (J.ideal : Set A) → a ∈ J.ideal := by
    simp only [I, TwoSidedIdeal.mem_iInf]
    exact ⟨fun h J hJ ↦ h ⟨J, hJ⟩, fun h J ↦ h J.1 J.2⟩
  have hcarrier : (I : Set A) =
      ⋂ J : ClosedStarIdeal A, ⋂ (_ : S ⊆ (J.ideal : Set A)), (J.ideal : Set A) := by
    ext a
    simp only [mem_iInter, hI, SetLike.mem_coe]
  refine ⟨⟨I, ?_, ?_, ?_⟩, hI⟩
  · rw [hcarrier]
    exact isClosed_iInter fun J ↦ isClosed_iInter fun _ ↦ J.isClosed
  · intro a ha
    exact (hI _).mpr fun J hJ ↦ J.star_mem ((hI a).mp ha J hJ)
  · intro c a ha
    exact (hI _).mpr fun J hJ ↦ J.smul_mem c ((hI a).mp ha J hJ)

/-- In [a C*-algebra](hyp:A), [the closed star ideal generated by](goal)
[a subset](hyp:S) is the intersection of all closed star ideals containing that subset. -/
noncomputable def generatedClosedIdeal (S : Set A) : ClosedStarIdeal A :=
  Classical.choose (generatedClosedIdeal_exists A S)

/-- In [a C*-algebra](hyp:A), [the ideal generated by an element](goal) is the smallest
closed star ideal containing [that element](hyp:a). -/
noncomputable def elementIdeal (a : A) : ClosedStarIdeal A :=
  generatedClosedIdeal A {a} -- @realizes J_a(smallest closed ideal containing a)

/-- For [a C*-algebra](hyp:A), [a nonunital star subalgebra](hyp:S), and
[a representation of the algebra on a Hilbert space](hyp:π), [the algebraic support
of the subalgebra in the representation](goal) is the complex linear span of all vectors
obtained by applying represented subalgebra elements to Hilbert space vectors. -/
noncomputable def hereditaryAlgebraicSupport (S : NonUnitalStarSubalgebra ℂ A)
    (π : HilbertRepresentation.{u, u} A) : Submodule ℂ π.H :=
  Submodule.span ℂ {ξ | ∃ b : S, ∃ η : π.H, π.ρ b.1 η = ξ}

/-- For [a C*-algebra](hyp:A), [a nonunital star subalgebra](hyp:S), and
[a representation of the algebra on a Hilbert space](hyp:π), [the closed support
of the subalgebra in the representation](goal) is the norm closure of the complex linear
span of all vectors obtained by applying represented subalgebra elements to Hilbert
space vectors. -/
noncomputable def hereditarySupport (S : NonUnitalStarSubalgebra ℂ A)
    (π : HilbertRepresentation.{u, u} A) : Submodule ℂ π.H :=
  (Submodule.span ℂ {ξ | ∃ b : S, ∃ η : π.H, π.ρ b.1 η = ξ}).topologicalClosure

/-- For [a C*-algebra](hyp:A), [a nonunital star subalgebra that is itself a
C*-algebra](hyp:S), [a Hilbert space representation of the ambient algebra](hyp:π),
and [a Hilbert space representation of the subalgebra](hyp:σ), [restriction
correspondence](goal) means that there exists a surjective complex linear isometry from
the latter representation space onto the subalgebra's closed support in the former,
intertwining the two actions of every subalgebra element. -/
def HereditaryRestrictionCorresponds (S : NonUnitalStarSubalgebra ℂ A)
    [NonUnitalCStarAlgebra S] (π : HilbertRepresentation.{u, u} A)
    (σ : HilbertRepresentation.{u, u} S) : Prop :=
  ∃ U : σ.H ≃ₗᵢ[ℂ] hereditarySupport A S π,
    ∀ (b : S) (ξ : σ.H), -- @realizes b(all elements of the hereditary algebra)
      π.ρ b.1 (U ξ).1 = (U (σ.ρ b ξ)).1

end Papers.PedersenFellMooreRanks
