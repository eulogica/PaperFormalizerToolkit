module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.AutomaticContinuity
public import Papers.ComplexityPolishSubgroups20261115.Foundations.AutomaticContinuityStatement
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BaireRestriction
public import Papers.ComplexityPolishSubgroups20261115.Foundations.GenericPotentialPointclass
public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishGDeltaSubspace
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CosetOpenCriterion
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CosetOrbitPointclasses

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology TopologicalSpace MeasureTheory

universe u v

/-- The registered published automatic-continuity theorem in its exact stated form. -/
-- @node: thm:kechris-automatic-continuity
theorem kechris_automatic_continuity : Literature.Kechris910Statement.{u, v} :=
  Literature.kechrisAutomaticContinuity

/-- The comeager continuity restriction used in the second-level additive criterion. -/
-- @node: lem:criterion-baire-continuity
lemma borel_continuousOn_residual {X : Type u} {Y : Type v}
    [TopologicalSpace X] [BaireSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hf : Measurable f) :
    ∃ C : Set X, IsGδ C ∧ Dense C ∧ ContinuousOn f C :=
  exists_dense_isGδ_continuousOn_of_measurable hf

/-- In the original topology the orbit relation restricted to the resulting dense Gδ
subspace belongs to the same pointclass. -/
-- @node: lem:hkl-comeager-continuity
lemma hkl_comeager_restriction {G : Type v} {X : Type u} [Group G] [tX : TopologicalSpace X]
    [pX : PolishSpace X] [MulAction G X] (Γ : PolishPointclass.{u})
    (hPotential : @PolishPointclass.Potential Γ X (borel X) (MulAction.orbitRel G X)) :
    ∃ W : Set X, IsGδ W ∧ Dense W ∧
      Γ.Holds (W × W) inferInstance
        (PolishPointclass.graph (Setoid.comap Subtype.val (MulAction.orbitRel G X))) := by
  obtain ⟨t, hPolish, hBorel, hGraph⟩ := hPotential
  let : TopologicalSpace X := tX
  let : PolishSpace X := pX
  have hId := PotentialComplexity.measurable_identity_of_borel_eq tX t hBorel
  have hBaire : @BaireSpace X tX := inferInstance
  have hCountable : @SecondCountableTopology X t := hPolish.toSecondCountableTopology
  obtain ⟨W, hWG, hWD, hCont⟩ := @exists_dense_isGδ_continuousOn_of_measurable
    X X tX t hBaire hCountable (@borel X tX) (@borel X t)
    (@BorelSpace.mk X tX (@borel X tX) rfl) (@BorelSpace.mk X t (@borel X t) rfl) (@id X) hId
  let : PolishSpace W := polishSpace_of_isGDelta hWG
  let tW : TopologicalSpace W := inferInstance
  have hVal : @Continuous W X tW t Subtype.val :=
    @ContinuousOn.domRestrict X X tX t (@id X) W hCont
  have hTarget : @PolishSpace (X × X) (@instTopologicalSpaceProd X X t t) := by
    let : TopologicalSpace X := t
    let : PolishSpace X := hPolish
    infer_instance
  refine ⟨W, hWG, hWD, ?_⟩
  have hProd := @Continuous.prodMap X X W W t t tW tW _ _ hVal hVal
  exact Γ.preimage inferInstance hTarget hProd hGraph

/-- The actual quotient of a potentially open coset relation is countable. -/
-- @node: lem:potential-open-countably-many-classes
lemma potential_open_countably_many_classes {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G]
    (H : Subgroup G) (hPotential : PotentialComplexity.Sigma 1 (CosetComplexity.relation H)) :
    Countable (G ⧸ H) :=
  CosetComplexity.countable_quotient_of_potentialOpen H hPotential

/-- A Borel predicate can be encoded by one measurable Boolean coordinate. -/
private theorem measurable_coset_coordinate {X : Type*} [MeasurableSpace X] {P : X → Prop}
    [DecidablePred P] (hP : MeasurableSet {x | P x}) : Measurable (fun x ↦ decide (P x)) := by
  apply measurable_to_countable'
  intro b
  cases b with
  | false =>
    change MeasurableSet {x | decide (P x) = false}
    rw [show {x | decide (P x) = false} = {x | P x}ᶜ by ext x; simp]
    exact hP.compl
  | true =>
    change MeasurableSet {x | decide (P x) = true}
    simpa only [decide_eq_true_eq] using hP

/-- In the coset case, potential Π₂ implies Borel reducibility to equality on Cantor space.
The potential Π₂ criterion gives a closed subgroup, whose cosets are separated by their
open-basis intersection codes. -/
-- @node: lem:potential-pi2-smoothness
lemma potential_pi2_smoothness {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] (H : PolishSubgroup G)
    (hPotential : PotentialComplexity.Pi 2 (CosetComplexity.relation H.subgroup)) :
    ∃ c : G → ℕ → Bool, @Measurable G (ℕ → Bool) (borel G) (borel _) c ∧
      ∀ x y : G, (x, y) ∈ CosetComplexity.relation H.subgroup ↔ c x = c y := by
  classical
  have hClosed := (CosetComplexity.potentialPiTwo_iff_isClosed H).mp hPotential
  obtain ⟨B, hBasis⟩ := exists_seq_basis G
  let C (x : G) : Set G := {z | x⁻¹ * z ∈ H.subgroup}
  have hC (x : G) : IsClosed (C x) :=
    hClosed.preimage (continuous_const.mul continuous_id : Continuous (fun z : G ↦ x⁻¹ * z))
  let hit (n : ℕ) (x : G) := ∃ z ∈ B n, z ∈ C x
  have hOpen (n : ℕ) : IsOpen {x | hit n x} := by
    have hn := hBasis.isOpen (mem_range_self n)
    have he : {x | hit n x} = ⋃ h : H.subgroup, (fun x : G ↦ x * (h : G)) ⁻¹' B n := by
      ext x
      constructor
      · rintro ⟨z, hzB, hzC⟩
        refine mem_iUnion.mpr ⟨⟨x⁻¹ * z, hzC⟩, ?_⟩
        change x * (x⁻¹ * z) ∈ B n
        simpa only [mul_inv_cancel_left] using hzB
      · intro hx
        obtain ⟨h, hh⟩ := mem_iUnion.mp hx
        refine ⟨x * (h : G), hh, ?_⟩
        change x⁻¹ * (x * (h : G)) ∈ H.subgroup
        simpa only [inv_mul_cancel_left] using h.property
    rw [he]
    exact isOpen_iUnion fun h ↦ hn.preimage (continuous_id.mul continuous_const)
  let code (x : G) (n : ℕ) := decide (hit n x)
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  refine ⟨code, ?_, ?_⟩
  · rw [← BorelSpace.measurable_eq (α := ℕ → Bool)]
    exact measurable_pi_lambda _ fun n ↦ measurable_coset_coordinate (hOpen n).measurableSet
  intro x y
  constructor
  · intro hxy
    change x⁻¹ * y ∈ H.subgroup at hxy
    have hyx : y⁻¹ * x ∈ H.subgroup := by
      simpa only [mul_inv_rev, inv_inv] using H.subgroup.inv_mem hxy
    have hEq : C x = C y := by
      ext z
      change x⁻¹ * z ∈ H.subgroup ↔ y⁻¹ * z ∈ H.subgroup
      exact ⟨fun hz ↦ by simpa only [mul_assoc, mul_inv_cancel_left] using H.subgroup.mul_mem hyx hz,
        fun hz ↦ by simpa only [mul_assoc, mul_inv_cancel_left] using H.subgroup.mul_mem hxy hz⟩
    funext n
    change decide (∃ z ∈ B n, z ∈ C x) = decide (∃ z ∈ B n, z ∈ C y)
    rw [hEq]
  · intro hEq
    by_contra hxy
    have hy : y ∈ (C x)ᶜ := hxy
    obtain ⟨U, ⟨n, rfl⟩, hyB, hSub⟩ :=
      hBasis.exists_subset_of_mem_open hy (hC x).isOpen_compl
    have hyC : y ∈ C y := by
      change y⁻¹ * y ∈ H.subgroup
      simp
    have hyTrue : code y n = true := decide_eq_true ⟨y, hyB, hyC⟩
    have hxTrue : code x n = true := (congrFun hEq n).trans hyTrue
    obtain ⟨z, hzB, hzC⟩ : hit n x := of_decide_eq_true hxTrue
    exact (hSub hzB) hzC

end Papers.ComplexityPolishSubgroups20261115
