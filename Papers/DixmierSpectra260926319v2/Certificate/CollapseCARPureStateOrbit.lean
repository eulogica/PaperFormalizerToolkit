module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSCodeEquivalence
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseCARRepresentationField

/-!
# Essential equivalence for pure-state maps into the CAR algebra

Borel GNS coding gives the fixed-Hilbert-space field needed by the
CAR representation theorem. Unitary equivalence preserves the dimension
tag, and the same coding reflects the conull conclusion back to states.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory TopologicalSpace
open Toolkit.Tricks.Analysis.Normed
open CollapseS2FixedDimensionRepresentationSpace

universe v w

private theorem gnsModel_finrank_fin (n : ℕ) : Module.finrank ℂ (GNSModel (Fin n)) = n := by
  let b : HilbertBasis (Fin n) ℂ (GNSModel (Fin n)) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  rw [Module.finrank_eq_card_basis b.toOrthonormalBasis.toBasis, Fintype.card_fin]

private theorem gnsModel_finrank_nat : Module.finrank ℂ (GNSModel ℕ) = 0 := by
  apply Module.finrank_of_not_finite
  intro h
  letI : FiniteDimensional ℂ (GNSModel ℕ) := h
  let b : HilbertBasis ℕ ℂ (GNSModel ℕ) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  exact (b.orthonormal.linearIndependent.finite : Finite ℕ).false

private theorem gnsDimension_eq_of_isometry {i j : Option ℕ}
    (U : GNSModel (GNSPositiveDimensionIndex i) ≃ₗᵢ[ℂ] GNSModel (GNSPositiveDimensionIndex j)) :
    i = j := by
  have h := U.toLinearEquiv.finrank_eq
  cases i <;> cases j
  case none.none => rfl
  case none.some n =>
    change Module.finrank ℂ (GNSModel ℕ) = Module.finrank ℂ (GNSModel (Fin (n + 1))) at h
    rw [gnsModel_finrank_nat, gnsModel_finrank_fin] at h
    exact (Nat.succ_ne_zero n h.symm).elim
  case some.none n =>
    change Module.finrank ℂ (GNSModel (Fin (n + 1))) = Module.finrank ℂ (GNSModel ℕ) at h
    rw [gnsModel_finrank_fin, gnsModel_finrank_nat] at h
    exact (Nat.succ_ne_zero n h).elim
  case some.some n m =>
    change Module.finrank ℂ (GNSModel (Fin (n + 1))) =
      Module.finrank ℂ (GNSModel (Fin (m + 1))) at h
    rw [gnsModel_finrank_fin, gnsModel_finrank_fin] at h
    exact congrArg some (Nat.succ.inj h)

private theorem gnsCodeUnitaryEquivalent_dimension {A : Type} [CStarAlgebra A]
    {π ρ : GNSIrreducibleCodeSum A} (h : GNSCodeUnitaryEquivalent π ρ) : π.1 = ρ.1 := by
  obtain ⟨U, _⟩ := h
  exact gnsDimension_eq_of_isometry U

variable {Γ : Type v} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [StandardBorelSpace Γ]
variable {X : Type w} [MeasurableSpace X] [StandardBorelSpace X] [MulAction Γ X]
variable {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicSMul Γ X μ]

local notation "PureCAR" => {f : WeakDual ℂ CARAlgebra // IsPureState f}

/-- The pure-state form of collapse for the concrete CAR algebra. -/
theorem ae_pureStateGNSEquivalent_of_car_orbit_hom [MeasurableSpace PureCAR] [BorelSpace PureCAR]
    (a : ℕ → CARAlgebra) (ha : DenseRange a) (F : X → PureCAR) (hF : Measurable F)
    (hT : DiscretePropertyT.{v, w} Γ) (hAction : Measurable (fun z : Γ × X => z.1 • z.2))
    (hPreserving : ∀ g : Γ, MeasurePreserving (fun x : X => g • x) μ μ)
    (hOrbit : ∀ (g : Γ) (x : X), pureStateGNSEquivalent (F x) (F (g • x))) :
    ∃ x₀, ∀ᵐ x ∂μ, pureStateGNSEquivalent (F x) (F x₀) := by
  letI : MeasurableSpace (Option ℕ) := ⊤
  letI : MeasurableSingletonClass (Option ℕ) := ⟨fun _ => by trivial⟩
  let H (d : Option ℕ) : Type := GNSModel (GNSPositiveDimensionIndex d)
  letI : ∀ d, NormedAddCommGroup (H d) := fun d =>
    inferInstanceAs (NormedAddCommGroup (GNSModel (GNSPositiveDimensionIndex d)))
  letI : ∀ d, InnerProductSpace ℂ (H d) := fun d =>
    inferInstanceAs (InnerProductSpace ℂ (GNSModel (GNSPositiveDimensionIndex d)))
  letI : ∀ d, CompleteSpace (H d) := fun d =>
    inferInstanceAs (CompleteSpace (GNSModel (GNSPositiveDimensionIndex d)))
  letI : ∀ d, Nontrivial (H d) := gnsPositiveDimensionModel_nontrivial
  letI : ∀ d, SecondCountableTopology (H d) := fun d => by
    letI : Countable (GNSPositiveDimensionIndex d) := by
      cases d with
      | none =>
        change Countable ℕ
        infer_instance
      | some n =>
        change Countable (Fin (n + 1))
        infer_instance
    letI := polishSpace_gnsModel (GNSPositiveDimensionIndex d)
    exact inferInstanceAs (SecondCountableTopology (GNSModel (GNSPositiveDimensionIndex d)))
  let Code := GNSIrreducibleCodeSum CARAlgebra
  let C (x : X) := pureStateGNSCodeMap a ha (F x)
  let dimension (x : X) : Option ℕ := (C x).1
  have hC : Measurable C := (measurable_pureStateGNSCodeMap a ha).comp hF
  have hTag : Measurable (fun p : Code => p.1) :=
    measurable_gnsIrreducibleCodeSum_of_fibers _ (fun _ => measurable_const)
  have hDimension : Measurable dimension := hTag.comp hC
  have hCodeOrbit (g : Γ) (x : X) : GNSCodeUnitaryEquivalent (C x) (C (g • x)) :=
    (pureStateGNSEquivalent_iff_codeUnitaryEquivalent a ha _ _).mp (hOrbit g x)
  have hInvariant (g : Γ) (x : X) : dimension (g • x) = dimension x :=
    (gnsCodeUnitaryEquivalent_dimension (hCodeOrbit g x)).symm
  have hMem (d : Option ℕ) (x : collapseDimensionSubMulAction dimension hInvariant d) :
      F x.val ∈ pureStateGNSPositiveDimensionStratum a d := by
    have hAll : F x.val ∈ ⋃ i, pureStateGNSPositiveDimensionStratum a i := by
      rw [pureStateGNSPositiveDimensionStratum_cover a ha]
      exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hAll
    have hEq : dimension x.val = i :=
      congrArg (fun p : Code => p.1) (pureStateGNSCodeMap_of_mem a ha hi)
    have hid : i = d := hEq.symm.trans x.property
    simpa only [hid] using hi
  let S (d : Option ℕ) (x : collapseDimensionSubMulAction dimension hInvariant d) :
      pureStateGNSPositiveDimensionStratum a d := ⟨F x.val, hMem d x⟩
  let Q (d : Option ℕ) (x : collapseDimensionSubMulAction dimension hInvariant d) :=
    pureStateGNSCodeAtDimension a ha d (S d x)
  let π (d : Option ℕ) (x : collapseDimensionSubMulAction dimension hInvariant d) :
      RepOn CARAlgebra (H d) := (Q d x).val
  have hQ (d : Option ℕ) (x : collapseDimensionSubMulAction dimension hInvariant d) :
      C x.val = (⟨d, Q d x⟩ : Code) :=
    pureStateGNSCodeMap_of_mem a ha (hMem d x)
  have hEval (d : Option ℕ) (b : CARAlgebra) (v : H d) :
      @Measurable (collapseDimensionSubMulAction dimension hInvariant d) (H d)
        inferInstance (borel (H d)) (fun x => π d x b v) := by
    letI : TopologicalSpace (RepOn CARAlgebra (H d)) := pointwiseSOTTopology CARAlgebra (H d)
    letI : MeasurableSpace (RepOn CARAlgebra (H d)) := borel _
    letI : BorelSpace (RepOn CARAlgebra (H d)) := ⟨rfl⟩
    letI : MeasurableSpace (H d) := borel _
    letI : BorelSpace (H d) := ⟨rfl⟩
    have hS : Measurable (S d) := (hF.comp measurable_subtype_coe).subtype_mk
    have hLocal : Measurable (Q d) := (measurable_pureStateGNSCodeAtDimension a ha d).comp hS
    exact ((continuous_pointwiseSOTEval CARAlgebra (H d) b v).measurable.comp
      measurable_subtype_coe).comp hLocal
  have hLocalOrbit (d : Option ℕ) (g : Γ)
      (x : collapseDimensionSubMulAction dimension hInvariant d) :
      ∃ U : H d ≃ₗᵢ[ℂ] H d, ∀ b v, U (π d x b v) = π d (g • x) b (U v) := by
    have h := hCodeOrbit g x.val
    change GNSCodeUnitaryEquivalent (C x.val) (C (g • x).val) at h
    rw [hQ d x, hQ d (g • x)] at h
    exact h
  let e (d : Option ℕ) : H d := gnsPositiveDimensionFirstVector d
  have he (d : Option ℕ) : ‖e d‖ = 1 := norm_gnsPositiveDimensionFirstVector d
  have hField : ∃ d, ∃ x₀ : collapseDimensionSubMulAction dimension hInvariant d,
      ∀ᵐ x ∂μ, ∃ hx : dimension x = d, ∃ W : H d ≃ₗᵢ[ℂ] H d,
        ∀ (a : CARAlgebra) (v : H d), W (π d ⟨x, hx⟩ a v) = π d x₀ a (W v) := by
    refine ae_equivalent_of_car_representation_field (Γ := Γ) (X := X)
      (ι := Option ℕ) (H := H) (μ := μ) dimension hDimension hInvariant π
      ?_ ?_ hT hAction hPreserving ?_ e ?_
    · exact fun d x => (Q d x).property
    · exact hEval
    · exact hLocalOrbit
    · exact he
  obtain ⟨d, x₀, hAlmost⟩ := hField
  refine ⟨x₀.val, ?_⟩
  filter_upwards [hAlmost] with x hx
  obtain ⟨hd, W, hW⟩ := hx
  apply (pureStateGNSEquivalent_iff_codeUnitaryEquivalent a ha _ _).mpr
  change GNSCodeUnitaryEquivalent (C x) (C x₀.val)
  rw [hQ d ⟨x, hd⟩, hQ d x₀]
  exact ⟨W, hW⟩

end Papers.DixmierSpectra260926319v2.Certificate
