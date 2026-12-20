module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BaireRestriction
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Sequences

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Function Filter Set Topology TopologicalSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [PolishSpace G] [ContinuousMul G]

/-- The inverse has a closed graph when multiplication is continuous. Its
first projection is injective, so the inverse is Borel by Lusin–Souslin. -/
theorem measurable_inv_of_polish_continuousMul :
    @Measurable G G (borel G) (borel G) (fun x : G ↦ x⁻¹) := by
  let K : Set (G × G) := {q | q.1 * q.2 = 1}
  have hK : IsClosed K := isClosed_eq continuous_mul continuous_const
  let : PolishSpace K := hK.polishSpace
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let p : K → G := fun y ↦ y.val.1
  have hp : Continuous p := continuous_fst.comp continuous_subtype_val
  have hpInj : Injective p := by
    intro x y h
    apply Subtype.ext
    refine Prod.ext h ?_
    have hx : x.val.2 = x.val.1⁻¹ := eq_inv_of_mul_eq_one_right x.property
    have hy : y.val.2 = y.val.1⁻¹ := eq_inv_of_mul_eq_one_right y.property
    exact hx.trans ((congrArg Inv.inv h).trans hy.symm)
  let s (x : G) : K := ⟨(x, x⁻¹), mul_inv_cancel x⟩
  have hs : Measurable s := (hp.measurableEmbedding hpInj).measurable_comp_iff.mp measurable_id
  have hp₂ : Measurable (fun y : K ↦ y.val.2) :=
    (continuous_snd.comp continuous_subtype_val).measurable
  exact hp₂.comp hs

/-- In a Polish topology on a group, joint continuity of multiplication
implies continuity of inversion. -/
theorem continuous_inv_of_polish_continuousMul : Continuous (fun x : G ↦ x⁻¹) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  obtain ⟨C, hC, hDense, hInvC⟩ := exists_dense_isGδ_continuousOn_of_measurable
    (measurable_inv_of_polish_continuousMul (G := G))
  have hOne : Tendsto (fun x : G ↦ x⁻¹) (𝓝 1) (𝓝 1) := by
    apply tendsto_nhds_iff_seq_tendsto.mpr
    intro u hu
    change Tendsto (fun n ↦ (u n)⁻¹) atTop (𝓝 1)
    have hEach (n : ℕ) : ∀ᶠ a in residual G, u n * a ∈ C :=
      residual_of_dense_Gδ (hC.preimage (continuous_const_mul (u n)))
        (hDense.preimage (isOpenMap_mul_left (u n)))
    have hBase : ∀ᶠ a in residual G, a ∈ C := residual_of_dense_Gδ hC hDense
    have hAll : ∀ᶠ a in residual G, a ∈ C ∧ ∀ n, u n * a ∈ C :=
      hBase.and (eventually_countable_forall.mpr hEach)
    obtain ⟨a, ha, huC⟩ := (dense_of_mem_residual hAll).nonempty
    have haT : Tendsto (fun n ↦ u n * a) atTop (𝓝 a) := by
      simpa only [Function.comp_def, one_mul] using ((continuous_mul_const a).tendsto 1).comp hu
    have haTC : Tendsto (fun n ↦ u n * a) atTop (𝓝[C] a) :=
      tendsto_nhdsWithin_iff.mpr ⟨haT, Eventually.of_forall huC⟩
    have haInv : Tendsto (fun n ↦ (u n * a)⁻¹) atTop (𝓝 (a⁻¹)) :=
      (hInvC a ha).tendsto.comp haTC
    have hT : Tendsto (fun n ↦ a * (u n * a)⁻¹) atTop (𝓝 (a * a⁻¹)) :=
      tendsto_const_nhds.mul haInv
    simpa only [comp_apply, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul] using hT
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto (fun y : G ↦ y⁻¹) (𝓝 x) (𝓝 (x⁻¹))
  have hShift : Tendsto (fun y ↦ x⁻¹ * y) (𝓝 x) (𝓝 1) := by
    simpa only [inv_mul_cancel] using (continuous_const_mul x⁻¹).tendsto x
  have h := (hOne.comp hShift).mul (tendsto_const_nhds (x := x⁻¹))
  simpa only [comp_apply, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one, one_mul] using h

/-- Polish groups can equivalently be defined using joint continuity of
multiplication alone. -/
theorem isTopologicalGroup_of_polish_continuousMul : IsTopologicalGroup G where
  toContinuousMul := inferInstance
  toContinuousInv := ⟨continuous_inv_of_polish_continuousMul⟩

end Papers.ComplexityPolishSubgroups20261115
