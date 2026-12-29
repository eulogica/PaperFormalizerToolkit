module

public import Toolkit.Staging.FreeGroupInduction.InducedRepresentation
public import Toolkit.Staging.CStarTensorNorms.EssentialRepresentation
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Measurable dependence of the induced representation

If the operators ρ_y(g) of a family of unitary representations of the free group of infinite rank
depend measurably on y in the strong sense, then so do the operators of the induced representations
of the free group on two generators.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.FreeGroupInduction

open TopologicalSpace MeasureTheory Filter
open Toolkit.Foundations.Operator.Nuclearity

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [SeparableSpace H] {Y : Type v} [MeasurableSpace Y]

/-- [A map into a countable Hilbert sum whose coordinates are measurable](hyp:h) [is
measurable](goal). -/
theorem measurable_hilbertSum {ι : Type w} [Countable ι] {F : Y → lp (fun _ : ι ↦ H) 2}
    (h : ∀ n, @Measurable Y H _ (borel H) fun y ↦ F y n) :
    @Measurable Y (lp (fun _ : ι ↦ H) 2) _ (borel _) F := by
  classical
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  let _ : MeasurableSpace (lp (fun _ : ι ↦ H) 2) := borel _
  have : BorelSpace (lp (fun _ : ι ↦ H) 2) := ⟨rfl⟩
  have : SeparableSpace (lp (fun _ : ι ↦ H) 2) := separableSpace_hilbertSum _
  have : SecondCountableTopology (lp (fun _ : ι ↦ H) 2) :=
    UniformSpace.secondCountable_of_separable _
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset ι))
    (f := fun s y ↦ ∑ i ∈ s, lp.single 2 i (F y i)) (fun s ↦ ?_)
    (tendsto_pi_nhds.mpr fun y ↦ lp.hasSum_single (by norm_num) (F y))
  exact Finset.measurable_sum _ fun i _ ↦
    (lp.isometry_single (E := fun _ : ι ↦ H) (p := 2) i).continuous.measurable.comp (h i)

/-- [A family of operators that depends measurably on a parameter](hyp:hA), applied to [a measurable
family of vectors](hyp:hf), [is measurable](goal). -/
theorem measurable_isometry_apply {A : Y → H ≃ₗᵢ[ℂ] H} {f : Y → H}
    (hA : ∀ v, @Measurable Y H _ (borel H) fun y ↦ A y v)
    (hf : @Measurable Y H _ (borel H) f) : @Measurable Y H _ (borel H) fun y ↦ A y (f y) := by
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  have h1 : Measurable (Function.uncurry fun (v : H) (y : Y) ↦ A y v) :=
    measurable_uncurry_of_continuous_of_measurable (fun y ↦ (A y).continuous) hA
  exact h1.comp (hf.prodMk measurable_id)

/-- [The induced representations of a measurable family of representations](hyp:h) [form a
measurable family](goal). -/
theorem measurable_inducedRep {r : Y → FreeGroup ℕ →* (H ≃ₗᵢ[ℂ] H)}
    (h : ∀ g v, @Measurable Y H _ (borel H) fun y ↦ r y g v) (g : FreeGroup Bool)
    (f : lp (fun _ : ℤ ↦ H) 2) :
    @Measurable Y (lp (fun _ : ℤ ↦ H) 2) _ (borel _) fun y ↦ inducedRep (r y) g f := by
  have : SeparableSpace (lp (fun _ : ℤ ↦ H) 2) := separableSpace_hilbertSum _
  let S : Subgroup (FreeGroup Bool) :=
    { carrier := {g | (∀ f, @Measurable Y (lp (fun _ : ℤ ↦ H) 2) _ (borel _)
          fun y ↦ inducedRep (r y) g f) ∧ ∀ f, @Measurable Y (lp (fun _ : ℤ ↦ H) 2) _ (borel _)
          fun y ↦ inducedRep (r y) g⁻¹ f}
      one_mem' := by
        simp only [inv_one, map_one, Set.mem_ofPred_eq, and_self]
        exact fun f ↦ measurable_const
      mul_mem' := fun {a b} ha hb ↦ by
        refine ⟨fun f ↦ ?_, fun f ↦ ?_⟩
        · simp only [rep_mul_apply]
          exact measurable_isometry_apply ha.1 (hb.1 f)
        · simp only [mul_inv_rev, rep_mul_apply]
          exact measurable_isometry_apply hb.2 (ha.2 f)
      inv_mem' := fun {a} ha ↦ ⟨ha.2, by simpa only [inv_inv] using ha.1⟩ }
  have h1 : (⊤ : Subgroup (FreeGroup Bool)) ≤ S := by
    rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨b, rfl⟩
    cases b with
    | true =>
      refine ⟨fun f ↦ ?_, fun f ↦ ?_⟩
      · simp only [inducedRep_true]
        exact measurable_const
      · simp only [map_inv, inducedRep_true]
        exact measurable_const
    | false =>
      refine ⟨fun f ↦ measurable_hilbertSum fun n ↦ ?_,
        fun f ↦ measurable_hilbertSum fun n ↦ ?_⟩
      · simp only [inducedRep_false, diagonal_apply]
        match n with
        | Int.ofNat 0 => exact measurable_const
        | Int.ofNat (k + 1) => exact h _ _
        | Int.negSucc _ => exact measurable_const
      · have h2 (y : Y) : inducedRep (r y) (FreeGroup.of false)⁻¹ f n =
            (diagonalEntry (fun k ↦ r y (FreeGroup.of k)) n).symm (f n) := by
          rw [map_inv, inducedRep_false]
          exact blockUnitary_symm_apply _ _ f n
        simp only [h2]
        match n with
        | Int.ofNat 0 => exact measurable_const
        | Int.ofNat (k + 1) =>
          have h3 (y : Y) (x : H) : (r y (FreeGroup.of k)).symm x = r y (FreeGroup.of k)⁻¹ x := by
            rw [map_inv]
            rfl
          change @Measurable Y H _ (borel H) fun y ↦ (r y (FreeGroup.of k)).symm _
          simp only [h3]
          exact h _ _
        | Int.negSucc _ => exact measurable_const
  exact (h1 (Subgroup.mem_top g)).1 f

end Toolkit.Foundations.Operator.FreeGroupInduction
