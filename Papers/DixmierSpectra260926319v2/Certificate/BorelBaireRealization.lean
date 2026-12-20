module

public import Papers.DixmierSpectra260926319v2.Certificate.BaireCoordinateCode
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2BorelGraphSelector
public import Papers.DixmierSpectra260926319v2.PaperCantorBernsteinLifts

/-!
# Baire-space realizations for coordinate coding

A standard Borel representative space has a Borel image in Baire space,
using the existing named Lusin–Souslin result. After choosing such
realizations, the two lifts of a classwise equivalence admit coordinate
codes on the realized carriers.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set MeasurableSpace

local notation "Baire" => (ℕ → ℕ)

/-- Realize the given standard Borel space as a Borel subset of Baire space. -/
theorem exists_baireRealization (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] :
    ∃ A : Set Baire, MeasurableSet A ∧ Nonempty (X ≃ᵐ A) := by
  obtain ⟨f, hf, hInjective⟩ := measurable_injection_nat_bool_of_countablySeparated X
  obtain ⟨b, hb⟩ := Countable.exists_injective_nat Bool
  let F : X → Baire := fun x n => b (f x n)
  have hF : Measurable F := measurable_pi_iff.mpr fun n =>
    (measurable_of_countable b).comp ((measurable_pi_iff.mp hf) n)
  have hInj : Function.Injective F := by
    intro x y h
    apply hInjective
    funext n
    exact hb (congrFun h n)
  have hEmb := CollapseS2BorelGraphSelector.kechris1995_corollary_15_2_lusin_souslin F hF hInj
  exact ⟨range F, hEmb.measurableSet_range, ⟨hEmb.equivRange⟩⟩

/-- Both representative lifts have coordinate codes after fixing Baire
realizations. This applies to both forms of the GNS comparison. -/
theorem classwiseEquivalence_has_baireCoordinateCodes
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]
    {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
    (C : MeasurableCantorBernstein.ClasswiseBorelEquivalence P R)
    {A B : Set Baire} [StandardBorelSpace A] [StandardBorelSpace B]
    (eX : X ≃ᵐ A) (eY : Y ≃ᵐ B) :
    ∃ f : BorelRealCode.CoordinateCode (natGeneratingSequence A),
      f.decode = (fun a => (eY (C.forwardLift (eX.symm a))).val) ∧
      ∃ g : BorelRealCode.CoordinateCode (natGeneratingSequence B),
        g.decode = (fun b => (eX (C.inverseLift (eY.symm b))).val) := by
  have hF : Measurable (fun a : A => (eY (C.forwardLift (eX.symm a))).val) :=
    measurable_subtype_coe.comp
      (eY.measurable.comp (C.measurable_forwardLift.comp eX.symm.measurable))
  have hG : Measurable (fun b : B => (eX (C.inverseLift (eY.symm b))).val) :=
    measurable_subtype_coe.comp
      (eX.measurable.comp (C.measurable_inverseLift.comp eY.symm.measurable))
  obtain ⟨f, hf⟩ := BorelRealCode.CoordinateCode.exists_of_measurable
    (generateFrom_natGeneratingSequence A) hF
  obtain ⟨g, hg⟩ := BorelRealCode.CoordinateCode.exists_of_measurable
    (generateFrom_natGeneratingSequence B) hG
  exact ⟨f, hf, g, hg⟩

end Papers.DixmierSpectra260926319v2.Certificate
