module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceStageFunctorialityCoordinates

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly

open Topology
open scoped ENNReal

noncomputable section

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {limit : CountableOrdinal} (A : CofinalAssembly limit)

local instance : PolishSpace (Multiplicative A.Ambient) :=
  inferInstanceAs (PolishSpace A.Ambient)

local instance (n : ℕ) : PolishSpace (Multiplicative (A.targetBlock n)) :=
  inferInstanceAs (PolishSpace (A.targetBlock n))

variable (n : ℕ)
  {γ b : CountableOrdinal} (hγb : γ.val ≤ b.val)
  {S V : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Transport the weighted block insertion from one of its later stages to an
earlier global stage. In the chosen models the map is continuous and linear
because the two ambient evaluations are linear. -/
def insertStageCLM
    (eS : @Homeomorph S (A.blockStage n b).subgroup inferInstance (A.blockStage n b).topology)
    (eV : @Homeomorph V (A.stage γ).subgroup inferInstance (A.stage γ).topology)
    (iS : S →ₗ[ℝ] A.targetBlock n) (iV : V →ₗ[ℝ] A.Ambient)
    (hS : ∀ x, iS x = Multiplicative.toAdd (eS x).val)
    (hV : ∀ y, iV y = Multiplicative.toAdd (eV y).val) : S →L[ℝ] V := by
  let : TopologicalSpace (A.blockStage n b).subgroup := (A.blockStage n b).topology
  let : TopologicalSpace (A.blockStage n γ).subgroup := (A.blockStage n γ).topology
  let : TopologicalSpace (A.stage γ).subgroup := (A.stage γ).topology
  let h := soleckiStage_antitone (A.blockPolishRange n) γ b hγb
  let T (s : S) := eV.symm (A.insertStage n γ (PolishSubgroup.inclusion h (eS s)))
  have hiV : Function.Injective iV := fun x y hxy ↦
    eV.injective (Subtype.ext (congrArg Multiplicative.ofAdd ((hV x).symm.trans (hxy.trans (hV y)))))
  have hT (s : S) : iV (T s) = A.insertCoordinate n (iS s) := by
    rw [hV, hS]
    change Multiplicative.toAdd (eV (eV.symm _)).val = _
    rw [eV.apply_symm_apply, A.insertStage_apply]
    rfl
  exact
    { toFun := T
      map_add' := fun x y ↦ hiV (by simp only [map_add, hT])
      map_smul' := fun a x ↦ hiV (by simp only [map_smul, hT, RingHom.id_apply])
      cont := (eV.symm.continuous.comp (A.continuous_insertStage n γ)).comp
        ((PolishSubgroup.continuous_subgroup_inclusion h).comp eS.continuous) }

theorem insertStageCLM_apply
    (eS : @Homeomorph S (A.blockStage n b).subgroup inferInstance (A.blockStage n b).topology)
    (eV : @Homeomorph V (A.stage γ).subgroup inferInstance (A.stage γ).topology)
    (iS : S →ₗ[ℝ] A.targetBlock n) (iV : V →ₗ[ℝ] A.Ambient)
    (hS : ∀ x, iS x = Multiplicative.toAdd (eS x).val)
    (hV : ∀ y, iV y = Multiplicative.toAdd (eV y).val) (x : S) :
    eV (A.insertStageCLM n hγb eS eV iS iV hS hV x) =
      A.insertStage n γ (PolishSubgroup.inclusion
        (soleckiStage_antitone (A.blockPolishRange n) γ b hγb) (eS x)) := by
  let : TopologicalSpace (A.stage γ).subgroup := (A.stage γ).topology
  exact eV.apply_symm_apply _

theorem insertStageCLM_ambient
    (eS : @Homeomorph S (A.blockStage n b).subgroup inferInstance (A.blockStage n b).topology)
    (eV : @Homeomorph V (A.stage γ).subgroup inferInstance (A.stage γ).topology)
    (iS : S →ₗ[ℝ] A.targetBlock n) (iV : V →ₗ[ℝ] A.Ambient)
    (hS : ∀ x, iS x = Multiplicative.toAdd (eS x).val)
    (hV : ∀ y, iV y = Multiplicative.toAdd (eV y).val) (x : S) :
    iV (A.insertStageCLM n hγb eS eV iS iV hS hV x) = A.insertCoordinate n (iS x) := by
  rw [hV, A.insertStageCLM_apply n hγb eS eV iS iV hS hV, A.insertStage_apply, hS]
  rfl

end

end Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly
