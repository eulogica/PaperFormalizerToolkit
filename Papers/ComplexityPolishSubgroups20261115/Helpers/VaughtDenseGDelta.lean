module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtBasis
public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtCountableOperations
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiClosedTransform
public import Mathlib.Topology.Algebra.MulAction

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.VaughtTransforms

open Set TopologicalSpace Topology

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [BaireSpace G] [MulAction G X] [ContinuousSMul G X]

theorem dense_delta_of_dense_isOpen {U : Set G} {A : Set X} (hU : IsOpen U)
    (hUne : U.Nonempty) (hA : IsOpen A) (hAd : Dense A) : Dense (delta U A) := by
  obtain ⟨g, hg⟩ := hUne
  refine (hAd.preimage (isOpenMap_smul g)).mono fun x hx ↦ ?_
  exact not_isMeagre_of_isOpen
    (hU.inter (hA.preimage (continuous_id.smul continuous_const))) ⟨g, hg, hx⟩

theorem isGδ_dense_star_univ_of_isOpen [BaireSpace X] [SecondCountableTopology G]
    {A : Set X} (hA : IsOpen A) (hAd : Dense A) :
    IsGδ (star (univ : Set G) A) ∧ Dense (star (univ : Set G) A) := by
  let U (i : countableBasis G) : Set G := i.val
  have hU (i : countableBasis G) : IsOpen (U i) ∧ (U i).Nonempty :=
    ⟨isOpen_of_mem_countableBasis i.property, nonempty_of_mem_countableBasis i.property⟩
  have hb (V : Set G) (hV : IsOpen V) (hVne : V.Nonempty) : ∃ i, U i ⊆ V := by
    obtain ⟨v, hv⟩ := hVne
    obtain ⟨B, hB, _, hBV⟩ := (isBasis_countableBasis G).exists_subset_of_mem_open hv hV
    exact ⟨⟨B, hB⟩, hBV⟩
  have hs (x : X) : BaireMeasurableSet {g : G | g • x ∉ A} := by
    have hOpen : IsOpen {g : G | g • x ∈ A} :=
      hA.preimage (continuous_smul.comp (continuous_id.prodMk continuous_const))
    exact hOpen.baireMeasurableSet.compl
  rw [star_univ_eq_iInter_delta U A hU hb hs]
  exact ⟨IsGδ.iInter_of_isOpen fun i ↦ isOpen_delta_of_isOpen (hU i).1 hA,
    dense_iInter_of_isOpen (fun i ↦ isOpen_delta_of_isOpen (hU i).1 hA)
      (fun i ↦ dense_delta_of_dense_isOpen (hU i).1 (hU i).2 hA hAd)⟩

/-- The full-group comeagre transform preserves dense G-delta sets. -/
theorem isGδ_dense_star_univ [BaireSpace X] [SecondCountableTopology G]
    {W : Set X} (hW : IsGδ W) (hWd : Dense W) :
    IsGδ (star (univ : Set G) W) ∧ Dense (star (univ : Set G) W) := by
  obtain ⟨A, hA, rfl⟩ := hW.eq_iInter_nat
  rw [star_iInter]
  have ha n := isGδ_dense_star_univ_of_isOpen (G := G) (hA n) (hWd.mono (iInter_subset A n))
  exact ⟨IsGδ.iInter fun n ↦ (ha n).1,
    dense_iInter_of_Gδ (fun n ↦ (ha n).1) (fun n ↦ (ha n).2)⟩

end Papers.ComplexityPolishSubgroups20261115.VaughtTransforms
