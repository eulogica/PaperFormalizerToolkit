module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.PowerBaseRealization
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelOperations

/-!
# The exact ambient Borel class of the first-column subgroup

The first-column projection pulls back the finitely supported sequences. It has a
continuous section obtained by repeating the chosen first-column entry within each row.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open BorelHierarchy Filter Set Topology

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [DiscreteTopology G]
  [Countable G] [Nontrivial G] {H : Type*} [Group H] [TopologicalSpace H]

/-- The literal range of `σ(H)` has exact second additive class in the product `H^ℕ`. -/
theorem nonarchSigmaRowHomInto_exactClass (eH : H ≃* (PNat → G))
    (heH : Continuous eH) (heHsymm : Continuous eH.symm) :
    IsSigma (ℕ → H) 2 (range (nonarchSigmaRowHomInto G eH)) ∧
      ¬ IsPi (ℕ → H) 2 (range (nonarchSigmaRowHomInto G eH)) := by
  let first (x : ℕ → H) (n : ℕ) : G := eH (x n) 1
  let fill (a : ℕ → G) (n : ℕ) : H := eH.symm (fun _ : PNat ↦ a n)
  let S : Set (ℕ → G) := (PowerRealization.finiteSupportPower : Subgroup (ℕ → G))
  have hCarrier : range (nonarchSigmaRowHomInto G eH) = first ⁻¹' S := by
    ext x
    rw [range_nonarchSigmaRowHomInto]
    change (∀ᶠ n : ℕ in atTop, eH (x n) 1 = 1) ↔ ∃ N : ℕ, ∀ n ≥ N, eH (x n) 1 = 1
    exact eventually_atTop
  have hFirst : Continuous first :=
    continuous_pi fun n ↦ (continuous_apply (1 : PNat)).comp (heH.comp (continuous_apply n))
  have hFill : Continuous fill :=
    continuous_pi fun n ↦ heHsymm.comp (continuous_pi fun _ ↦ continuous_apply n)
  have hSection : first ∘ fill = id := by
    funext a n
    change eH (eH.symm (fun _ : PNat ↦ a n)) 1 = a n
    rw [eH.apply_symm_apply]
  rw [hCarrier]
  refine ⟨PowerRealization.isSigma_two_finiteSupportPower.preimage hFirst, ?_⟩
  intro hPi
  have hPull := hPi.preimage hFill
  rw [preimage_preimage] at hPull
  change IsPi (ℕ → G) 2 ((first ∘ fill) ⁻¹' S) at hPull
  rw [hSection, preimage_id] at hPull
  let : PolishSpace G := inferInstance
  exact PowerRealization.not_isClosed_finiteSupportPower
    (isClosed_subgroup_of_isGδ PowerRealization.finiteSupportPower
      (CosetComplexity.isGδ_of_isPi_two hPull))

/-- The same exact class in the standard product of coefficient groups. -/
theorem nonarchSigmaRowHom_exactClass :
    IsSigma (ℕ → PNat → G) 2 (range (nonarchSigmaRowHom G)) ∧
      ¬ IsPi (ℕ → PNat → G) 2 (range (nonarchSigmaRowHom G)) := by
  simpa only [range_nonarchSigmaRowHom, range_nonarchSigmaRowHomInto, MulEquiv.refl_apply,
    nonarchSigmaCondition] using
    nonarchSigmaRowHomInto_exactClass (MulEquiv.refl (PNat → G)) continuous_id continuous_id

/-- A homeomorphic row relabeling preserves the exact class. In particular this applies
to the product homeomorphism from natural to positive child labels. -/
theorem nonarchSigmaRowHomInto_exactClass_image (eH : H ≃* (PNat → G))
    (heH : Continuous eH) (heHsymm : Continuous eH.symm)
    {Y : Type*} [TopologicalSpace Y] (e : (ℕ → H) ≃ₜ Y) :
    IsSigma Y 2 (e '' range (nonarchSigmaRowHomInto G eH)) ∧
      ¬ IsPi Y 2 (e '' range (nonarchSigmaRowHomInto G eH)) := by
  obtain ⟨hSigma, hnPi⟩ := nonarchSigmaRowHomInto_exactClass eH heH heHsymm
  constructor
  · rw [e.image_eq_preimage_symm]
    exact hSigma.preimage e.symm.continuous
  · intro hPi
    apply hnPi
    rw [← preimage_image_eq (range (nonarchSigmaRowHomInto G eH)) e.injective]
    exact hPi.preimage e.continuous

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
