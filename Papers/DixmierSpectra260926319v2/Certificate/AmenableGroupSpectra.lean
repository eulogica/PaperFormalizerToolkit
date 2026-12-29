module

public import Papers.DixmierSpectra260926319v2.Certificate.NuclearCollapse
public import Papers.DixmierSpectra260926319v2.Certificate.CrossedRegularShifts
public import Toolkit.Staging.NuclearCompressions.GroupAlgebra
public import Toolkit.Staging.CStarTensorNorms.LeastNorm

/-!
# The duals of countable amenable groups

The full C*-algebra of a countable amenable group has the completely positive approximation
property. The maps are given by finitely supported unit vectors of ℓ²(G) that are almost invariant
under translations, and by the state of the left regular representation at the unit vector of the
identity. No comparison of the full and the reduced algebra is needed. Hence the spectra of these
algebras that are not of type I are all isomorphic to the spectrum of the CAR algebra, by Borel
maps between the pure states.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory TopologicalSpace Set Filter Topology
open Toolkit.Tricks.Analysis.Normed Toolkit.Foundations.Operator.Nuclearity
open Toolkit.Staging.NuclearCompressions
open DiscreteFullGroupCStar
open scoped InnerProductSpace

universe u v

attribute [local instance] weakDualBorel borelSpace_weakDualBorel polishSpace_pureStateWeakStar

/-- [The state of the left regular representation at the unit vector of the identity takes the value
one at the identity and vanishes at all other elements of the group](goal). -/
theorem exists_regularState (G : Type u) [Group G] [DecidableEq G] :
    ∃ τ ∈ quasiStateSpace (MaximalGroupCStar G),
      ∀ g, τ (maximalGroupCStarUnitaryHom G g : MaximalGroupCStar G) = if g = 1 then 1 else 0 := by
  let ρ : G →* unitary (CrossedPointL2 G →L[ℂ] CrossedPointL2 G) :=
    (Unitary.linearIsometryEquiv (𝕜 := ℂ) (H := CrossedPointL2 G)).symm.toMonoidHom.comp
      (regularPointLeftShift G)
  let δ : CrossedPointL2 G := lp.single 2 (1 : G) (1 : ℂ)
  have hδ : ‖δ‖ ≤ 1 := by
    rw [lp.norm_single (by norm_num), norm_one]
  let π := (maximalGroupCStarLift G ρ).toNonUnitalStarAlgHom
  refine ⟨vectorFunctional π δ, vectorFunctional_mem π hδ, fun g ↦ ?_⟩
  change ⟪δ, regularPointLeftShift G g δ⟫_ℂ = _
  rw [lp.inner_single_left, regularPointLeftShift_apply, mul_one]
  by_cases hg : g = 1
  · rw [if_pos hg, hg, inv_one]
    have h1 : δ 1 = 1 := lp.single_apply_self (E := fun _ : G ↦ ℂ) 2 (1 : G) (1 : ℂ)
    rw [h1]
    simp
  · rw [if_neg hg]
    have h1 : δ g⁻¹ = 0 :=
      lp.single_apply_ne (E := fun _ : G ↦ ℂ) 2 (1 : G) (1 : ℂ) (inv_ne_one.mpr hg)
    rw [h1, inner_zero_right]

/-- **Almost invariant vectors**: for [a countable amenable group](hyp:hG) there are [finitely
supported unit vectors of ℓ²(G) that are almost invariant under left translations](goal). -/
theorem DiscreteGroupAmenable.exists_almostInvariant {G : Type v} [Group G] [Countable G]
    (hG : DiscreteGroupAmenable G) :
    ∃ (F : ℕ → Finset G) (w : ℕ → G → ℝ), (∀ n, ∀ x ∉ F n, w n x = 0) ∧
      (∀ n, ∑ x ∈ F n, w n x * w n x = 1) ∧
      ∀ g, Tendsto (fun n ↦ ∑ x ∈ F n, w n (g * x) * w n x) atTop (𝓝 1) := by
  classical
  obtain ⟨p, hp0, hps, hp1, hp⟩ := hG.exists_reiter
  let w (n : ℕ) (x : G) : ℝ := √(p n x⁻¹)
  have hw0 (n : ℕ) (x : G) : 0 ≤ w n x := Real.sqrt_nonneg _
  have hsq (n : ℕ) (x : G) : w n x * w n x = p n x⁻¹ := Real.mul_self_sqrt (hp0 n _)
  obtain ⟨F, hF, hw⟩ : ∃ F : ℕ → Finset G, (∀ n, ∀ x ∉ F n, w n x = 0) ∧
      ∀ n, ∑ x ∈ F n, w n x * w n x = 1 := by
    refine ⟨fun n ↦ (hps n).toFinset.map (Equiv.inv G).toEmbedding, fun n x hx ↦ ?_, fun n ↦ ?_⟩
    · have h1 : p n x⁻¹ = 0 := by
        by_contra h
        exact hx (Finset.mem_map.mpr ⟨x⁻¹, (hps n).mem_toFinset.mpr h, inv_inv x⟩)
      change √(p n x⁻¹) = 0
      rw [h1, Real.sqrt_zero]
    · rw [Finset.sum_map]
      refine Eq.trans (Finset.sum_congr rfl fun x _ ↦ ?_) ((hasSum_sum_of_ne_finset_zero
        (s := (hps n).toFinset) fun x hx ↦ ?_).unique (hp1 n))
      · change w n x⁻¹ * w n x⁻¹ = p n x
        rw [hsq, inv_inv]
      · by_contra h
        exact hx ((hps n).mem_toFinset.mpr h)
  refine ⟨F, w, hF, hw, fun g ↦ ?_⟩
  obtain ⟨δ, hδ, hpδ⟩ := hp g
  have hmain (n : ℕ) : ∃ E : Finset G, |1 - ∑ x ∈ F n, w n (g * x) * w n x| ≤
      ∑ x ∈ E, |p n (x * g⁻¹) - p n x| := by
    let E := F n ∪ (F n).map (Equiv.mulLeft g⁻¹).toEmbedding
    refine ⟨E.map (Equiv.inv G).toEmbedding, ?_⟩
    have h1 : ∑ x ∈ F n, w n (g * x) * w n x = ∑ x ∈ E, w n (g * x) * w n x :=
      Finset.sum_subset Finset.subset_union_left fun x _ hx ↦ by rw [hF n x hx, mul_zero]
    have h2 : 1 = ∑ x ∈ E, w n x * w n x := (hw n).symm.trans
      (Finset.sum_subset Finset.subset_union_left fun x _ hx ↦ by rw [hF n x hx, mul_zero])
    have h3 : 1 = ∑ x ∈ E, w n (g * x) * w n (g * x) := by
      refine (hw n).symm.trans (Eq.trans ?_ (Finset.sum_subset Finset.subset_union_right
        fun x _ hx ↦ ?_))
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        change _ = w n (g * (g⁻¹ * x)) * w n (g * (g⁻¹ * x))
        rw [mul_inv_cancel_left]
      · rw [hF n (g * x) fun h ↦ hx (Finset.mem_map.mpr ⟨g * x, h, inv_mul_cancel_left g x⟩),
          mul_zero]
    have h4 : 1 - ∑ x ∈ F n, w n (g * x) * w n x =
        ∑ x ∈ E, (w n (g * x) - w n x) ^ 2 / 2 := by
      have h5 : ∑ x ∈ E, (w n (g * x) - w n x) ^ 2 / 2 =
          (∑ x ∈ E, w n (g * x) * w n (g * x) + ∑ x ∈ E, w n x * w n x) / 2 -
            ∑ x ∈ E, w n (g * x) * w n x := by
        rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [h5, ← h2, ← h3, h1]
      ring
    rw [h4, abs_of_nonneg (Finset.sum_nonneg fun x _ ↦ by positivity), Finset.sum_map]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    change _ ≤ |p n (x⁻¹ * g⁻¹) - p n x⁻¹|
    have h6 : p n (x⁻¹ * g⁻¹) = w n (g * x) * w n (g * x) := by rw [hsq, mul_inv_rev]
    rw [h6, ← hsq n x, show w n (g * x) * w n (g * x) - w n x * w n x =
      (w n (g * x) - w n x) * (w n (g * x) + w n x) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (hw0 n (g * x)) (hw0 n x)), ← sq_abs]
    have h7 : |w n (g * x) - w n x| ≤ w n (g * x) + w n x := by
      rw [abs_le]
      constructor <;> linarith [hw0 n (g * x), hw0 n x]
    nlinarith [abs_nonneg (w n (g * x) - w n x)]
  have h1 : Tendsto (fun n ↦ 1 - ∑ x ∈ F n, w n (g * x) * w n x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hδ
    filter_upwards [hpδ] with n hn
    obtain ⟨E, hE⟩ := hmain n
    exact hE.trans (hn E)
  simpa using h1.const_sub 1

/-- **Group algebras of amenable groups**: [the full C*-algebra of a countable amenable
group](hyp:hG) [has the unital approximation property](goal). -/
theorem DiscreteGroupAmenable.unitalApproximationProperty {G : Type u} [Group G] [Countable G]
    [PartialOrder (MaximalGroupCStar G)] [StarOrderedRing (MaximalGroupCStar G)]
    (hG : DiscreteGroupAmenable G) : UnitalApproximationProperty (MaximalGroupCStar G) := by
  classical
  obtain ⟨F, w, hF, hw, hInv⟩ := hG.exists_almostInvariant
  obtain ⟨τ, hτ, hu⟩ := exists_regularState G
  have : Nontrivial (MaximalGroupCStar G) := by
    refine nontrivial_of_ne (maximalGroupCStarUnitaryHom G 1 : MaximalGroupCStar G) 0 fun h ↦ ?_
    have h1 := hu 1
    rw [h, map_zero, if_pos rfl] at h1
    exact zero_ne_one h1
  exact unitalApproximationProperty_of_almostInvariant (maximalGroupCStarUnitaryHom G)
    (maximalGroupCStar_adjoin_generators G) hτ hu F w hF hw hInv

/-- **The spectra of amenable groups**: [the spectrum of the full C*-algebra of a countable amenable
group](hyp:hG) [that is not of type I](hyp:hI) [is isomorphic to the spectrum of the CAR algebra,
with Borel lifts in both directions](goal). -/
theorem spectrumBorelEquiv_car_of_amenable {G : Type u} [Group G] [Countable G]
    (hG : DiscreteGroupAmenable G) (hI : ¬ IsTypeI (MaximalGroupCStar G)) :
    SpectrumBorelEquiv (MaximalGroupCStar G) CARAlgebra := by
  let _ := CStarAlgebra.spectralOrder (MaximalGroupCStar G)
  have := CStarAlgebra.spectralOrderedRing (MaximalGroupCStar G)
  exact spectrumBorelEquiv_car_of_nuclear hG.unitalApproximationProperty.contractive hI

/-- [The equivalence of the pure states of the full C*-algebra of a countable group](goal) reduces
to the unitary equivalence of the irreducible unitary representations of the group. -/
theorem pureState_borelReduces_unitaryDualEquivalent (G : Type) [Group G] [Countable G] :
    BorelReduces (pureStateGNSEquivalent (A := MaximalGroupCStar G))
      (UnitaryDualEquivalent (G := G)) := by
  obtain ⟨d, hd⟩ := exists_dense_seq (MaximalGroupCStar G)
  let e := unitaryDualCodeEquiv G
  refine ⟨e.symm ∘ pureStateGNSCodeMap d hd,
    e.symm.measurable.comp (measurable_pureStateGNSCodeMap d hd), fun p r ↦ ?_⟩
  rw [unitaryDualCodeEquiv_equivalent_iff, pureStateGNSEquivalent_iff_codeUnitaryEquivalent d hd]
  change _ ↔ GNSCodeUnitaryEquivalent (e (e.symm _)) (e (e.symm _))
  rw [e.apply_symm_apply, e.apply_symm_apply]

/-- **Thomas's comparison**: the unitary dual of [a countable amenable group G](hyp:hG) [is Borel
reducible to that of each countable group H](goal) for which [the full C*-algebra of H is not of
type I](hyp:hH). -/
theorem unitaryDual_borelReduces_of_amenable {G H : Type} [Group G] [Countable G] [Group H]
    [Countable H] (hG : DiscreteGroupAmenable G) (hH : ¬ IsTypeI (MaximalGroupCStar H)) :
    BorelReduces (UnitaryDualEquivalent (G := G)) (UnitaryDualEquivalent (G := H)) := by
  let _ := CStarAlgebra.spectralOrder (MaximalGroupCStar G)
  have := CStarAlgebra.spectralOrderedRing (MaximalGroupCStar G)
  exact ((unitaryDualEquivalent_borelReduces_pureState G).trans (spectrumBorelEmbeds_of_nuclear
    hG.unitalApproximationProperty.contractive hH).borelReduces).trans
      (pureState_borelReduces_unitaryDualEquivalent H)

end Papers.DixmierSpectra260926319v2.Certificate
