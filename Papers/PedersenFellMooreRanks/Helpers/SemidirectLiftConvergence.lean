module
public import Papers.PedersenFellMooreRanks.Helpers.InductionContinuity
public import Papers.PedersenFellMooreRanks.Helpers.GroupDualConvergence
public import Papers.PedersenFellMooreRanks.Helpers.IntegratedIntertwiners
public import Papers.PedersenFellMooreRanks.Helpers.LittleGroupToRepresentation
public import Papers.PedersenFellMooreRanks.Helpers.SemidirectWeightSpaces
public import Papers.PedersenFellMooreRanks.Helpers.InductionEigenvectors
public import Papers.PedersenFellMooreRanks.Helpers.LittleGroupIrreducibility
public import Papers.PedersenFellMooreRanks.Helpers.ProductTrivial

/-!
# Convergent character lifts via finite stabilizer strata

The actual fixed-carrier induction coefficients converge. A constituent in the limit
character weight space gives a surjective intertwiner and therefore kernel containment.
Clamping each stratum sequence at the limit character combines the finitely many strata.
-/

@[expose] public section

universe u
namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology InnerProductSpace
variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F) (H : Subgroup F) (σ : GroupUnitaryRepresentation H)

/-- If [a sequence of characters fixed by the subgroup converges to a character fixed by that
subgroup](hyp:hz), then [every matrix coefficient of a fixed group C*-algebra element in the
induced representations converges to its coefficient in the limiting induced representation](goal),
provided the subgroup representation is finite dimensional. -/
lemma littleGroup_fullCoefficient_tendsto [FiniteDimensional ℂ σ.H]
    {z : ℕ → fixedStabilizerCharacters B F φ H} {x : fixedStabilizerCharacters B F φ H}
    (hz : Tendsto z atTop (𝓝 x))
    (a : GroupAlgebra (SemidirectGroup B F φ)) (ξ η : inducedCovariantSpace F H σ) :
    Tendsto (fun i ↦ ⟪η, (groupIntegratedRepresentation (SemidirectGroup B F φ)
      (littleGroupInduction B F φ (z i).1 H σ (z i).2)).ρ a ξ⟫_ℂ) atTop
      (𝓝 ⟪η, (groupIntegratedRepresentation (SemidirectGroup B F φ)
        (littleGroupInduction B F φ x.1 H σ x.2)).ρ a ξ⟫_ℂ) := by
  let G := SemidirectGroup B F φ
  let E := inducedCovariantSpace F H σ
  let Z : Option ℕ → fixedStabilizerCharacters B F φ H
    | none => x
    | some n => z n
  let R (i : Option ℕ) : G →* (E →L[ℂ] E) :=
    Classical.choose (littleGroupAction_exists B F φ (Z i).1 H σ (Z i).2)
  let hU (i : Option ℕ) : ∀ g, star (R i g) * R i g = 1 ∧ R i g * star (R i g) = 1 :=
    (Classical.choose_spec (littleGroupAction_exists B F φ (Z i).1 H σ (Z i).2)).1
  let hcont (i : Option ℕ) : ∀ ξ : E, Continuous (fun g ↦ R i g ξ) :=
    (Classical.choose_spec (littleGroupAction_exists B F φ (Z i).1 H σ (Z i).2)).2.1
  have hR (g : G) (v : E) : Tendsto (fun n ↦ R (some n) g v) atTop (𝓝 (R none g v)) := by
    have hop := littleGroupInduction_character_opTendsto B F φ H σ hz g
    exact ((ContinuousLinearMap.apply ℂ E v).continuous.tendsto _).comp hop
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have hc := integratedOperatorOn_full_coefficient_tendsto G E R hU hcont hR a ξ η
  exact hc


/-- If [the characters fixed by the subgroup converge](hyp:hz) and [a group C*-algebra element
acts nontrivially in the limiting induced representation](hyp:ha), then [it acts nontrivially
in every sufficiently late induced representation](goal), provided the subgroup representation
is finite dimensional. -/
lemma littleGroup_eventually_nonzero [FiniteDimensional ℂ σ.H]
    {z : ℕ → fixedStabilizerCharacters B F φ H} {x : fixedStabilizerCharacters B F φ H}
    (hz : Tendsto z atTop (𝓝 x)) (a : GroupAlgebra (SemidirectGroup B F φ))
    (ha : (groupIntegratedRepresentation (SemidirectGroup B F φ)
      (littleGroupInduction B F φ x.1 H σ x.2)).ρ a ≠ 0) :
    ∀ᶠ i in atTop, (groupIntegratedRepresentation (SemidirectGroup B F φ)
      (littleGroupInduction B F φ (z i).1 H σ (z i).2)).ρ a ≠ 0 := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : inducedCovariantSpace F H σ,
      (groupIntegratedRepresentation (SemidirectGroup B F φ)
        (littleGroupInduction B F φ x.1 H σ x.2)).ρ a ξ ≠ 0 := by
    by_contra hn
    simp only [not_exists, not_not] at hn
    apply ha
    apply ContinuousLinearMap.ext
    intro ξ
    exact hn ξ
  let η : inducedCovariantSpace F H σ := (groupIntegratedRepresentation (SemidirectGroup B F φ)
    (littleGroupInduction B F φ x.1 H σ x.2)).ρ a ξ
  have hconv := littleGroup_fullCoefficient_tendsto B F φ H σ hz a ξ η
  have hevent : ∀ᶠ i in atTop,
      ⟪η, (groupIntegratedRepresentation (SemidirectGroup B F φ)
        (littleGroupInduction B F φ (z i).1 H σ (z i).2)).ρ a ξ⟫_ℂ ≠ 0 :=
    hconv (isOpen_compl_singleton.mem_nhds (inner_self_ne_zero.mpr hξ))
  filter_upwards [hevent] with i hi
  intro hz
  apply hi
  rw [hz]
  change ⟪η, (0 : inducedCovariantSpace F H σ)⟫_ℂ = 0
  simp

/-- If [an irreducible representation lies over the character](hyp:hx) and [the subgroup fixes
that character](hyp:hH), then [there is an irreducible representation of the subgroup whose
induction acts nontrivially on every group C*-algebra element on which the original irreducible
representation acts nontrivially](goal). -/
lemma exists_littleGroup_kernel_cover
    (π : UnitaryDual (SemidirectGroup B F φ)) (x : SemidirectCharacters B F φ)
    (hx : classLiesOver B F φ π x) (hH : H ≤ semidirectStabilizer B F φ x) :
    ∃ τ : GroupIrreducibleRepresentation H,
      ∀ a : GroupAlgebra (SemidirectGroup B F φ),
        (groupIntegratedRepresentation (SemidirectGroup B F φ) (Quotient.out π).1).ρ a ≠ 0 →
          (groupIntegratedRepresentation (SemidirectGroup B F φ)
            (littleGroupInduction B F φ x H τ.1 hH)).ρ a ≠ 0 := by
  let G := SemidirectGroup B F φ
  obtain ⟨τ, U, hU, hχ⟩ := semidirect_exists_weight_constituent B F φ
    (Quotient.out π) x hx H hH
  obtain ⟨T, hTne, hT⟩ := exists_nonzero_littleGroup_to_representation B F φ x H hH τ
    (Quotient.out π).1 U hU hχ
  let ρ := littleGroupInduction B F φ x H τ.1 hH
  let : FiniteDimensional ℂ τ.1.H := finiteGroupUnitary_finiteDimensional τ.1 τ.2
  let : FiniteDimensional ℂ ρ.H := inducedCovariantSpace_finiteDimensional F H τ.1
  have hsurj := unitaryIntertwiner_surjective_of_nonzero G ρ (Quotient.out π).1
    (Quotient.out π).2 T hT hTne
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  refine ⟨τ, ?_⟩
  intro a ha
  exact integratedForm_nonzero_of_quotient_intertwiner G ρ (Quotient.out π).1 T hT hsurj a ha

/-- If [an irreducible representation class lies over a character](hyp:hx) and [a sequence of
characters converges to that character](hyp:hz), then [one can choose an irreducible representation
class over each character in the sequence so that the chosen classes converge to the prescribed
class](goal). -/
lemma semidirect_exists_convergent_liesOver_lifts
    (π : UnitaryDual (SemidirectGroup B F φ))
    (z : ℕ → SemidirectCharacters B F φ) (x : SemidirectCharacters B F φ)
    (hx : classLiesOver B F φ π x) (hz : Tendsto z atTop (𝓝 x)) :
    ∃ q : ℕ → UnitaryDual (SemidirectGroup B F φ),
      (∀ i, classLiesOver B F φ (q i) (z i)) ∧ Tendsto q atTop (𝓝 π) := by
  classical
  let G := SemidirectGroup B F φ
  let K := semidirectStabilizer B F φ x
  have hchoices (H : Subgroup F) : ∃ τ : GroupIrreducibleRepresentation H,
      ∀ (hH : H ≤ K) (a : GroupAlgebra G),
        (groupIntegratedRepresentation G (Quotient.out π).1).ρ a ≠ 0 →
        (groupIntegratedRepresentation G (littleGroupInduction B F φ x H τ.1 hH)).ρ a ≠ 0 := by
    by_cases hH : H ≤ K
    · obtain ⟨τ, hτ⟩ := exists_littleGroup_kernel_cover B F φ H π x hx hH
      exact ⟨τ, fun _ ↦ hτ⟩
    · exact ⟨productTrivialIrreducible H, fun h ↦ (hH h).elim⟩
  choose τ hτ using hchoices
  let Hi (i : ℕ) := semidirectStabilizer B F φ (z i)
  let r (i : ℕ) : GroupIrreducibleRepresentation G :=
    ⟨littleGroupInduction B F φ (z i) (Hi i) (τ (Hi i)).1 le_rfl,
      littleGroupInduction_irreducible B F φ (z i) (τ (Hi i))⟩
  let q (i : ℕ) : UnitaryDual G := Quotient.mk _ (r i)
  refine ⟨q, ?_, ?_⟩
  · intro i
    apply (classLiesOver_mk_iff B F φ (r i) (z i)).mpr
    exact littleGroupInduction_has_eigenvector B F φ (z i) (Hi i) (τ (Hi i)).1
      (τ (Hi i)).2.1 le_rfl
  · apply groupDual_tendsto_of_eventually_nonzero G q π
    intro a ha
    have hstratum (H : Subgroup F) : ∀ᶠ i in atTop,
        H ≤ K → Hi i = H → (groupIntegratedRepresentation G (r i).1).ρ a ≠ 0 := by
      by_cases hH : H ≤ K
      · let y (i : ℕ) : fixedStabilizerCharacters B F φ H :=
          if h : Hi i = H then ⟨z i, by rw [← h]⟩ else ⟨x, hH⟩
        have hy : Tendsto (fun i ↦ (y i).1) atTop (𝓝 x) := by
          intro V hV
          change ∀ᶠ i in atTop, (y i).1 ∈ V
          filter_upwards [hz hV] with i hi
          dsimp only [y]
          split_ifs
          · exact hi
          · exact mem_of_mem_nhds hV
        have hy' : Tendsto y atTop (𝓝 (⟨x, hH⟩ : fixedStabilizerCharacters B F φ H)) :=
          tendsto_subtype_rng.mpr hy
        let : FiniteDimensional ℂ (τ H).1.H := finiteGroupUnitary_finiteDimensional (τ H).1 (τ H).2
        have he := littleGroup_eventually_nonzero B F φ H (τ H).1 hy' a (hτ H hH a ha)
        filter_upwards [he] with i hi _ hiH
        have hyi : (y i).1 = z i := by simp only [y, dif_pos hiH]
        have hr : (r i).1 = littleGroupInduction B F φ (y i).1 H (τ H).1 (y i).2 := by
          dsimp only [r]
          subst H
          simp only [hyi]
        rwa [hr]
      · exact Filter.Eventually.of_forall (fun _ h ↦ (hH h).elim)
    filter_upwards [Filter.eventually_all.mpr hstratum,
      semidirectStabilizer_eventually_le B F φ hz] with i hi hHi
    exact (groupKernelOpen_mk_iff G (r i) a).mpr (hi (Hi i) hHi rfl)


end Papers.PedersenFellMooreRanks
