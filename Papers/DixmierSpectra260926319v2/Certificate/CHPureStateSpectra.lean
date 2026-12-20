module

public import Papers.DixmierSpectra260926319v2.Certificate.CHPolishOrbitRealization
public import Papers.DixmierSpectra260926319v2.Certificate.GlimmMackeySmoothness
public import Mathlib.Topology.Algebra.Star.Unitary

/-!
# The CH isomorphism of ordinary C*-algebra spectra

The nonaugmentation pure-state action of the unitization is transported to
the original pure-state carrier. Its weak-star closed orbit cover and the
Glimm nonsmoothness test supply the two inputs to the paper's CH theorem.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace Toolkit.Tricks.Analysis.Normed

universe u

local notation "Pure[" B "]" => {f : WeakDual ℂ B // IsPureState f}

section

variable (A : Type u) [NonUnitalCStarAlgebra A] [SeparableSpace A]
variable [MeasurableSpace (WeakDual ℂ A)] [BorelSpace (WeakDual ℂ A)]

local notation "U" => Unitization ℂ A

/-- Realize the original GNS relation by the unitization's norm-unitary
action on the original pure-state space. -/
theorem nonempty_CHPolishOrbitRealization_pureState :
    letI : PolishSpace Pure[A] := polishSpace_pureStateWeakStar A
    Nonempty (CHPolishOrbitRealization (pureStateGNSBorelPresentation A)) := by
  let G := unitary U
  let S := unitizationNonAugmentationSubMulAction (A := A)
  let e : S ≃ₜ Pure[A] := unitizationNonAugmentationPureStateHomeomorph
  letI : PolishSpace U := polishSpace_complexUnitization
  letI : PolishSpace G := polishSpace_normUnitary
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  letI : PolishSpace Pure[A] := polishSpace_pureStateWeakStar A
  letI : MulAction G Pure[A] :=
    { smul := fun v f => e (v • e.symm f)
      one_smul := by
        intro f
        change e ((1 : G) • e.symm f) = f
        rw [one_smul, e.apply_symm_apply]
      mul_smul := by
        intro v w f
        change e ((v * w) • e.symm f) = e (v • e.symm (e (w • e.symm f)))
        rw [e.symm_apply_apply, mul_smul] }
  letI : ContinuousSMul G S := continuousSMul_unitizationNonAugmentation
  letI : ContinuousSMul G Pure[A] :=
    ⟨e.continuous.comp (continuous_fst.smul (e.symm.continuous.comp continuous_snd))⟩
  have hOrbit (f g : Pure[A]) :
      pureStateGNSEquivalent f g ↔ g ∈ MulAction.orbit G f := by
    have hSymm : pureStateGNSEquivalent f g ↔ pureStateGNSEquivalent g f :=
      ⟨pureStateGNSEquivalent_equivalence.symm, pureStateGNSEquivalent_equivalence.symm⟩
    rw [hSymm, pureStateGNSEquivalent_iff_nonaugmentation_orbit, MulAction.mem_orbit_iff]
    change (∃ v : G, v • e.symm f = e.symm g) ↔
      (∃ v : G, e (v • e.symm f) = g)
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨v, by simpa only [e.apply_symm_apply] using congrArg e hv⟩
    · rintro ⟨v, hv⟩
      exact ⟨v, e.injective (by simpa only [e.apply_symm_apply] using hv)⟩
  obtain ⟨C, hClosed, hUnion⟩ :=
    farah_proposition_7_pure_state_equivalence_closed_cover (B := A)
  let cover : ClosedOrbitCover G Pure[A] :=
    ⟨C, hClosed, fun f g => by
      rw [← hOrbit f g]
      change (f, g) ∈ {p : Pure[A] × Pure[A] | pureStateGNSEquivalent p.1 p.2} ↔ _
      rw [hUnion, Set.mem_iUnion]⟩
  exact ⟨⟨G, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, CHRetainedActionTopology.ofCover cover,
    hOrbit⟩⟩

/-- Non-type-I separability supplies nonsmoothness on the original
pure-state presentation. -/
theorem pureState_nonsmooth_of_not_isTypeI (hA : ¬ IsTypeI A) :
    letI : PolishSpace Pure[A] := polishSpace_pureStateWeakStar A
    ¬ QuotientHasBorelClassifier (pureStateGNSBorelPresentation A) := by
  letI : PolishSpace Pure[A] := polishSpace_pureStateWeakStar A
  letI : PolishSpace U := polishSpace_complexUnitization
  letI : MeasurableSpace (WeakDual ℂ U) := borel _
  letI : BorelSpace (WeakDual ℂ U) := ⟨rfl⟩
  obtain ⟨b, hb⟩ := exists_dense_seq U
  let a : ℕ → U
    | 0 => 1
    | n + 1 => b n
  have ha : DenseRange a := by
    apply Dense.mono _ hb
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩
  exact fun h => hA ((pureState_hasBorelClassifier_iff_isTypeI a ha rfl).mp h)

end

/-- The ordinary quotient-Borel spectra of any two separable non-type-I
C*-algebras are measurably isomorphic under CH. This is the mathematical
conclusion of the paper's positive-consistency corollary. -/
theorem nonempty_pureStateQuotientEquiv_of_CH
    (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [SeparableSpace A] [SeparableSpace B]
    [MeasurableSpace (WeakDual ℂ A)] [BorelSpace (WeakDual ℂ A)]
    [MeasurableSpace (WeakDual ℂ B)] [BorelSpace (WeakDual ℂ B)]
    (hA : ¬ IsTypeI A) (hB : ¬ IsTypeI B)
    (hCH : (Cardinal.continuum : Cardinal.{u}) = Cardinal.aleph 1) :
    Nonempty (Quotient (pureStateGNSSetoid A) ≃ᵐ Quotient (pureStateGNSSetoid B)) := by
  letI : PolishSpace Pure[A] := polishSpace_pureStateWeakStar A
  letI : PolishSpace Pure[B] := polishSpace_pureStateWeakStar B
  obtain ⟨left⟩ := nonempty_CHPolishOrbitRealization_pureState A
  obtain ⟨right⟩ := nonempty_CHPolishOrbitRealization_pureState B
  exact left.nonempty_quotientEquiv_of_CH right
    (pureState_nonsmooth_of_not_isTypeI A hA) (pureState_nonsmooth_of_not_isTypeI B hB) hCH

end Papers.DixmierSpectra260926319v2.Certificate