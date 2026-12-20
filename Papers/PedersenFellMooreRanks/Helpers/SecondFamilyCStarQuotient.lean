module
public import Papers.PedersenFellMooreRanks.Helpers.SecondFamilyHaarCoordinates
public import Papers.PedersenFellMooreRanks.Helpers.CStarSurjectiveDual
public import Papers.PedersenFellMooreRanks.Helpers.FullGroupCStarQuotient

/-!
# The actual second-family quotient and its dual rank comparison
The split coordinates preserve the chosen Haar measures after their scalar normalization.
The resulting surjective map of the actual full group C*-algebras is compatible with
integrated inflation. Its dual pullback preserves every positive-section weight.
-/

@[expose] public section
noncomputable section
namespace Papers.PedersenFellMooreRanks
open MeasureTheory MeasureTheory.Measure
variable (m : ℕ) (h : Assumptions.second_family_parameter m)
  (k : ℕ) (hk : k.Prime) (hmk : m < k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "HG" => firstFamilyGroup m k (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr
local notation "GG" => secondFamilyGroup m h k hk hmk p hp hpk r hr
local notation "E" => secondFamilyExtraCoordinateHomeomorph m h k hk hmk p hp hpk r hr

/-- If m is positive, k is prime, m is less than k,
p is prime, p is congruent to 1 modulo k, and r has order k,
then [the inclusion of the added complex coordinate into the second-family group is
continuous](goal). -/
lemma secondFamilyExtraInclusion_continuous :
    Continuous (secondFamilyExtraInclusion m h k hk hmk p hp hpk r hr) := by
  have hc : Continuous (fun a : Multiplicative ℂ ↦ E (a, (1 : HG))) :=
    (E).continuous.comp (continuous_id.prodMk continuous_const)
  convert hc using 1
  funext a
  rfl

/-- If m is positive, k is prime, m is less than k,
p is prime, p is congruent to 1 modulo k, and r has order k,
then [the second-family element with extra coordinate a and first-family coordinate b is
the product of the inclusion of a and the section applied to b](goal). -/
lemma secondFamilyExtraCoordinate_split (a : Multiplicative ℂ) (b : HG) :
    E (a, b) = secondFamilyExtraInclusion m h k hk hmk p hp hpk r hr a *
      secondFamilySection m h k hk hmk p hp hpk r hr b := by
  have he := (secondFamilyExtraInclusion_mul_section m h k hk hmk p hp hpk r hr
    (E (a, b))).symm
  have hc : Multiplicative.ofAdd (E (a, b)).left.toAdd.2 = a := rfl
  rw [hc, secondFamilyProjection_extraCoordinate] at he
  exact he

/-- Suppose m is positive, k is prime, m is less than k,
p is prime, p is congruent to 1 modulo k, and r has order k,
and both family groups carry measurable structures equal to their Borel structures.
[There is a surjective complex-linear, multiplication- and adjoint-preserving map from the
full group C*-algebra of the second-family group to that of the first-family group, such
that composing any first-family integrated unitary representation with this map equals
the integrated representation obtained by pulling back along the group projection](goal). -/
lemma secondFamilyFullCStarQuotient_exists
    [MeasurableSpace HG] [BorelSpace HG] [MeasurableSpace GG] [BorelSpace GG] :
    ∃ P : FullGroupCStarAlgebra GG →⋆ₙₐ[ℂ] FullGroupCStarAlgebra HG,
      Function.Surjective P ∧
      ∀ π : StronglyContinuousUnitaryRepresentation.{0, 0} HG,
        (integratedForm HG π).comp P = integratedForm GG
          (fullGroupInflation (secondFamilyProjection m h k hk hmk p hp hpk r hr)
            (secondFamilyProjection_continuous m h k hk hmk p hp hpk r hr) π) := by
  let : MeasurableSpace (Multiplicative ℂ) := borel _
  let : BorelSpace (Multiplicative ℂ) := ⟨rfl⟩
  exact fullGroupCStarQuotient_of_splitHaarCoordinates (Multiplicative ℂ) E
    (secondFamilyExtraCoordinates_left_measurePreserving m h k hk hmk p hp hpk r hr
      (haar (G := Multiplicative ℂ)) (haar (G := HG)))
    (secondFamilyProjection m h k hk hmk p hp hpk r hr)
    (secondFamilyProjection_continuous m h k hk hmk p hp hpk r hr)
    (secondFamilyProjection_extraCoordinate m h k hk hmk p hp hpk r hr)
    (secondFamilyExtraInclusion m h k hk hmk p hp hpk r hr)
    (secondFamilyExtraInclusion_continuous m h k hk hmk p hp hpk r hr)
    (secondFamilySection m h k hk hmk p hp hpk r hr)
    (secondFamilySection_continuous m h k hk hmk p hp hpk r hr)
    (secondFamilyExtraCoordinate_split m h k hk hmk p hp hpk r hr)

/-- If m is positive, k is prime, m is less than k,
p is prime, p is congruent to 1 modulo k, and r has order k,
then [there is a surjective complex-linear, multiplication- and adjoint-preserving map from
the group C*-algebra of the second-family group to that of the first-family group](goal). -/
lemma secondFamilyCStarQuotient_exists :
    ∃ P : GroupAlgebra GG →⋆ₙₐ[ℂ] GroupAlgebra HG, Function.Surjective P := by
  let : MeasurableSpace HG := borel HG
  let : BorelSpace HG := ⟨rfl⟩
  let : MeasurableSpace GG := borel GG
  let : BorelSpace GG := ⟨rfl⟩
  obtain ⟨P, hP, _⟩ := secondFamilyFullCStarQuotient_exists m h k hk hmk p hp hpk r hr
  exact ⟨P, hP⟩

/-- If m is positive, k is prime, m is less than k,
p is prime, p is congruent to 1 modulo k, r has order k,
and [the second-family group C*-algebra is separable and Type I](hyp:hA) and
[the first-family group C*-algebra is separable and Type I](hyp:hB), then [the first-family
group's Fell rank is at most the second-family group's Fell rank](goal). -/
lemma secondFamilyFellRank_ge_firstFamily
    (hA : Assumptions.pin_26 (GroupAlgebra GG))
    (hB : Assumptions.pin_26 (GroupAlgebra HG)) :
    groupFellRank HG hB ≤ groupFellRank GG hA := by
  obtain ⟨P, hP⟩ := secondFamilyCStarQuotient_exists m h k hk hmk p hp hpk r hr
  exact algebraFellRank_le_of_surjective P hP hA hB

end Papers.PedersenFellMooreRanks


