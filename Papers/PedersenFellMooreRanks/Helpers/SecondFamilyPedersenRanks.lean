module
public import Papers.PedersenFellMooreRanks.Helpers.SecondFamilyFiltration
public import Papers.PedersenFellMooreRanks.Helpers.FiniteFiltrationRanks
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryCompactRanks
public import Papers.PedersenFellMooreRanks.Helpers.FinitePedersenFellBound

/-! # 
Exact second-family Pedersen rank and the Fell upper bound

These paper-owned helpers retain the concrete second-family action and introduce no axioms.
-/

@[expose] public section
noncomputable section

namespace Papers.PedersenFellMooreRanks
open Set Ordinal
variable (m : ℕ) (h : Assumptions.second_family_parameter m)
  (k : ℕ) (hk : k.Prime) (hmk : m < k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "GA" => secondFamilyGroupAction m h k hk hmk p hp hpk r hr
local notation "GG" => secondFamilyGroup m h k hk hmk p hp hpk r hr

/-- Assuming m is positive, k is prime, m is less than k,
p is prime, p is one modulo k, and r has order k,
[the unitary dual of the second-family group contains a class of natural weight one](goal). -/
lemma secondFamily_one_weight_attained :
    ∃ q : UnitaryDual GG, groupNaturalWeight GG q = 1 := by
  let π := trivialGroupIrreducible GG
  let q : UnitaryDual GG := Quotient.mk (irreducibleGroupRepresentationSetoid GG) π
  let : FiniteDimensional ℂ π.1.H := by
    change FiniteDimensional ℂ (EuclideanSpace ℂ (ULift.{0} (Fin 1)))
    infer_instance
  refine ⟨q, ?_⟩
  rw [groupNaturalWeight_mk GG π]
  change Module.finrank ℂ (EuclideanSpace ℂ (ULift.{0} (Fin 1))) = 1
  simp

/-- Suppose m is positive, k is prime, m is less than k,
p is prime, p is one modulo k, and r has order k.
If [q has natural weight one](hyp:hq), then [its point order for the natural-weight
derivative is the finite ordinal m + 1](goal). -/
lemma secondFamilyWeightFiltration_last_pointOrder (q : UnitaryDual GG)
    (hq : groupNaturalWeight GG q = 1) :
    pointOrder (groupNaturalWeight GG) q = ((m + 1 : ℕ) : Ordinal.{1}) := by
  apply pointOrder_eq_of_finiteFiltration _ _ _
    (secondFamilyWeightFiltration_zero m h k hk hmk p hp hpk r hr)
    (secondFamilyWeightFiltration_nest m h k hk hmk p hp hpk r hr)
    (secondFamilyWeightFiltration_loc m h k hk hmk p hp hpk r hr)
    (secondFamilyWeightFiltration_seq m h k hk hmk p hp hpk r hr) (m + 1) (by omega)
  rw [secondFamilyWeightFiltration_last, show m + 1 + 1=m + 2 by omega,
    secondFamilyWeightFiltration_empty]
  exact ⟨hq, Set.notMem_empty _⟩

/-- If m is positive, k is prime, m is less than k,
p is prime, p is one modulo k, and r has order k, then
[the Pedersen rank of the second-family group is the first infinite ordinal multiplied
on the right by m + 1, followed by addition of one](goal). -/
lemma secondFamilyPedersenRank :
    groupPedersenRank GG = omega0 * ((m + 1 : ℕ) : Ordinal.{1}) + 1 := by
  have hd := secondFamilyWeightFiltration_derivative m h k hk hmk p hp hpk r hr
  have hempty : weightDerivative (groupNaturalWeight GG) ((m + 2 : ℕ) : Ordinal.{1}) = ∅ :=
    (hd (m + 2) (le_refl _)).trans (secondFamilyWeightFiltration_empty m h k hk hmk p hp hpk r hr)
  have hpre : PreliminarySpace (UnitaryDual GG) (groupNaturalWeight GG) :=
    groupDual_preliminary GG ⟨inferInstance, semidirectGroup_moore _ _ GA⟩
  change spaceRank (groupNaturalWeight GG) = _
  have hstep : m + 1 + 1 = m + 2 := by omega
  suffices hresult : spaceRank (groupNaturalWeight GG) =
      omega0 * ((m + 1 : ℕ) : Ordinal.{1}) + ((1 : ℕ) : Ordinal.{1}) by
    simpa only [Nat.cast_one] using hresult
  apply spaceRank_eq_of_last_finite_order _ (m + 1) 1
  · exact pointOrder_le_of_empty_finite_derivative _ (m + 1) (by simpa only [hstep] using hempty)
  · intro q hq
    have hmem :=
      (mem_weightDerivative_iff_le_pointOrder _ hpre q ((m + 1 : ℕ) : Ordinal.{1})).mpr hq.ge
    rw [hd (m + 1) (by omega), secondFamilyWeightFiltration_last] at hmem
    exact hmem.le
  · obtain ⟨q, hq⟩ := secondFamily_one_weight_attained m h k hk hmk p hp hpk r hr
    exact ⟨q, secondFamilyWeightFiltration_last_pointOrder m h k hk hmk p hp hpk r hr q hq, hq⟩

-- keep: Preserve secondFamilyPedersenLength as an independent law or endpoint of the draft's concrete SecondFamilyPedersenRanks model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- Under positivity of m, primality of k, m less than k,
primality of p, p congruent to one modulo k, and order k for r,
[the Pedersen length of the second-family group equals the finite ordinal m + 2](goal). -/
lemma secondFamilyPedersenLength : groupPedersenLength GG = ((m + 2 : ℕ) : Ordinal.{1}) := by
  have hd := secondFamilyWeightFiltration_derivative m h k hk hmk p hp hpk r hr
  have hstep : m + 1 + 1 = m + 2 := by omega
  rw [← hstep]
  apply spaceOrder_eq_of_last_nonempty_finite_derivative _ (m + 1)
  · exact (hd (m + 2) (le_refl _)).trans
      (secondFamilyWeightFiltration_empty m h k hk hmk p hp hpk r hr)
  · obtain ⟨q, hq⟩ := secondFamily_one_weight_attained m h k hk hmk p hp hpk r hr
    rw [hd (m + 1) (by omega), secondFamilyWeightFiltration_last]
    exact ⟨q, hq⟩

/-- Suppose m is positive, k is prime, m is less than k,
p is prime, p is one modulo k, r has order k, and
[the group algebra satisfies the paper's PIN 2.6 assumption](hyp:hA). Then
[the Fell rank of the second-family group is at most the first infinite ordinal
multiplied on the right by m, followed by addition of one](goal). -/
lemma secondFamilyFellRank_le (hA : Assumptions.pin_26 (GroupAlgebra GG)) :
    groupFellRank GG hA ≤ ((omega0 * (m : Ordinal.{1}) + 1 : Ordinal.{1}) :
      WithTop Ordinal.{1}) := by
  exact @groupFellRank_le_of_pedersenRank_le_finite_successor GG
    (secondFamilyGroupGroup m h k hk hmk p hp hpk r hr)
    (secondFamilyGroupTopology m h k hk hmk p hp hpk r hr)
    (secondFamilyGroupIsTopological m h k hk hmk p hp hpk r hr)
    (secondFamilyGroupLocallyCompact m h k hk hmk p hp hpk r hr)
    (secondFamilyGroupHausdorff m h k hk hmk p hp hpk r hr)
    (secondFamilyGroupSecondCountable m h k hk hmk p hp hpk r hr)
    (semidirectGroup_moore _ _ GA) hA m
    (secondFamilyPedersenRank m h k hk hmk p hp hpk r hr).le
end Papers.PedersenFellMooreRanks





