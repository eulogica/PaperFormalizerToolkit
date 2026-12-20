module

public import Papers.NiemiecUniversalGroups260925151v1.T3
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.CodeValues
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Recovering finite approximate extensions from the rational coded tests. -/

@[expose] public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u

open scoped NNReal ENNReal
open Filter TopologicalSpace
open scoped Topology

-- @node: SatisfiesCodedExtensionTests
/-- For [a diameter parameter](hyp:r), [an exponent parameter](hyp:N), and
[a group norm with the prescribed diameter bound](hyp:lam), [satisfying all coded
extension tests](goal) means passing every test for a finite abelian group in the
exponent class, an injective subgroup map, valid codes, and a rational tolerance
strictly between zero and one. -/
def SatisfiesCodedExtensionTests {G : Type u} [AddCommGroup G]
    (r : ℝ≥0∞) (N : ℕ) (lam : invariantValues G r) : Prop :=
  ∀ (H : Type u) [AddCommGroup H], FiniteAbelianClass H N →
    ∀ (K : AddSubgroup H) (φ : K →+ G), Function.Injective φ →
    ∀ (P : H → formalExpressions G) (hP : ValidCodes P)
      (ε : ℚ), 0 < ε → ε < 1 →
      lam ∈ codedExtensionTest r K φ P hP (ε : ℝ)

-- @node: codedExtensionParameters_of_isometry
/-- If [the subgroup map preserves distances](hyp:hφ), [the source norm is bounded
by one when the diameter parameter is one](hyp:hb), [the code family has the
required zero and positivity properties](hyp:hP), and [each code evaluates to the
source norm](hyp:heval), then [the target norm belongs to the coded extension
parameter set](goal). -/
lemma codedExtensionParameters_of_isometry {H G : Type u}
    [AddCommGroup H] [AddCommGroup G] {r : ℝ≥0∞}
    (lam : invariantValues G r) (q : AddGroupNorm H)
    (K : AddSubgroup (WithValue H q)) (φ : K →+ WithValue G lam.val)
    (hφ : Isometry φ) (hb : r = 1 → ∀ h, q h ≤ 1)
    (P : H → formalExpressions G) (hP : ValidCodes P)
    (heval : ∀ h, evaluateCode lam.val (P h) = q h) :
    lam ∈ codedExtensionParameters r K φ P hP := by
  refine ⟨q, fun h ↦ (heval h).symm, hb, ?_⟩
  intro k
  have hk := hφ.dist_eq k 0
  rw [map_zero] at hk
  change dist (φ k) (0 : WithValue G lam.val) =
    dist (k : WithValue H q) 0 at hk
  exact (congrArg (fun x : H ↦ q x) (sub_zero k.val)).symm.trans
    ((valueMetric_dist H q k.val 0).symm.trans
      (hk.symm.trans ((valueMetric_dist G lam.val (φ k) 0).trans
        (congrArg (fun x : G ↦ lam.val x) (sub_zero (φ k))))))

-- @node: approximateExtensionProperty_of_codedTests
/-- If [the group norm passes every finite coded extension test](hyp:htests), then
[it has the approximate extension property for finite groups whose norm values
belong to its set of code values](goal). -/
lemma approximateExtensionProperty_of_codedTests {G : Type u} [AddCommGroup G]
    {r : ℝ≥0∞} {N : ℕ} (lam : invariantValues G r)
    (htests : SatisfiesCodedExtensionTests r N lam) :
    ApproximateExtensionProperty lam.val r N (codeValues lam.val) := by
  classical
  intro H _ q hclass hfinite hq K φ hφ ε hε hε1
  have : Finite H := hfinite
  have hfiniteClass : FiniteAbelianClass H N := by
    refine ⟨hfinite, ?_⟩
    intro hN
    rw [InValuedClass, dif_pos hN] at hclass
    exact hclass.annihilates
  have hb : r = 1 → ∀ h, q h ≤ 1 := by
    unfold InValuedClass at hclass
    split_ifs at hclass with hN
    · exact hclass.zero_class.bounded
    · exact hclass.bounded
  obtain ⟨P, hP, heval⟩ := validCodes_of_qValued lam.val q hq
  obtain ⟨δ, hδ, hδε⟩ := exists_rat_btwn hε
  have hδpos : (0 : ℚ) < δ := by exact_mod_cast hδ
  have hδone : δ < 1 := by exact_mod_cast (hδε.trans hε1)
  have hin := codedExtensionParameters_of_isometry lam q K φ hφ hb P hP heval
  have ht := htests H hfiniteClass K φ hφ.injective P hP δ hδpos hδone
  rcases ht with hout | ⟨ψ, hψ, hc⟩
  · exact False.elim (hout hin)
  · have hcq : codedEmbeddingConditions K q lam.val φ ψ hψ (δ : ℝ) := by
      have heq : evaluatedCodeFunction lam.val P hP = (q : H → ℝ) := funext heval
      rw [heq] at hc
      exact hc
    have hce := codedEmbeddingConditions_mono K q lam.val φ ψ hψ hδε.le hcq
    obtain ⟨hi, hk⟩ :=
      codedEmbeddingConditions_almostIsometry K q lam.val φ ψ hψ hε hε1 hce
    exact ⟨ψ, hψ, hi, hk⟩

-- @node: torsion_classOZero
/-- If [every group element has finite additive order](hyp:ht), then [for every
element, the norm of its positive integer multiples divided by the multiplier
tends to zero](goal). -/
lemma torsion_classOZero {G : Type u} [AddCommGroup G]
    (p : AddGroupNorm G) (ht : IsAddTorsion G) : ClassOZero G p := by
  classical
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨m, hm, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (ht x)
  apply tendsto_bdd_div_atTop_nhds_zero
    (b := 0) (B := ∑ i ∈ Finset.range m, p (i • x))
  · exact Eventually.of_forall fun n ↦ apply_nonneg p (n • x)
  · apply Eventually.of_forall
    intro n
    rw [nsmul_eq_mod_nsmul n hx]
    exact Finset.single_le_sum (fun i _ ↦ apply_nonneg p (i • x))
      (Finset.mem_range.mpr (Nat.mod_lt n hm))
  · exact tendsto_natCast_atTop_atTop

-- @node: countableTorsion_inValuedClass
/-- For a countable abelian group, if [every element has finite additive
order](hyp:ht) and [multiplication by the exponent parameter annihilates every
element whenever that parameter is at least two](hyp:hann), then [the group with
the given norm belongs to the prescribed diameter and exponent class](goal). -/
lemma countableTorsion_inValuedClass {G : Type u} [AddCommGroup G] [Countable G]
    {r : ℝ≥0∞} {N : ℕ} (lam : invariantValues G r) (ht : IsAddTorsion G)
    (hann : 2 ≤ N → ∀ x : G, N • x = 0) : InValuedClass G lam.val r N := by
  have : Countable (WithValue G lam.val) := inferInstanceAs (Countable G)
  have hc : ValuedGroupClassZero G lam.val r :=
    ⟨⟨inferInstance⟩, torsion_classOZero lam.val ht, lam.property⟩
  unfold InValuedClass
  split_ifs with hN
  · exact ⟨hc, hann hN⟩
  · exact hc

-- @node: isometricCompletion_of_codedTests
/-- Let [a family of abelian groups indexed by diameter and exponent](hyp:U) carry
[a norm for each group](hyp:v), and assume [Niemiec's characterization of the family](hyp:hChar)
and [this family satisfies Niemiec's
approximate characterization](hyp:hc). For [a diameter parameter](hyp:r) that
[equals one or infinity](hyp:hr) and an exponent parameter that [equals zero or is
at least two](hyp:hN),
if a countable normed abelian group [is torsion](hyp:ht), [is annihilated by the
exponent whenever it is at least two](hyp:hann), and [passes every coded extension
test](hyp:htests), then [its metric completion is isometrically isomorphic, as an
additive group, to the corresponding member of the family](goal). -/
lemma isometricCompletion_of_codedTests
    (U : ℝ≥0∞ → ℕ → Type u) [∀ r N, AddCommGroup (U r N)]
    (v : ∀ r N, AddGroupNorm (U r N))
    (hChar : niemiecCharacterization U v)
    (hc : niemiecApproximateCharacterization U v hChar)
    {G : Type u} [AddCommGroup G] [Countable G]
    (r : ℝ≥0∞) (hr : ValidDiameterParameter r)
    (N : ℕ) (hN : ValidExponentParameter N)
    (lam : invariantValues G r) (ht : IsAddTorsion G)
    (hann : 2 ≤ N → ∀ x : G, N • x = 0)
    (htests : SatisfiesCodedExtensionTests r N lam) :
    Nonempty (IsometricAddEquiv (valuedCompletion G lam.val)
      (WithValue (U r N) (v r N))) := by
  have hd : DenseFiniteOrderElements G lam.val := by
    have heq : {x : WithValue G lam.val | IsOfFinAddOrder x} = Set.univ := by
      ext x
      exact iff_true_intro (ht x)
    change Dense {x : WithValue G lam.val | IsOfFinAddOrder x}
    rw [heq]
    exact dense_univ
  exact hc r hr N hN (codeValues lam.val) (admissibleValues_codeValues lam.val)
    G lam.val inferInstance (countableTorsion_inValuedClass lam ht hann)
    (qValued_codeValues lam.val) (approximateExtensionProperty_of_codedTests lam htests) hd

end Papers.NiemiecUniversalGroups260925151v1
