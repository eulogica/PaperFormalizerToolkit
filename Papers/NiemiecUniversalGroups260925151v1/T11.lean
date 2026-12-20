module

public import Papers.NiemiecUniversalGroups260925151v1.T1
public import Papers.NiemiecUniversalGroups260925151v1.T2
public import Papers.NiemiecUniversalGroups260925151v1.T10
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.ValueTruncation

/-! Strong exoticness, with the pathological witness chosen locally in the proof. -/

public section

set_option linter.unusedVariables false
set_option linter.style.openClassical false
set_option warn.classDefReducibility false
open scoped Classical

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology

variable (U : ℝ≥0∞ → ℕ → Type u) [∀ r N, AddCommGroup (U r N)]
  (v : ∀ r N, AddGroupNorm (U r N))

-- @node: boundedNormValue_homeomorph
/-- [Every normed abelian group is homeomorphic, by a map fixing every element, to the same
group equipped with its truncated norm value](goal). -/
lemma boundedNormValue_homeomorph (A : Type u) [NormedAddCommGroup A] :
    ∃ e : A ≃ₜ WithValue A (truncateValue (normAddGroupNorm A)),
      ∀ x, e x = x := by
  have hi : Isometry (α := A) (β := WithValue A (normAddGroupNorm A))
      (fun x ↦ x) := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    change ‖-x + y‖ = dist x y
    simpa only [neg_add_eq_sub, norm_sub_rev] using (dist_eq_norm x y).symm
  have hj : Isometry (α := WithValue A (normAddGroupNorm A)) (β := A)
      (fun x ↦ x) := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    exact (hi.dist_eq x y).symm
  let e₀ : A ≃ₜ WithValue A (normAddGroupNorm A) :=
    { toEquiv := Equiv.refl A
      continuous_toFun := hi.continuous
      continuous_invFun := hj.continuous }
  let e₁ : WithValue A (normAddGroupNorm A) ≃ₜ
      WithValue A (truncateValue (normAddGroupNorm A)) :=
    { toEquiv := Equiv.refl A
      continuous_toFun := (truncateValue_uniformContinuous _).continuous
      continuous_invFun := (truncateValue_uniformContinuous_inv _).continuous }
  exact ⟨e₀.trans e₁, fun _ ↦ rfl⟩

-- @node: universalFamily_denseFiniteOrder
/-- Given [the Niemiec characterization of the valued family](hyp:hc),
[a diameter parameter](hyp:r) [equal to one or infinity](hyp:hr), and
[an exponent equal to zero or at least two](hyp:hN),
[the finite-order elements are dense in the corresponding family member](goal). -/
lemma universalFamily_denseFiniteOrder
    (hc : niemiecCharacterization U v) (r : ℝ≥0∞) (hr : ValidDiameterParameter r)
    (N : ℕ) (hN : ValidExponentParameter N) :
    Dense {x : WithValue (U r N) (v r N) | IsOfFinAddOrder x} := by
  obtain ⟨A, _, p, hs, ⟨e, he⟩, _⟩ := hc r hr N hN
  have hd : Dense {x : WithValue A p | IsOfFinAddOrder x} := by
    rcases hN with hN | hN
    · exact hs.2.2.2 hN
    · have ha : ∀ x : A, N • x = 0 := by
        have hv := hs.1.2
        rw [InValuedClass, dif_pos hN] at hv
        exact hv.annihilates
      have ht : {x : WithValue A p | IsOfFinAddOrder x} = Set.univ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
          ⟨N, by omega, ha x⟩
      rw [ht]
      exact dense_univ
  apply (e.surjective.denseRange.dense_image he.continuous hd).mono
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨n, hn, by simpa only [map_nsmul, map_zero] using congrArg e hnx⟩

-- @node: universalFamily_annihilates
/-- Given [the Niemiec characterization of the valued family](hyp:hc),
[a diameter parameter](hyp:r) [equal to one or infinity](hyp:hr), and
[an exponent N at least two](hyp:hN),
[N times every element of the corresponding family member equals zero](goal). -/
lemma universalFamily_annihilates
    (hc : niemiecCharacterization U v) (r : ℝ≥0∞) (hr : ValidDiameterParameter r)
    (N : ℕ) (hN : 2 ≤ N) (x : WithValue (U r N) (v r N)) : N • x = 0 := by
  obtain ⟨A, _, p, hs, ⟨e, he⟩, _⟩ := hc r hr N (Or.inr hN)
  have hv := hs.1.2
  rw [InValuedClass, dif_pos hN] at hv
  obtain ⟨a, rfl⟩ := e.surjective x
  calc
    N • e a = e (N • a) := (map_nsmul e N a).symm
    _ = e 0 := congrArg e (hv.annihilates a)
    _ = 0 := e.map_zero

-- @node: thm:g-r-n-is-strongly-exotic
/-- Assume [the Niemiec characterization](hyp:niemiecCharacterization_of_gate),
[the Niemiec extension property](hyp:niemiecExtensionProperty_of_gate),
[existence of a nonzero pathological submeasure](hyp:pathologicalSubmeasureExists_of_gate), and
[strong exoticness of the associated submeasure groups](hyp:submeasureGroupStrongExoticity_of_gate).
For [a diameter parameter](hyp:r) [equal to one or infinity](hyp:hr) and
[an exponent equal to zero or at least two](hyp:hN), [the corresponding valued family member is
strongly exotic: every weakly continuous representation by invertible continuous complex linear
operators on a Hilbert space is trivial](goal). -/
theorem niemiecStronglyExotic
    (niemiecCharacterization_of_gate : niemiecCharacterization U v)
    (niemiecExtensionProperty_of_gate :
      niemiecExtensionProperty U v niemiecCharacterization_of_gate)
    (pathologicalSubmeasureExists_of_gate : pathologicalSubmeasureExists.{u})
    (submeasureGroupStrongExoticity_of_gate : submeasureGroupStrongExoticity.{u, v})
    (r : ℝ≥0∞) (hr : ValidDiameterParameter r) (N : ℕ) (hN : ValidExponentParameter N) :
    StronglyExotic.{u, v} (WithValue (U r N) (v r N)) := by
  classical
  obtain ⟨B, _, φ, hφ⟩ := id pathologicalSubmeasureExists_of_gate
  refine ⟨?_⟩
  intro H _ _ _ ρ hρ
  have ht : ∀ x : WithValue (U r N) (v r N), IsOfFinAddOrder x →
      ρ (Multiplicative.ofAdd x) = 1 := by
    intro x hx
    by_cases hx0 : x = 0
    · subst x
      exact ρ.map_one
    let n := addOrderOf x
    have hn : 2 ≤ n := by
      have hpos := hx.addOrderOf_pos
      have hone : addOrderOf x ≠ 1 := by simpa using hx0
      dsimp [n]
      omega
    have : NeZero n := ⟨by omega⟩
    let A := submeasureGroup φ n
    obtain ⟨hpol, hi₀, hex, hann, hsub⟩ := propertiesOfSubmeasureGroup
      pathologicalSubmeasureExists_of_gate submeasureGroupStrongExoticity_of_gate φ hφ n hn
    have : SeparableSpace A := hpol.2
    let q := truncateValue (normAddGroupNorm A)
    obtain ⟨e, he⟩ := boundedNormValue_homeomorph A
    have : SeparableSpace (WithValue A q) :=
      e.surjective.denseRange.separableSpace e.continuous
    have hclass0 : ValuedGroupClassZero A q r := by
      refine ⟨⟨inferInstance⟩, finiteExponent_classOZero q n (by omega) hann, ?_⟩
      intro _ a
      exact min_le_left _ _
    have hclass : InValuedClass A q r N := by
      unfold InValuedClass
      split_ifs with hNN
      · refine ⟨hclass0, ?_⟩
        have hd : n ∣ N := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
          (universalFamily_annihilates U v niemiecCharacterization_of_gate r hr N hNN x)
        obtain ⟨k, hk⟩ := hd
        intro a
        rw [hk, mul_comm, mul_nsmul, hann]
      · exact hclass0
    let i : ZMod n →+ WithValue A q := submeasureConstantMap φ n
    have hi : Function.Injective i := hi₀.injective
    let ei := AddMonoidHom.ofInjective hi
    let K : AddSubgroup (WithValue A q) := i.range
    have : Finite K := Finite.of_injective ei.symm ei.symm.injective
    let θ : ZMod n →+ WithValue (U r N) (v r N) := ZMod.lift n
      ⟨{ toFun := fun k : ℤ ↦ k • x
         map_zero' := zero_zsmul x
         map_add' := fun k l ↦ add_zsmul x k l }, by
        change (n : ℤ) • x = 0
        simpa only [natCast_zsmul] using addOrderOf_nsmul_eq_zero x⟩
    let f : K →+ WithValue (U r N) (v r N) := θ.comp ei.symm.toAddMonoidHom
    have hK : ExtensionClosedSubgroup q K := by
      exact (Set.toFinite (K : Set (WithValue A q))).isClosed
    have hf : ExtensionCompactRangeHom q (v r N) K f := by
      exact ⟨continuous_of_discreteTopology, (Set.finite_range f).isCompact.closure⟩
    obtain ⟨Φ, hΦ, hΦf, _⟩ := (niemiecExtensionProperty_of_gate r hr N hN
      A q hclass K f hK hf).1
    let σ : Multiplicative A →* (H ≃L[ℂ] H) := ρ.comp Φ.toMultiplicative
    have hσ : Continuous (fun a : A ↦
        ContinuousLinearMapWOT.ofCLM (σ (Multiplicative.ofAdd a)).toContinuousLinearMap) := by
      convert hρ.comp (hΦ.comp e.continuous) using 1
      funext a
      simp only [Function.comp_apply, he]
      rfl
    have hs := hex.trivial_weak H σ hσ (Multiplicative.ofAdd (i 1))
    have hθ : θ 1 = x := by
      change ZMod.lift n _ (1 : ZMod n) = x
      rw [← Int.cast_one, ZMod.lift_coe]
      exact one_zsmul x
    have hfix : Φ (i 1) = x := by
      have hh := hΦf (ei 1)
      change Φ (i 1) = θ (ei.symm (ei 1)) at hh
      simpa only [ei.symm_apply_apply, hθ] using hh
    change ρ (Multiplicative.ofAdd (Φ (i 1))) = 1 at hs
    simpa only [hfix] using hs
  have hd := universalFamily_denseFiniteOrder U v niemiecCharacterization_of_gate r hr N hN
  have hall : ∀ x : WithValue (U r N) (v r N),
      ContinuousLinearMapWOT.ofCLM (ρ (Multiplicative.ofAdd x)).toContinuousLinearMap =
      ContinuousLinearMapWOT.ofCLM (1 : H ≃L[ℂ] H).toContinuousLinearMap := by
    intro x
    exact hd.induction (P := fun y ↦
      ContinuousLinearMapWOT.ofCLM (ρ (Multiplicative.ofAdd y)).toContinuousLinearMap =
        ContinuousLinearMapWOT.ofCLM (1 : H ≃L[ℂ] H).toContinuousLinearMap)
      (fun y hy ↦ congrArg (fun T : H ≃L[ℂ] H ↦
        ContinuousLinearMapWOT.ofCLM T.toContinuousLinearMap) (ht y hy))
      (isClosed_eq hρ continuous_const) x
  intro g
  ext h
  exact congrArg (fun T : H →WOT[ℂ] H ↦ T h) (hall (Multiplicative.toAdd g))

end Papers.NiemiecUniversalGroups260925151v1
