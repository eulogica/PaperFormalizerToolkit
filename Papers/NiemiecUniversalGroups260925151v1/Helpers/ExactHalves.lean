module

public import Papers.NiemiecUniversalGroups260925151v1.T1
public import Papers.NiemiecUniversalGroups260925151v1.T2
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.HalfExtension
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Analysis.Normed.Group.Subgroup

/-! Finite-order exact halves in the exponent-zero universal groups. -/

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

/-- Assume [the family of valued groups satisfies Niemiec's
characterization](hyp:niemiecCharacterization_of_gate)
and [Niemiec's extension property](hyp:niemiecExtensionProperty_of_gate). For
[a diameter parameter](hyp:r) [equal to one or infinity](hyp:hr) and
[an element of finite additive order in the characterized exponent-zero group](hyp:ha),
[there is an element of finite additive order in the same group whose double is the
original element and whose value is half the original value](goal). -/
lemma exactHalves
    (niemiecCharacterization_of_gate : niemiecCharacterization U v)
    (niemiecExtensionProperty_of_gate :
      niemiecExtensionProperty U v niemiecCharacterization_of_gate)
    (r : ℝ≥0∞) (hr : ExactHalvesDiameterParameter r)
    (a : rootGroup U v niemiecCharacterization_of_gate r)
      -- @realizes a(element of the characterized exponent-zero universal group)
    (ha : IsOfFinAddOrder a) : -- @realizes a(finite order, including zero)
    ∃ b : rootGroup U v niemiecCharacterization_of_gate r,
      -- @realizes b(finite-order exact half in the same characterized group)
      IsOfFinAddOrder b ∧ 2 • b = a ∧ v r 0 b = v r 0 a / 2 :=
      by
  classical
  by_cases ha0 : a = 0
  · subst a
    refine ⟨0, IsOfFinAddOrder.zero, by simp, ?_⟩
    change v r 0 (0 : U r 0) = v r 0 (0 : U r 0) / 2
    simp
  have hvbound : r = 1 → ∀ x : U r 0, v r 0 x ≤ 1 := by
    intro hr1 x
    obtain ⟨B, _, pB, hs, ⟨e, he⟩, _⟩ :=
      niemiecCharacterization_of_gate r hr 0 (Or.inl rfl)
    have hb : ValuedGroupClassZero B pB r := by
      simpa only [InValuedClass, show ¬ 2 ≤ (0 : ℕ) by omega, ↓reduceDIte]
        using hs.1.2
    obtain ⟨y, hy⟩ := e.surjective x
    have hv : v r 0 (e y) = pB y := by
      exact he.norm_map_of_map_zero e.map_zero y
    rw [← hy, hv]
    exact hb.bounded hr1 y
  let K : AddSubgroup (WithValue (U r 0) (v r 0)) :=
    AddSubgroup.zmultiples a
  have : Finite K := ha.finite_zmultiples.to_subtype
  let p : AddGroupNorm K :=
    { toFun := fun x ↦ v r 0 x.val
      map_zero' := by change v r 0 (0 : U r 0) = 0; simp
      neg' := fun x ↦ map_neg_eq_map (v r 0) x.val
      add_le' := fun x y ↦ map_add_le_add (v r 0) x.val y.val
      eq_zero_of_map_eq_zero' := fun x hx ↦ Subtype.ext (eq_zero_of_map_eq_zero (v r 0) hx) }
  let aK : K := ⟨a, AddSubgroup.mem_zmultiples a⟩
  have haK : aK ≠ 0 := fun h ↦ ha0 (congrArg Subtype.val h)
  obtain ⟨q, hqbound, hqeven, hqt⟩ := halfExtension_bounded_value p aK haK r
    (fun hr1 x ↦ hvbound hr1 x.val)
  let H := HalfExtension aK
  have : Finite (WithValue H q) := inferInstanceAs (Finite H)
  let i : K →+ WithValue H q := halfEven aK
  have hi : Function.Injective i := by
    intro x y h
    exact congrArg HalfExtension.base h
  let ei := AddMonoidHom.ofInjective hi
  let L : AddSubgroup (WithValue H q) := i.range
  let φ : L →+ WithValue (U r 0) (v r 0) :=
    K.subtype.comp ei.symm.toAddMonoidHom
  have hvalue : ∀ x : L, q x.val = v r 0 (φ x) := by
    intro x
    have hx : i (ei.symm x) = x.val :=
      congrArg Subtype.val (ei.apply_symm_apply x)
    rw [← hx]
    exact hqeven (ei.symm x)
  have hφ : Isometry φ := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    change dist (φ x) (φ y) = dist (x.val : WithValue H q) y.val
    rw [valueMetric_dist, valueMetric_dist]
    change v r 0 (φ x - φ y) = q (x.val - y.val)
    rw [← map_sub]
    exact (hvalue (x - y)).symm
  have hL : ExtensionClosedSubgroup q L :=
    (Set.toFinite (L : Set (WithValue H q))).isClosed
  have hcompact : ExtensionCompactRangeHom q (v r 0) L φ :=
    ⟨hφ.continuous, (Set.finite_range φ).isCompact.closure⟩
  obtain ⟨Φ, _, hΦ, hΦiso⟩ :=
    (niemiecExtensionProperty_of_gate r hr 0 (Or.inl rfl) H q
      (finiteValue_inClassZero q r hqbound) L φ hL hcompact).2.2 hφ
  let t : WithValue H q := halfGenerator aK
  have hfix : Φ (i aK) = a := by
    have hh := hΦ (ei aK)
    change Φ (i aK) = (ei.symm (ei aK)).val at hh
    simpa only [ei.symm_apply_apply] using hh
  refine ⟨Φ t, ?_, ?_, ?_⟩
  · exact Φ.isOfFinAddOrder (isOfFinAddOrder_of_finite t)
  · rw [← map_nsmul]
    exact (congrArg Φ (halfGenerator_double aK)).trans hfix
  · have hv : v r 0 (Φ t) = q t := hΦiso.norm_map_of_map_zero Φ.map_zero t
    exact hv.trans hqt

end Papers.NiemiecUniversalGroups260925151v1
