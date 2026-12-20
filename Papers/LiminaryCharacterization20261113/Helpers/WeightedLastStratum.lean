module

public import Papers.LiminaryCharacterization20261113.Helpers.WeightedRescaling
public import Papers.LiminaryCharacterization20261113.Helpers.WeightedLocality

/-! # Last-stratum rank under matrix dimension scaling -/

public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set

variable {X : Type u} [TopologicalSpace X]

-- @node: spaceRank_eq_lastStratumRank_of_exhausts
/-- If [the weight is strictly positive at every point](hyp:hw), [its weighted derivative
is empty at some ordinal stage](hyp:hex), and [its space length is an ordinal β plus
one](hyp:hβ), [its space rank equals its last-stratum rank at β: ω times β plus the
supremum of the weights on that stratum, with infinite weights converted to zero](goal). -/
lemma spaceRank_eq_lastStratumRank_of_exhausts (w : X → ℕ∞)
    (hw : ∀ x, 0 < w x) (hex : ∃ α : Ordinal.{u}, weightDerivative w α = ∅)
    (β : Ordinal.{u}) (hβ : spaceLength w = β + 1) :
    spaceRank w = lastStratumRank w β := by
  classical
  have hs : Function.support w = Set.univ := by
    ext x
    exact iff_of_true (ne_of_gt (hw x)) (Set.mem_univ x)
  have hopen : IsOpen (Function.support w) := hs ▸ isOpen_univ
  have hsupport : weightDerivative (fun x : Function.support w ↦ w x.1)
      (spaceLength w) = ∅ := csInf_mem (support_derivative_exhausts w hex)
  rw [weightDerivative_open_preimage w _ hopen, hβ] at hsupport
  have hempty : weightDerivative w (β + 1) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx' : (⟨x, ne_of_gt (hw x)⟩ : Function.support w) ∈
        Subtype.val ⁻¹' weightDerivative w (β + 1) := hx
    rw [hsupport] at hx'
    exact hx'
  have hnonempty : (weightDerivative w β).Nonempty := by
    by_contra h
    have hzero : weightDerivative w β = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hle : spaceLength w ≤ β := by
      apply csInf_le'
      change weightDerivative (fun x : Function.support w ↦ w x.1) β = ∅
      rw [weightDerivative_open_preimage w _ hopen, hzero]
      exact Set.preimage_empty
    rw [hβ] at hle
    exact (not_le_of_gt (lt_add_one β)) hle
  have hstratum : (weightStratum w β).Nonempty := by
    simpa only [weightStratum, hempty, Set.sdiff_empty] using hnonempty
  let : Nonempty (weightStratum w β) := hstratum.to_subtype
  rw [spaceRank_eq_iSup_of_positive w hw, lastStratumRank, Ordinal.add_iSup]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro x
    obtain ⟨α, hα, hxα⟩ := exists_stratum_of_notMem_derivative w (β + 1) x
      (by simp only [hempty, Set.mem_empty_iff_false, not_false_eq_true])
    have hαle : α ≤ β := Order.lt_succ_iff.mp hα
    rw [pointRank, pointOrder_eq_of_mem_stratum w hxα]
    rcases lt_or_eq_of_le hαle with hlt | rfl
    · have hstep : omegaMul α + ((w x).toNat : Ordinal.{u}) < omegaMul (α + 1) := by
        unfold omegaMul
        rw [mul_add, mul_one]
        exact add_lt_add_right (Ordinal.natCast_lt_omega0 _) _
      have hmono : omegaMul (α + 1) ≤ omegaMul β :=
        mul_le_mul_right (Order.add_one_le_of_lt hlt) _
      obtain ⟨y, hy⟩ := hstratum
      exact (hstep.le.trans hmono).trans ((show omegaMul β ≤
        omegaMul β + ((w y).toNat : Ordinal.{u}) from le_self_add).trans
          (Ordinal.le_iSup _ (⟨y, hy⟩ : weightStratum w β)))
    · exact Ordinal.le_iSup _ (⟨x, hxα⟩ : weightStratum w α)
  · apply Ordinal.iSup_le
    intro x
    have hrank : pointRank w x.1 = omegaMul β + ((w x.1).toNat : Ordinal.{u}) := by
      rw [pointRank, pointOrder_eq_of_mem_stratum w x.2]
    exact hrank ▸ Ordinal.le_iSup (fun y : X ↦ pointRank w y) x.1

-- @node: weightDerivative_exhausts_of_length_successor
/-- If [the weight is strictly positive at every point](hyp:hw) and [its space length is
a successor ordinal](hyp:hlen), [the weighted derivative is empty at some ordinal
stage](goal). -/
lemma weightDerivative_exhausts_of_length_successor (w : X → ℕ∞)
    (hw : ∀ x, 0 < w x) (α : Ordinal.{u}) (hlen : spaceLength w = α + 1) :
    ∃ β : Ordinal.{u}, weightDerivative w β = ∅ := by
  have hs : Function.support w = Set.univ := by
    ext x
    exact iff_of_true (ne_of_gt (hw x)) (Set.mem_univ x)
  have hopen : IsOpen (Function.support w) := hs ▸ isOpen_univ
  have hex : ∃ β : Ordinal.{u},
      weightDerivative (fun x : Function.support w ↦ w x.1) β = ∅ := by
    by_contra h
    have hempty : {β : Ordinal.{u} |
        weightDerivative (fun x : Function.support w ↦ w x.1) β = ∅} = ∅ := by
      simpa only [Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq, not_exists] using h
    have hz : spaceLength w = 0 := by simp [spaceLength, hempty]
    exact (ne_of_gt (lt_add_one α)) (by simpa [hz] using hlen.symm)
  refine ⟨spaceLength w, ?_⟩
  have hmem := csInf_mem hex
  change weightDerivative (fun x : Function.support w ↦ w x.1) (spaceLength w) = ∅ at hmem
  rw [weightDerivative_open_preimage w _ hopen] at hmem
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hx' : (⟨x, ne_of_gt (hw x)⟩ : Function.support w) ∈
      Subtype.val ⁻¹' weightDerivative w (spaceLength w) := hx
  rw [hmem] at hx'
  exact hx'

-- @node: spaceRank_nat_mul_of_last_stratum
/-- If [the weight is strictly positive everywhere](hyp:hw), [a natural-number scaling
factor d is at least one](hyp:hd), [the space length is α plus one](hyp:hlen), and [the
weights on stratum α have greatest value equal to the finite natural number m](hyp:hm),
[multiplying the weight by d gives space rank equal to ω times α plus the finite
quantity d times m, using ordinal addition](goal). -/
lemma spaceRank_nat_mul_of_last_stratum (w : X → ℕ∞) (hw : ∀ x, 0 < w x)
    (d : ℕ) (hd : 1 ≤ d) (α : Ordinal.{u}) (m : ℕ)
    (hlen : spaceLength w = α + 1)
    (hm : IsGreatest (w '' weightStratum w α) (m : ℕ∞)) :
    spaceRank (fun x ↦ (d : ℕ∞) * w x) = omegaMul α + (d * m : ℕ) := by
  have hv : ∀ x, 0 < (d : ℕ∞) * w x := by
    intro x
    apply pos_iff_ne_zero.mpr
    intro hz
    apply ne_of_gt (hw x)
    exact enat_nat_mul_injective d hd (hz.trans (mul_zero _).symm)
  have hlen' : spaceLength (fun x ↦ (d : ℕ∞) * w x) = α + 1 := by
    rw [spaceLength_nat_mul w d hd, hlen]
  rw [spaceRank_eq_lastStratumRank_of_exhausts _ hv
    (weightDerivative_exhausts_of_length_successor _ hv α hlen') α hlen']
  exact lastStratumRank_nat_mul_of_isGreatest w d hd α m hm

-- @node: spaceRank_nat_mul_homeomorph_of_last_stratum
/-- If [the original weight is strictly positive everywhere](hyp:hw), [a natural-number
factor d is at least one](hyp:hd), [a weight on a homeomorphic space equals d times the
original weight at the image of each point](hyp:hv), [the original space length is α plus
one](hyp:hlen), and [the original weights on stratum α have greatest value equal to the
finite natural number m](hyp:hm), [the new space rank equals ω times α plus the finite
quantity d times m, using ordinal addition](goal). -/
lemma spaceRank_nat_mul_homeomorph_of_last_stratum {Z : Type u} [TopologicalSpace Z]
    (w : X → ℕ∞) (v : Z → ℕ∞) (e : Z ≃ₜ X) (hw : ∀ x, 0 < w x)
    (d : ℕ) (hd : 1 ≤ d) (hv : ∀ z, v z = (d : ℕ∞) * w (e z))
    (α : Ordinal.{u}) (m : ℕ) (hlen : spaceLength w = α + 1)
    (hm : IsGreatest (w '' weightStratum w α) (m : ℕ∞)) :
    spaceRank v = omegaMul α + (d * m : ℕ) := by
  have heq : v = (fun x ↦ (d : ℕ∞) * w x) ∘ e := funext hv
  have hr : spaceRank v = spaceRank (fun x ↦ (d : ℕ∞) * w x) := by
    rw [heq]
    exact spaceRank_eq_of_support_homeomorph _ _
      (e.subtype (fun _ ↦ Iff.rfl)) (fun _ ↦ rfl)
  rw [hr]
  exact spaceRank_nat_mul_of_last_stratum w hw d hd α m hlen hm

end Papers.LiminaryCharacterization20261113
