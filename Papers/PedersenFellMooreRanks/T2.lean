module
public import Papers.PedersenFellMooreRanks.Helpers.SectionEstimate

/-!
# The form of a finite Fell rank
-/

public section

universe u

namespace Papers.PedersenFellMooreRanks


open Ordinal
-- @env: S2
variable (A : Type u) [NonUnitalCStarAlgebra A]
-- @node: thm:frank-form
/-- If [the C*-algebra A is separable and of type I](hyp:hA),
[a positive local section exists at the dual point t](hyp:hsections), and
[A has the separability and type I data used to define its Fell rank](hyp:hpin26),
then [the Fell rank at t equals ω · α + 1 for some ordinal α](goal). -/
theorem fellRank_eq_omega_mul_add_one (hA : Assumptions.frank_form_algebra A)
    (t : AlgebraDual.{u, u} A) (hsections : Assumptions.frank_form_sections A t)
    (hpin26 : Assumptions.pin_26 A) :
    ∃ α : Ordinal.{u + 1}, pointFellRank A hpin26 t =
      ((omega0 * α + 1 : Ordinal.{u + 1}) : WithTop Ordinal.{u + 1}) := by
  classical
  let sections := PositiveLocalSection A t
  let order : sections → Ordinal.{u + 1} := fun s ↦
    pointOrder s.weight ⟨t, s.data.2.2.1⟩
  let rank : sections → Ordinal.{u + 1} := fun s ↦
    pointRank s.weight ⟨t, s.data.2.2.1⟩
  have hsections' : Nonempty sections := hsections
  let α : Ordinal.{u + 1} := sInf (Set.range order)
  have hαmem : α ∈ Set.range order := csInf_mem (Set.range_nonempty order)
  obtain ⟨s₀, hs₀⟩ := hαmem
  have hαle (s : sections) : α ≤ order s := csInf_le' (Set.mem_range_self s)
  have hFell : pointFellRank A hpin26 t =
      ((sInf (Set.range rank) : Ordinal.{u + 1}) : WithTop Ordinal.{u + 1}) := by
    rw [fellRank_eq_inf_pointSectionRank A hA t (Set.mem_univ t) hpin26]
    change (if Nonempty sections then
      ((sInf (Set.range (fun s : sections ↦
        pointRank s.weight ⟨t, s.data.2.2.1⟩)) : Ordinal.{u + 1}) :
        WithTop Ordinal.{u + 1})
      else ⊤) = _
    rw [if_pos hsections']
  have hpoint (s : sections) : omega0 * α + 1 ≤ rank s := by
    let x : s.U := ⟨t, s.data.2.2.1⟩
    have hweight : 0 < s.weight x := by
      dsimp [PositiveLocalSection.weight]
      exact ENat.toNat_pos
        (ne_of_gt (s.data.2.2.2.1 t x.2).1)
        (ne_of_lt (s.data.2.2.2.1 t x.2).2)
    have hweight' : 1 ≤ (s.weight x : Ordinal.{u + 1}) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hweight))
    change omega0 * α + 1 ≤
      omega0 * pointOrder s.weight x + (s.weight x : Ordinal.{u + 1})
    calc
      omega0 * α + 1 ≤ omega0 * order s + 1 :=
        add_le_add (mul_le_mul_right (hαle s) omega0) le_rfl
      _ ≤ omega0 * order s + (s.weight x : Ordinal.{u + 1}) :=
        add_le_add le_rfl hweight'
  have hLower :
      ((omega0 * α + 1 : Ordinal.{u + 1}) : WithTop Ordinal.{u + 1}) ≤
        pointFellRank A hpin26 t := by
    rw [hFell]
    apply WithTop.coe_le_coe.mpr
    apply le_csInf (Set.range_nonempty rank)
    rintro _ ⟨s, rfl⟩
    exact hpoint s
  have hUpper : pointFellRank A hpin26 t ≤
      ((omega0 * α + 1 : Ordinal.{u + 1}) : WithTop Ordinal.{u + 1}) := by
    simpa [order, hs₀] using
      (fellRank_le_omega_sectionOrder_add_one A t s₀ hA hpin26)
  exact ⟨α, le_antisymm hUpper hLower⟩


end Papers.PedersenFellMooreRanks
