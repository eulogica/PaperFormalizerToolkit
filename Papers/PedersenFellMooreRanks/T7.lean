module
public import Papers.PedersenFellMooreRanks.Helpers.SectionComparison
public import Papers.PedersenFellMooreRanks.Helpers.SectionEstimate

/-!
# Fell rank is bounded by Pedersen rank
-/

public section

universe u

namespace Papers.PedersenFellMooreRanks


-- @env: S2
variable (A : Type u) [NonUnitalCStarAlgebra A]

private lemma hereditarySupport_top_eq_top (π : HilbertRepresentation.{u, u} A) :
    hereditarySupport A (⊤ : NonUnitalStarSubalgebra ℂ A) π = ⊤ := by
  unfold hereditarySupport
  apply le_antisymm le_top
  have hle : (⨆ a : A, LinearMap.range (π.ρ a).toLinearMap) ≤
      Submodule.span ℂ {ξ | ∃ b : (⊤ : NonUnitalStarSubalgebra ℂ A),
        ∃ η : π.H, π.ρ b.1 η = ξ} := by
    apply iSup_le
    intro a
    intro ξ hξ
    rcases hξ with ⟨η, rfl⟩
    exact Submodule.subset_span ⟨⟨a, by simp⟩, η, rfl⟩
  calc
    ⊤ = (⨆ a : A, LinearMap.range (π.ρ a).toLinearMap).topologicalClosure :=
      π.nondegenerate.symm
    _ ≤ (Submodule.span ℂ {ξ | ∃ b : (⊤ : NonUnitalStarSubalgebra ℂ A),
      ∃ η : π.H, π.ρ b.1 η = ξ}).topologicalClosure :=
      Submodule.topologicalClosure_mono hle
-- @node: prop:f-le-p
/-- If [A is separable and all its irreducible representations are finite
dimensional](hyp:hA), and [A has the separability and type I data defining Fell
rank](hyp:hpin26), then [Fell rank is bounded by Pedersen rank at every dual point,
and the Fell rank of the algebra is bounded by its Pedersen rank](goal). -/
theorem fellRank_le_pedersenRank (hA : Assumptions.f_le_p_algebra A)
    (hpin26 : Assumptions.pin_26 A) :
    (∀ t : AlgebraDual.{u, u} A, pointFellRank A hpin26 t ≤ (pointRank (pedersenWeight A hA) t :
      WithTop Ordinal.{u + 1})) ∧
    algebraFellRank A hpin26 ≤ (spaceRank (pedersenWeight A hA) : WithTop Ordinal.{u + 1}) := by
  classical
  change TopologicalSpace.SeparableSpace A ∧ IsPreliminaryAlgebra A at hA
  by_cases hdual : Nonempty (AlgebraDual.{u, u} A)
  · obtain ⟨t₀⟩ := hdual
    letI : TopologicalSpace.SeparableSpace A := hA.1
    have hAne : Nontrivial A :=
      algebra_nontrivial_of_irreducibleRepresentation A (Quotient.out t₀)
    let J : ClosedStarIdeal A :=
      ⟨⊤, isClosed_univ, (by intro _ _; simp), (by intro _ _; simp)⟩
    have hJ : J.ideal ≠ ⊥ := by
      intro hbot
      obtain ⟨x, hx⟩ := exists_ne (0 : A)
      have hxJ : x ∈ J.ideal := by simp [J]
      have hxbot : x ∈ (⊥ : TwoSidedIdeal A) := by simpa [hbot] using hxJ
      exact hx (by simpa using hxbot)
    obtain ⟨a, haStrict, _⟩ := strictlyPositiveInIdeal_exists A hA.1 J
    have ha : IsPositive A a := haStrict.2.1
    have hher : (hereditarySubalgebra A a : Set A) = Set.univ := by
      simpa [J] using haStrict.2.2
    have hS : (⊤ : NonUnitalStarSubalgebra ℂ A) ≤ hereditarySubalgebra A a := by
      intro b hb
      change b ∈ (hereditarySubalgebra A a : Set A)
      rw [hher]
      simp
    have hRange (π : IrreducibleHilbertRepresentation.{u, u} A) :
        (LinearMap.range (π.1.ρ a).toLinearMap).topologicalClosure = ⊤ := by
      apply le_antisymm le_top
      calc
        ⊤ = hereditarySupport A (⊤ : NonUnitalStarSubalgebra ℂ A) π.1 :=
          (hereditarySupport_top_eq_top A π.1).symm
        _ ≤ (LinearMap.range (π.1.ρ a).toLinearMap).topologicalClosure :=
          hereditarySupport_le_closedRange A _ π.1 a ha hS
    have hDim (t : AlgebraDual.{u, u} A) :
        0 < algebraDimension A t ∧ algebraDimension A t < ⊤ := by
      let π : IrreducibleHilbertRepresentation.{u, u} A := Quotient.out t
      have hfinite : FiniteDimensional ℂ π.1.H := hA.2 π
      have hfinpos : 0 < Module.finrank ℂ π.1.H := Module.finrank_pos_iff.mpr π.2.1
      constructor
      · unfold algebraDimension HilbertRepresentation.hilbertDimension
        rw [if_pos hfinite]
        exact_mod_cast hfinpos
      · unfold algebraDimension HilbertRepresentation.hilbertDimension
        rw [if_pos hfinite]
        exact ENat.coe_lt_top _
    have hPositiveWeight (t : AlgebraDual.{u, u} A) :
        positiveElementWeight A hpin26 a ha t = algebraDimension A t := by
      have h0 := positiveElementWeight_eq A hpin26 a ha (Quotient.out t)
      rw [Quotient.out_eq t] at h0
      calc
        positiveElementWeight A hpin26 a ha t =
            (Quotient.out t).1.closedRangeDimension a := h0
        _ = HilbertRepresentation.hilbertDimension (Quotient.out t).1.H := by
          unfold HilbertRepresentation.closedRangeDimension
          rw [hRange (Quotient.out t)]
          exact hilbertDimension_eq_of_linearEquiv Submodule.topEquiv
        _ = algebraDimension A t := rfl
    have hNatCast (t : AlgebraDual.{u, u} A) :
        (naturalAlgebraDimension A t : ℕ∞) =
          positiveElementWeight A hpin26 a ha t := by
      calc
        (naturalAlgebraDimension A t : ℕ∞) = algebraDimension A t :=
          ENat.natCast_toNat (ne_of_lt (hDim t).2)
        _ = positiveElementWeight A hpin26 a ha t := (hPositiveWeight t).symm
    have hF : FellSpace (AlgebraDual.{u, u} A) :=
      separableTypeIDual_is_fellSpace A hpin26
    have hpointwise (t : AlgebraDual.{u, u} A) :
        pointFellRank A hpin26 t ≤
          (pointRank (pedersenWeight A hA) t : WithTop Ordinal.{u + 1}) := by
      let U : Set (AlgebraDual.{u, u} A) := Set.univ
      have hU : IsOpen U := by simp [U]
      have htU : t ∈ U := by simp [U]
      have hweight (x : AlgebraDual.{u, u} A) (hx : x ∈ U) :
          0 < positiveElementWeight A hpin26 a ha x ∧
            positiveElementWeight A hpin26 a ha x < ⊤ := by
        rw [hPositiveWeight]
        exact hDim x
      have hUsecond : SecondCountableTopology U := (fellSpace_open hF U hU).secondCountable
      have hWeightFun :
          (fun x : U ↦ positiveElementWeight A hpin26 a ha x.1) =
            (fun x : U ↦ (naturalAlgebraDimension A x.1 : ℕ∞)) := by
        funext x
        exact (hNatCast x.1).symm
      have hWeight : Weight U (fun x : U ↦ positiveElementWeight A hpin26 a ha x.1)
          hUsecond := by
        rw [hWeightFun]
        exact ⟨weight_inequality_subtype _
          (naturalAlgebraDimension_weight_inequality A hA.2) U⟩
      let s : PositiveLocalSection A t :=
        ⟨hpin26,
          ⟨(U, ⟨a, ha⟩), hU, htU, hweight, ⟨hUsecond, hWeight⟩⟩⟩
      have hsectionWeight : s.weight = (fun x : s.U ↦ pedersenWeight A hA x.1) := by
        funext x
        change (positiveElementWeight A hpin26 a ha x.1).toNat =
          naturalAlgebraDimension A x.1
        rw [hPositiveWeight]
        rfl
      have hRank :
          pointRank s.weight ⟨t, s.data.2.2.1⟩ = pointRank (pedersenWeight A hA) t := by
        rw [hsectionWeight]
        exact (pointRank_restrict_open (pedersenWeight A hA) hU
          ⟨t, s.data.2.2.1⟩).symm
      have hSection : Nonempty (PositiveLocalSection A t) := ⟨s⟩
      rw [fellRank_eq_inf_pointSectionRank A hpin26 t
        (by simp [Assumptions.frank_equivalent_point]) hpin26]
      simp only [ordinalInfimum, if_pos hSection]
      exact WithTop.coe_le_coe.mpr <|
        (csInf_le' (Set.mem_range_self s)).trans (le_of_eq hRank)
    constructor
    · exact hpointwise
    · unfold algebraFellRank
      by_cases htop : ∃ t : AlgebraDual.{u, u} A, pointFellRank A hpin26 t = ⊤
      · exfalso
        obtain ⟨t, ht⟩ := htop
        have hp := hpointwise t
        rw [ht] at hp
        simp at hp
      · rw [if_neg htop]
        apply WithTop.coe_le_coe.mpr
        apply Ordinal.iSup_le
        intro t
        calc
          (pointFellRank A hpin26 t).untopD 0 ≤ pointRank (pedersenWeight A hA) t := by
            cases hp : pointFellRank A hpin26 t with
            | top => exact False.elim (htop ⟨t, hp⟩)
            | coe α =>
                have hp' : (α : WithTop Ordinal.{u + 1}) ≤
                    (pointRank (pedersenWeight A hA) t : WithTop Ordinal.{u + 1}) := by
                  simpa [hp] using hpointwise t
                exact WithTop.coe_le_coe.mp hp'
          _ ≤ spaceRank (pedersenWeight A hA) :=
            Ordinal.le_iSup (pointRank (pedersenWeight A hA)) t
  · haveI : IsEmpty (AlgebraDual.{u, u} A) := not_nonempty_iff.mp hdual
    constructor
    · intro t
      exact False.elim (hdual ⟨t⟩)
    · have hnoTop :
          ¬ ∃ t : AlgebraDual.{u, u} A, pointFellRank A hpin26 t = ⊤ := by
        rintro ⟨t, _⟩
        exact hdual ⟨t⟩
      simp [algebraFellRank, hnoTop, hdual]


end Papers.PedersenFellMooreRanks
