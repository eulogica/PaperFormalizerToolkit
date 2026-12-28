module
public import Papers.PedersenFellMooreRanks.Helpers.ArchboldKaniuth
public import Papers.PedersenFellMooreRanks.Helpers.CitedMultiplicity
public import Papers.PedersenFellMooreRanks.T9
public import Papers.PedersenFellMooreRanks.T7
public import Papers.PedersenFellMooreRanks.T6
public import Papers.PedersenFellMooreRanks.Helpers.RankTransport

/-!
# The Pedersen lower bound at a prescribed Fell rank
-/

public section

universe u

namespace Papers.PedersenFellMooreRanks


open Ordinal

-- @node: helper:attained-point-successor-fell-rank
/-- If [A is separable and of type I, with the data defining Fell rank](hyp:hpin26), and
[its algebra Fell rank is ω · M + 1](hyp:hRank), then [some point of its dual has
Fell rank at least ω · M + 1](goal). -/
lemma exists_point_fellRank_ge_of_algebraFellRank_eq_succ
    {A : Type u} [NonUnitalCStarAlgebra A]
    (hpin26 : Assumptions.pin_26 A) (M : ℕ)
    (hRank : algebraFellRank A hpin26 =
      ((omega0 * M + 1 : Ordinal.{u + 1}) : WithTop Ordinal.{u + 1})) :
    ∃ t : AlgebraDual.{u, u} A,
      ((omega0 * M + 1 : Ordinal.{u + 1}) : WithTop Ordinal.{u + 1}) ≤
        pointFellRank A hpin26 t := by
  classical
  have hnoTop : ¬ ∃ t : AlgebraDual.{u, u} A, pointFellRank A hpin26 t = ⊤ := by
    intro htop
    rcases htop with ⟨t, ht⟩
    unfold algebraFellRank at hRank
    rw [if_pos ⟨t, ht⟩] at hRank
    have hne : ((omega0 * M + 1 : Ordinal.{u + 1}) : WithTop Ordinal.{u + 1}) ≠ ⊤ :=
      WithTop.coe_ne_top
    exact hne hRank.symm
  have hSup : (⨆ t : AlgebraDual.{u, u} A,
      (pointFellRank A hpin26 t).untopD 0) = omega0 * M + 1 := by
    unfold algebraFellRank at hRank
    rw [if_neg hnoTop] at hRank
    exact WithTop.coe_injective hRank
  have hlt : omega0 * M <
      ⨆ t : AlgebraDual.{u, u} A, (pointFellRank A hpin26 t).untopD 0 := by
    rw [hSup]
    exact lt_add_one _
  obtain ⟨t, ht⟩ := Ordinal.lt_iSup_iff.mp hlt
  cases hp : pointFellRank A hpin26 t with
  | top =>
      exact False.elim (hnoTop ⟨t, hp⟩)
  | coe r =>
      refine ⟨t, ?_⟩
      rw [hp]
      exact WithTop.coe_le_coe.mpr
        (Order.add_one_le_iff.mpr (by simpa [hp] using ht))

-- @env: S3
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

-- @node: helper:group-upper-multiplicity-finite
/-- If [every irreducible unitary representation of G is finite dimensional](hyp:hMoore),
then [the group upper multiplicity of any irreducible representation π is at most
the complex dimension of its representation space](goal). -/
lemma groupUpperMultiplicity_le_finrank_of_isMoore
    (hMoore : IsMooreGroup G) (π : GroupIrreducibleRepresentation G) :
    groupUpperMultiplicity G π ≤ (Module.finrank ℂ π.1.H : ℕ∞) := by
  classical
  let H : Subgroup G := fcSubgroup G
  obtain ⟨hOpen, hindex⟩ := fcSubgroup_open_finiteIndex_of_isMoore G hMoore
  letI : LocallyCompactSpace H := hOpen.locallyCompactSpace
  letI : FiniteDimensional ℂ π.1.H := hMoore π
  obtain ⟨σ, U, hU⟩ :=
    exists_irreducible_restriction_constituent G π.1 H π.2
  have hcontains : ContainsSubrepresentation G π.1 σ.1 := ⟨U, hU⟩
  have hAK := archboldKaniuthMultiplicityStatement
    G hMoore hOpen hindex π σ hcontains
  calc
    groupUpperMultiplicity G π = fcInducedMultiplicity G π.1 σ.1 := hAK
    _ ≤ (Module.finrank ℂ π.1.H : ℕ∞) :=
      mooreFrobeniusMultiplicityBound G hOpen hindex π.1 σ.1
        (hMoore π) σ.2 hcontains

-- @node: helper:upper-multiplicity-dual-transport
/-- Given a homeomorphism e from the unitary dual of G to the dual of its group
C*-algebra, [suppose e sends each irreducible group representation to the class of
its irreducible integrated representation](hyp:he). Then [upper multiplicity of the
chosen representative at any algebra-dual point t equals group upper multiplicity
of the chosen group representative at the inverse image of t](goal). -/
lemma upperMultiplicity_eq_groupUpperMultiplicity_of_dualEquivalence
    (e : UnitaryDual G ≃ₜ AlgebraDual (GroupAlgebra G))
    (he : ∀ π : GroupIrreducibleRepresentation G,
      ∃ hπ : (groupIntegratedRepresentation G π.1).IsIrreducible,
        e (Quotient.mk _ π) =
          Quotient.mk _ ⟨groupIntegratedRepresentation G π.1, hπ⟩)
    (t : AlgebraDual (GroupAlgebra G)) :
    upperMultiplicity (Quotient.out t) =
      groupUpperMultiplicity G (Quotient.out (e.symm t)) := by
  classical
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let q : UnitaryDual G := e.symm t
  let πG : GroupIrreducibleRepresentation G := Quotient.out q
  have hRepresentative : Assumptions.fell_constraint_representation_choice G q πG :=
    (Quotient.out_eq q).symm
  let πA : IrreducibleHilbertRepresentation (GroupAlgebra G) := Quotient.out t
  obtain ⟨hπ, hclass⟩ := he πG
  have hq : Quotient.mk _ πG = q := hRepresentative.symm
  have hEq : e (Quotient.mk _ πG) = t := by
    calc
      e (Quotient.mk _ πG) = e q := congrArg e hq
      _ = t := e.apply_symm_apply t
  have hRel : Quotient.mk (irreducibleRepresentationSetoid (GroupAlgebra G)) πA =
      Quotient.mk (irreducibleRepresentationSetoid (GroupAlgebra G))
        ⟨groupIntegratedRepresentation G πG.1, hπ⟩ := by
    calc
      Quotient.mk _ πA = t := Quotient.out_eq t
      _ = e (Quotient.mk _ πG) := hEq.symm
      _ = Quotient.mk _ ⟨groupIntegratedRepresentation G πG.1, hπ⟩ := hclass
  have hUnit : πA.1.UnitaryEquivalent (groupIntegratedRepresentation G πG.1) :=
    Quotient.exact hRel
  have hMult := upperMultiplicity_eq_of_unitary
    (π := πA) (σ := ⟨groupIntegratedRepresentation G πG.1, hπ⟩) hUnit
  have hGroup :
      groupUpperMultiplicity G πG =
        upperMultiplicity ⟨groupIntegratedRepresentation G πG.1, hπ⟩ := by
    simp [groupUpperMultiplicity, πG, hπ]
  calc
    upperMultiplicity πA =
        upperMultiplicity ⟨groupIntegratedRepresentation G πG.1, hπ⟩ := hMult
    _ = groupUpperMultiplicity G πG := hGroup.symm

-- @node: prop:fell-constraint
/-- If [G is a second countable Moore group whose Fell rank is ω · M + 1](hyp:hG),
then [its Pedersen rank is at least ω · M + (M + 1)](goal). -/
theorem pedersenRank_lower_bound_of_fellRank (M : ℕ)
    (hG : Assumptions.fell_constraint_group G M) :
    omega0 * M + (M + 1 : ℕ) ≤ groupPedersenRank G := by
  classical
  have hpin26 : Assumptions.pin_26 (GroupAlgebra G) :=
    ⟨groupAlgebra_separable G hG.1, mooreGroup_typeI G hG.2.1⟩
  have hMoore : IsMooreGroup G := hG.2.1
  obtain ⟨hA_global, hGlobal⟩ := hG.2.2
  have hGlobal' : algebraFellRank (GroupAlgebra G) hpin26 =
      ((omega0 * M + 1 : Ordinal.{u + 1}) : WithTop Ordinal.{u + 1}) := by
    simpa [groupFellRank] using hGlobal
  obtain ⟨t, hpoint⟩ :=
    exists_point_fellRank_ge_of_algebraFellRank_eq_succ hpin26 M hGlobal'
  let hAlgebra : Assumptions.f_le_p_algebra (GroupAlgebra G) :=
    ⟨groupAlgebra_separable G hG.1, groupAlgebra_preliminary G hMoore⟩
  obtain ⟨e, he⟩ := groupAlgebraDualEquivalence_exists G
  let q : UnitaryDual G := e.symm t
  let πG : GroupIrreducibleRepresentation G := Quotient.out q
  have hRepresentative : Assumptions.fell_constraint_representation_choice G q πG :=
    (Quotient.out_eq q).symm
  let πA : IrreducibleHilbertRepresentation (GroupAlgebra G) := Quotient.out t
  have hobjects : Assumptions.mu_rank_objects (GroupAlgebra G) t πA := by
    change IsSeparableTypeIAlgebra (GroupAlgebra G) ∧
      t = Quotient.mk _ πA
    exact ⟨hpin26, (Quotient.out_eq t).symm⟩
  have hFDπA : FiniteDimensional ℂ πA.1.H := hAlgebra.2 πA
  letI : FiniteDimensional ℂ πA.1.H := hFDπA
  obtain ⟨hπGroup, hClassGroup⟩ := he πG
  have hClassPoint : e (Quotient.mk _ πG) = t := by
    calc
      e (Quotient.mk _ πG) = e q := congrArg e hRepresentative.symm
      _ = t := e.apply_symm_apply t
  have hRel : Quotient.mk (irreducibleRepresentationSetoid (GroupAlgebra G)) πA =
      Quotient.mk (irreducibleRepresentationSetoid (GroupAlgebra G))
        ⟨groupIntegratedRepresentation G πG.1, hπGroup⟩ := by
    calc
      Quotient.mk _ πA = t := Quotient.out_eq t
      _ = e (Quotient.mk _ πG) := hClassPoint.symm
      _ = Quotient.mk _ ⟨groupIntegratedRepresentation G πG.1, hπGroup⟩ := hClassGroup
  have hUnit : πA.1.UnitaryEquivalent (groupIntegratedRepresentation G πG.1) :=
    Quotient.exact hRel
  obtain ⟨U, _⟩ := hUnit
  haveI : FiniteDimensional ℂ (groupIntegratedRepresentation G πG.1).H :=
    LinearEquiv.finiteDimensional U.toLinearEquiv
  let N : ℕ := Module.finrank ℂ πA.1.H
  have hNpos : 1 ≤ N := by
    dsimp [N]
    exact Module.finrank_pos_iff.mpr πA.2.1
  have hfinrank : Module.finrank ℂ πA.1.H = Module.finrank ℂ πG.1.H := by
    calc
      Module.finrank ℂ πA.1.H =
          Module.finrank ℂ (groupIntegratedRepresentation G πG.1).H :=
        U.toLinearEquiv.finrank_eq
      _ = Module.finrank ℂ πG.1.H := by
        rfl
  have hUpperA : upperMultiplicity πA ≤ (N : ℕ∞) := by
    rw [upperMultiplicity_eq_groupUpperMultiplicity_of_dualEquivalence G e he t]
    calc
      groupUpperMultiplicity G πG ≤ (Module.finrank ℂ πG.1.H : ℕ∞) :=
        groupUpperMultiplicity_le_finrank_of_isMoore G hMoore πG
      _ = (N : ℕ∞) := by
        dsimp [N]
        exact_mod_cast hfinrank.symm
  have hT9 := fellRank_bound_of_upperMultiplicity_le
    (GroupAlgebra G) t πA hobjects N hNpos hUpperA hpin26
  have hOrdBound : omega0 * M + (1 : Ordinal.{u + 1}) ≤
      omega0 * (N - 1 : ℕ) + (1 : Ordinal.{u + 1}) :=
    WithTop.coe_le_coe.mp (hpoint.trans hT9)
  have hMulBound : omega0 * (M : Ordinal.{u + 1}) ≤
      omega0 * ((N - 1 : ℕ) : Ordinal.{u + 1}) := by
    exact (Ordinal.add_le_add_iff_right 1).mp (by simpa using hOrdBound)
  have hNatBound : M ≤ N - 1 := by
    have hOrdNat : (M : Ordinal.{u + 1}) ≤ ((N - 1 : ℕ) : Ordinal.{u + 1}) :=
      (mul_le_mul_iff_right₀ omega0_pos).mp hMulBound
    exact_mod_cast hOrdNat
  have hNLower : M + 1 ≤ N := by omega
  have hAlgebraPoint : ((omega0 * M + 1 : Ordinal.{u + 1}) : WithTop Ordinal.{u + 1}) ≤
      (pointRank (pedersenWeight (GroupAlgebra G) hAlgebra) t : WithTop Ordinal.{u + 1}) :=
    hpoint.trans ((fellRank_le_pedersenRank (GroupAlgebra G) hAlgebra hpin26).1 t)
  have hDimWeight : pedersenWeight (GroupAlgebra G) hAlgebra t = N := by
    dsimp [pedersenWeight, naturalAlgebraDimension]
    rw [hobjects.2, algebraDimension_eq (GroupAlgebra G) πA]
    unfold HilbertRepresentation.hilbertDimension
    simp [N, hFDπA]
  have hOrderLower : (M : Ordinal.{u + 1}) ≤
      pointOrder (pedersenWeight (GroupAlgebra G) hAlgebra) t := by
    by_contra hnot
    have hlt : pointOrder (pedersenWeight (GroupAlgebra G) hAlgebra) t <
        (M : Ordinal.{u + 1}) := lt_of_not_ge hnot
    have hStrict : pointRank (pedersenWeight (GroupAlgebra G) hAlgebra) t < omega0 * M := by
      rw [pointRank, hDimWeight]
      calc
        omega0 * pointOrder (pedersenWeight (GroupAlgebra G) hAlgebra) t + (N : Ordinal.{u + 1}) <
            omega0 * pointOrder (pedersenWeight (GroupAlgebra G) hAlgebra) t + omega0 := by
              exact (add_lt_add_iff_left _).2 (natCast_lt_omega0 N)
        _ = omega0 * (pointOrder (pedersenWeight (GroupAlgebra G) hAlgebra) t + 1) := by
              rw [mul_add_one]
        _ ≤ omega0 * M := mul_le_mul_right (Order.add_one_le_iff.mpr hlt) _
    have hLower : omega0 * M ≤ pointRank (pedersenWeight (GroupAlgebra G) hAlgebra) t :=
      le_trans (le_self_add) (WithTop.coe_le_coe.mp hAlgebraPoint)
    exact (not_lt_of_ge hLower) hStrict
  have hPointLower : omega0 * M + (M + 1 : ℕ) ≤
      pointRank (pedersenWeight (GroupAlgebra G) hAlgebra) t := by
    rw [pointRank, hDimWeight]
    apply add_le_add
    · exact mul_le_mul_right hOrderLower _
    · exact_mod_cast hNLower
  have hDimension (s : UnitaryDual G) :
      groupDimension G s = algebraDimension (GroupAlgebra G) (e s) := by
    let π : GroupIrreducibleRepresentation G := Quotient.out s
    obtain ⟨hπ, hClass⟩ := he π
    let πA' : IrreducibleHilbertRepresentation (GroupAlgebra G) :=
      ⟨groupIntegratedRepresentation G π.1, hπ⟩
    have hClass' : e s = Quotient.mk _ πA' := by
      rw [← Quotient.out_eq s]
      exact hClass
    calc
      groupDimension G s = HilbertRepresentation.hilbertDimension π.1.H := rfl
      _ = algebraDimension (GroupAlgebra G) (Quotient.mk _ πA') := by
        change HilbertRepresentation.hilbertDimension πA'.1.H =
          algebraDimension (GroupAlgebra G) (Quotient.mk _ πA')
        exact (algebraDimension_eq (GroupAlgebra G) πA').symm
      _ = algebraDimension (GroupAlgebra G) (e s) := congrArg _ hClass'.symm
  have hweight : groupNaturalWeight G =
      (fun s => pedersenWeight (GroupAlgebra G) hAlgebra (e s)) := by
    funext s
    unfold groupNaturalWeight pedersenWeight naturalAlgebraDimension
    rw [hDimension s]
  have hRankTransport : pointRank (groupNaturalWeight G) q =
      pointRank (pedersenWeight (GroupAlgebra G) hAlgebra) t := by
    calc
      pointRank (groupNaturalWeight G) q =
          pointRank (fun s => pedersenWeight (GroupAlgebra G) hAlgebra (e s)) q := by
            rw [hweight]
      _ = pointRank (pedersenWeight (GroupAlgebra G) hAlgebra) (e q) :=
            pointRank_homeomorph e (pedersenWeight (GroupAlgebra G) hAlgebra) q
      _ = pointRank (pedersenWeight (GroupAlgebra G) hAlgebra) t := by
            simp [q]
  have hGlobalRank : groupPedersenRank G =
      spaceRank (pedersenWeight (GroupAlgebra G) hAlgebra) := by
    calc
      groupPedersenRank G = spaceRank (groupNaturalWeight G) := rfl
      _ = spaceRank (fun s => pedersenWeight (GroupAlgebra G) hAlgebra (e s)) := by
            rw [hweight]
      _ = spaceRank (pedersenWeight (GroupAlgebra G) hAlgebra) :=
            spaceRank_homeomorph e (pedersenWeight (GroupAlgebra G) hAlgebra)
  calc
    omega0 * M + (M + 1 : ℕ) ≤ pointRank (pedersenWeight (GroupAlgebra G) hAlgebra) t :=
      hPointLower
    _ = pointRank (groupNaturalWeight G) q := hRankTransport.symm
    _ ≤ groupPedersenRank G := by
      rw [hGlobalRank, hRankTransport]
      exact Ordinal.le_iSup (pointRank (pedersenWeight (GroupAlgebra G) hAlgebra)) t


end Papers.PedersenFellMooreRanks
