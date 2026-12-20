module
public import Papers.PedersenFellMooreRanks.T4
public import Papers.PedersenFellMooreRanks.T5
public import Papers.PedersenFellMooreRanks.Helpers.CitedMoore
public import Papers.PedersenFellMooreRanks.Helpers.CitedPrimitiveDual
public import Papers.PedersenFellMooreRanks.Helpers.Restriction
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.CompactCommutatorClosure
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Bases

/-!
# pedersenLength_lt_omega
-/

public section

universe u

namespace Papers.PedersenFellMooreRanks


open Ordinal Filter
open scoped commutatorElement
open scoped CStarAlgebra
-- @env: S3
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

set_option linter.style.haveILetI false in
private lemma preliminarySpace_homeomorph {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (w : Y → ℕ)
    (hY : PreliminarySpace Y w) : PreliminarySpace X (fun x ↦ w (e x)) := by
  rcases hY.qualification with ⟨F, hWeight, hpos⟩
  have hF : FellSpace X := by
    letI : T0Space Y := F.t0
    letI : SecondCountableTopology Y := F.secondCountable
    have hlocal : LocallyCompactSpace X := (Homeomorph.locallyCompactSpace_iff e).2 F.locallyCompact
    refine ⟨e.isEmbedding.t0Space, e.secondCountableTopology, hlocal, ?_⟩
    intro C hC
    have himage : IsClosed (e '' C) := e.isClosedMap _ hC
    letI : BaireSpace (e '' C) := F.hereditarilyBaire (e '' C) himage
    let f : C → e '' C := fun x ↦ ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
    let fi : e '' C → C := fun y ↦ ⟨e.symm y.1, by
      rcases y.2 with ⟨x, hx, hxy⟩
      rw [← hxy, e.symm_apply_apply]
      exact hx⟩
    let hEquiv : C ≃ e '' C :=
      { toFun := f
        invFun := fi
        left_inv := by intro x; apply Subtype.ext; simp [f, fi]
        right_inv := by intro y; apply Subtype.ext; simp [f, fi] }
    let hHomeo : C ≃ₜ e '' C :=
      { toEquiv := hEquiv
        continuous_toFun := by
          dsimp [hEquiv, f]
          exact (e.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := by
          dsimp [hEquiv, fi]
          exact (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
    exact hHomeo.symm.baireSpace
  have hIneq : Assumptions.weight_inequality X
      (fun x ↦ ((w (e x) : ℕ) : ℕ∞)) := by
    intro z
    let eL : sequenceLimits X z ≃ sequenceLimits Y (fun n ↦ e (z n)) :=
      { toFun := fun x ↦ ⟨e x.1, e.continuous.continuousAt.tendsto.comp x.2⟩
        invFun := fun y ↦ ⟨e.symm y.1, by
          change Filter.Tendsto z Filter.atTop (nhds (e.symm y.1))
          simpa only [Function.comp_def, e.symm_apply_apply] using
            e.symm.continuous.continuousAt.tendsto.comp y.2⟩
        left_inv := by intro x; apply Subtype.ext; exact e.symm_apply_apply x.1
        right_inv := by intro y; apply Subtype.ext; exact e.apply_symm_apply y.1 }
    calc
      finiteSubsum X (fun x ↦ ((w (e x) : ℕ) : ℕ∞)) (sequenceLimits X z) ≤
          finiteSubsum Y (fun y ↦ (w y : ℕ∞)) (sequenceLimits Y (fun n ↦ e (z n))) := by
        unfold finiteSubsum
        apply iSup_le
        intro E
        calc
          ∑ x ∈ E, ((w (e x.1) : ℕ) : ℕ∞) =
              ∑ x ∈ E.map eL.toEmbedding, (w x.1 : ℕ∞) := by
                rw [Finset.sum_map]
                rfl
          _ ≤ ⨆ F : Finset (sequenceLimits Y (fun n ↦ e (z n))),
                ∑ x ∈ F, (w x.1 : ℕ∞) :=
                  le_iSup (fun F : Finset (sequenceLimits Y (fun n ↦ e (z n))) =>
                    ∑ x ∈ F, (w x.1 : ℕ∞)) (E.map eL.toEmbedding)
      _ ≤ Filter.liminf (fun n ↦ (w (e (z n)) : ℕ∞)) Filter.atTop := hWeight.inequality _
  refine ⟨hF, ⟨hIneq⟩, ?_⟩
  intro x
  exact hpos (e x)

/-- If [G is second countable and every irreducible unitary representation is finite
dimensional](hyp:hG), then [its unitary dual, weighted by representation dimension,
is a preliminary space](goal).

This is transported from the full group C*-algebra dual through the integrated-form
homeomorphism. -/
-- @node: helper:group-dual-preliminary
lemma groupDual_preliminary (hG : Assumptions.pedersen_length_bound_group G) :
    PreliminarySpace (UnitaryDual G) (groupNaturalWeight G) := by
  obtain ⟨hCount, hMoore⟩ := hG
  have hSep := groupAlgebra_separable G hCount
  have hPre := groupAlgebra_preliminary G hMoore
  let hA : Assumptions.f_le_p_algebra (GroupAlgebra G) := ⟨hSep, hPre⟩
  have hAlgebra : PreliminarySpace (AlgebraDual (GroupAlgebra G))
      (pedersenWeight (GroupAlgebra G) hA) := algebraDual_preliminary (GroupAlgebra G) hA
  obtain ⟨e, he⟩ := groupAlgebraDualEquivalence_exists G
  have hdim (t : UnitaryDual G) :
      groupDimension G t = algebraDimension (GroupAlgebra G) (e t) := by
    let π : GroupIrreducibleRepresentation G := Quotient.out t
    obtain ⟨hπ, hclass⟩ := he π
    let πA : IrreducibleHilbertRepresentation (GroupAlgebra G) :=
      ⟨groupIntegratedRepresentation G π.1, hπ⟩
    have hclass' : e t = Quotient.mk _
        πA := by
      rw [← Quotient.out_eq t]
      exact hclass
    calc
      groupDimension G t = HilbertRepresentation.hilbertDimension π.1.H := rfl
      _ = algebraDimension (GroupAlgebra G) (Quotient.mk _ πA) := by
        change HilbertRepresentation.hilbertDimension πA.1.H =
          algebraDimension (GroupAlgebra G) (Quotient.mk _ πA)
        exact (algebraDimension_eq (GroupAlgebra G) πA).symm
      _ = algebraDimension (GroupAlgebra G) (e t) := congrArg _ hclass'.symm
  have hweight (t : UnitaryDual G) :
      groupNaturalWeight G t = pedersenWeight (GroupAlgebra G) hA (e t) := by
    unfold groupNaturalWeight pedersenWeight naturalAlgebraDimension
    rw [hdim t]
  have hP := preliminarySpace_homeomorph e (pedersenWeight (GroupAlgebra G) hA) hAlgebra
  have hweights : (fun t : UnitaryDual G ↦ pedersenWeight (GroupAlgebra G) hA (e t)) =
      groupNaturalWeight G := funext fun t ↦ (hweight t).symm
  rw [hweights] at hP
  exact hP

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
/-- If [every irreducible unitary representation of G is finite dimensional](hyp:hMoore),
then [the extended dimension at any unitary-dual point t equals its natural-number
dimension weight](goal). -/
lemma groupDimension_eq_natCast_of_isMoore (hMoore : IsMooreGroup G)
    (t : UnitaryDual G) : groupDimension G t = (groupNaturalWeight G t : ℕ∞) := by
  simp [groupDimension, groupNaturalWeight, HilbertRepresentation.hilbertDimension,
    hMoore (Quotient.out t)]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
private lemma exists_minimalHInvariantSubmoduleBelow (π : GroupUnitaryRepresentation G)
    (H : Subgroup G) [FiniteDimensional ℂ π.H] (E : Submodule ℂ π.H)
    (hEne : E ≠ ⊥)
    (hEinvariant : ∀ h : H, ∀ ξ, ξ ∈ E → π.op h.1 ξ ∈ E) :
    ∃ V : Submodule ℂ π.H, V ≤ E ∧ V ≠ ⊥ ∧
      (∀ h : H, ∀ ξ, ξ ∈ V → π.op h.1 ξ ∈ V) ∧
      ∀ W : Submodule ℂ π.H, W ≤ V → W ≠ ⊥ →
        (∀ h : H, ∀ ξ, ξ ∈ W → π.op h.1 ξ ∈ W) → W = V := by
  classical
  let dims : Set ℕ := {n | ∃ V : Submodule ℂ π.H, V ≤ E ∧ V ≠ ⊥ ∧
    (∀ h : H, ∀ ξ, ξ ∈ V → π.op h.1 ξ ∈ V) ∧ Module.finrank ℂ V = n}
  have hDims : dims.Nonempty := ⟨Module.finrank ℂ E, E, le_rfl, hEne,
    hEinvariant, rfl⟩
  obtain ⟨V, hVE, hVne, hVinvariant, hVdim⟩ := Nat.sInf_mem hDims
  refine ⟨V, hVE, hVne, hVinvariant, ?_⟩
  intro W hWV hWne hWinvariant
  by_contra hWVne
  have hlt : W < V := lt_of_le_of_ne hWV hWVne
  have hltDim : Module.finrank ℂ W < Module.finrank ℂ V :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hWmem : Module.finrank ℂ W ∈ dims :=
    ⟨W, le_trans hWV hVE, hWne, hWinvariant, rfl⟩
  have hmin : sInf dims ≤ Module.finrank ℂ W := Nat.sInf_le hWmem
  rw [← hVdim] at hmin
  exact (not_lt_of_ge hmin) hltDim

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
private lemma orthogonalComplement_HInvariant (π : GroupUnitaryRepresentation G)
    (H : Subgroup G) (E : Submodule ℂ π.H)
    (hE : ∀ h : H, ∀ ξ, ξ ∈ E → π.op h.1 ξ ∈ E) :
    ∀ h : H, ∀ ξ, ξ ∈ Eᗮ → π.op h.1 ξ ∈ Eᗮ := by
  intro h ξ hξ
  refine (Submodule.mem_orthogonal _ _).2 ?_
  intro η hη
  let U := π.op h.1
  let Uinv := π.op h.1⁻¹
  have hUinv : U * Uinv = 1 := by
    dsimp [U, Uinv]
    rw [← π.map_mul, mul_inv_cancel, π.map_one]
  have hstar : star U = Uinv := by
    calc
      star U = star U * 1 := by simp
      _ = star U * (U * Uinv) := by rw [hUinv]
      _ = (star U * U) * Uinv := by rw [mul_assoc]
      _ = 1 * Uinv := by rw [(π.isUnitary h.1).1]
      _ = Uinv := by simp
  have hinner : inner ℂ η (U ξ) = inner ℂ (Uinv η) ξ := by
    calc
      inner ℂ η (U ξ) = inner ℂ (star U η) ξ := by
        rw [ContinuousLinearMap.star_eq_adjoint]
        exact (ContinuousLinearMap.adjoint_inner_left U ξ η).symm
      _ = inner ℂ (Uinv η) ξ := by rw [hstar]
  rw [hinner]
  exact hξ (Uinv η) (hE h⁻¹ η hη)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
private lemma span_group_translates_eq_top (π : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ π.H] (hπ : π.IsIrreducible)
    (E : Submodule ℂ π.H) (hEne : E ≠ ⊥) :
    Submodule.span ℂ
      {ξ : π.H | ∃ g : G, ∃ η : π.H, η ∈ E ∧ ξ = π.op g η} = ⊤ := by
  classical
  let V : Submodule ℂ π.H := Submodule.span ℂ
    {ξ : π.H | ∃ g : G, ∃ η : π.H, η ∈ E ∧ ξ = π.op g η}
  have hex : ∃ η : π.H, η ∈ E ∧ η ≠ 0 := by
    by_contra h
    apply hEne
    ext η
    constructor
    · intro hη
      have hzero : η = 0 := by
        by_contra hne
        exact h ⟨η, hη, hne⟩
      simp [hzero]
    · intro hη
      have : η = 0 := by simpa using hη
      subst η
      exact E.zero_mem
  obtain ⟨η, hη, hηne⟩ := hex
  have hηV : η ∈ V := by
    apply Submodule.subset_span
    exact ⟨1, η, hη, by rw [π.map_one]; rfl⟩
  have hVne : V ≠ ⊥ := by
    intro hV
    apply hηne
    simpa [hV] using hηV
  have hVinv : ∀ g : G, ∀ x : π.H, x ∈ V → π.op g x ∈ V := by
    intro g x hx
    change π.op g x ∈ Submodule.span ℂ
      {ξ : π.H | ∃ g : G, ∃ η : π.H, η ∈ E ∧ ξ = π.op g η}
    induction hx using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨g', η, hη, rfl⟩ := hx
        apply Submodule.subset_span
        refine ⟨g * g', η, hη, ?_⟩
        rw [π.map_mul, mul_apply_eq_comp]
    | zero => simp
    | add x y hx hy h₁ h₂ =>
        rw [map_add]
        exact V.add_mem h₁ h₂
    | smul c x hx h₁ =>
        rw [map_smul]
        exact V.smul_mem c h₁
  have hclosed : IsClosed (V : Set π.H) := V.closed_of_finiteDimensional
  rcases hπ with ⟨_, hirr⟩
  have hcases : V = ⊥ ∨ V = ⊤ := hirr V hclosed hVinv
  rcases hcases with hbot | htop
  · exact (hVne hbot).elim
  · simpa [V] using htop

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
private lemma finrank_finset_sup_le_sum {ι : Type*} {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (S : Finset ι) (f : ι → Submodule ℂ V) :
    Module.finrank ℂ (S.sup f : Submodule ℂ V) ≤ ∑ i ∈ S, Module.finrank ℂ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha]
      exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
        (Nat.add_le_add_left ih _)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
private lemma finrank_le_index_mul_finrank_of_invariant
    (π : GroupUnitaryRepresentation G) [FiniteDimensional ℂ π.H]
    (hπ : π.IsIrreducible) (H : Subgroup G) [H.Normal] [H.FiniteIndex]
    (E : Submodule ℂ π.H) (hEne : E ≠ ⊥)
    (hEinv : ∀ h : H, ∀ ξ, ξ ∈ E → π.op h.1 ξ ∈ E) :
    Module.finrank ℂ π.H ≤ H.index * Module.finrank ℂ E := by
  classical
  let Q := G ⧸ H
  letI : Fintype Q := Fintype.ofFinite Q
  let rep : Q → G := fun q => Quotient.out q
  let M : Q → Submodule ℂ π.H :=
    fun q => Submodule.map (π.op (rep q)).toLinearMap E
  let U : Submodule ℂ π.H := Finset.univ.sup M
  have hbij (q : Q) : Function.Bijective (π.op (rep q)) := by
    have hleft (x : π.H) : π.op (rep q)⁻¹ (π.op (rep q) x) = x := by
      change (π.op (rep q)⁻¹ * π.op (rep q)) x = x
      rw [← π.map_mul, inv_mul_cancel, π.map_one]
      rfl
    have hright (x : π.H) : π.op (rep q) (π.op (rep q)⁻¹ x) = x := by
      change (π.op (rep q) * π.op (rep q)⁻¹) x = x
      rw [← π.map_mul, mul_inv_cancel, π.map_one]
      rfl
    constructor
    · intro x y hxy
      calc
        x = π.op (rep q)⁻¹ (π.op (rep q) x) := (hleft x).symm
        _ = π.op (rep q)⁻¹ (π.op (rep q) y) := by rw [hxy]
        _ = y := hleft y
    · intro y
      exact ⟨π.op (rep q)⁻¹ y, hright y⟩
  have hdim (q : Q) : Module.finrank ℂ (M q) = Module.finrank ℂ E := by
    let e : π.H ≃ₗ[ℂ] π.H :=
      LinearEquiv.ofBijective (π.op (rep q)).toLinearMap (hbij q)
    have he : e.toLinearMap = (π.op (rep q)).toLinearMap := rfl
    change Module.finrank ℂ (Submodule.map (π.op (rep q)).toLinearMap E) =
      Module.finrank ℂ E
    rw [← he]
    exact e.finrank_map_eq E
  have hgen : ∀ g : G, ∀ η : π.H, η ∈ E → π.op g η ∈ U := by
    intro g η hη
    let q : Q := QuotientGroup.mk g
    have hEq : Quotient.mk (QuotientGroup.leftRel H) (rep q) = Quotient.mk _ g := by
      simpa [q, rep] using (Quotient.out_eq (QuotientGroup.mk g))
    have hmem : (rep q)⁻¹ * g ∈ H := QuotientGroup.eq.mp hEq
    let h : H := ⟨(rep q)⁻¹ * g, hmem⟩
    have hfactor : rep q * h.1 = g := by
      simp [h]
    have hηh : π.op h.1 η ∈ E := hEinv h η hη
    have hmap : π.op g η ∈ M q := by
      rw [← hfactor, π.map_mul, mul_apply_eq_comp]
      change π.op (rep q) (π.op h.1 η) ∈
        Submodule.map (π.op (rep q)).toLinearMap E
      exact ⟨π.op h.1 η, hηh, rfl⟩
    have hMq : M q ≤ U := Finset.le_sup (Finset.mem_univ q)
    exact hMq hmap
  have hspan :
      Submodule.span ℂ
        {ξ : π.H | ∃ g : G, ∃ η : π.H, η ∈ E ∧ ξ = π.op g η} ≤ U := by
    apply Submodule.span_le.mpr
    intro ξ hξ
    obtain ⟨g, η, hη, rfl⟩ := hξ
    exact hgen g η hη
  have hspan_top :
      Submodule.span ℂ
        {ξ : π.H | ∃ g : G, ∃ η : π.H, η ∈ E ∧ ξ = π.op g η} = ⊤ :=
    span_group_translates_eq_top G π hπ E hEne
  have hUtop : U = ⊤ := top_unique (by rw [← hspan_top]; exact hspan)
  calc
    Module.finrank ℂ π.H = Module.finrank ℂ (⊤ : Submodule ℂ π.H) := by simp
    _ = Module.finrank ℂ U := by rw [hUtop]
    _ ≤ ∑ q ∈ Finset.univ, Module.finrank ℂ (M q) :=
      finrank_finset_sup_le_sum Finset.univ M
    _ = ∑ q ∈ Finset.univ, Module.finrank ℂ E := by
      apply Finset.sum_congr rfl
      intro q hq
      exact hdim q
    _ = Fintype.card Q * Module.finrank ℂ E := by simp
    _ = H.index * Module.finrank ℂ E := by
      simp [Subgroup.index, Nat.card_eq_fintype_card, Q]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
private lemma finrank_map_groupOperator_eq (π : GroupUnitaryRepresentation G)
    (g : G) (E : Submodule ℂ π.H) :
    Module.finrank ℂ (Submodule.map (π.op g).toLinearMap E) =
      Module.finrank ℂ E := by
  have hleft (x : π.H) : π.op g⁻¹ (π.op g x) = x := by
    change (π.op g⁻¹ * π.op g) x = x
    rw [← π.map_mul, inv_mul_cancel, π.map_one]
    rfl
  have hright (x : π.H) : π.op g (π.op g⁻¹ x) = x := by
    change (π.op g * π.op g⁻¹) x = x
    rw [← π.map_mul, mul_inv_cancel, π.map_one]
    rfl
  have hbij : Function.Bijective (π.op g) := by
    constructor
    · intro x y hxy
      calc
        x = π.op g⁻¹ (π.op g x) := (hleft x).symm
        _ = π.op g⁻¹ (π.op g y) := by rw [hxy]
        _ = y := hleft y
    · intro y
      exact ⟨π.op g⁻¹ y, hright y⟩
  let e : π.H ≃ₗ[ℂ] π.H :=
    LinearEquiv.ofBijective (π.op g).toLinearMap hbij
  have he : e.toLinearMap = (π.op g).toLinearMap := rfl
  change Module.finrank ℂ (Submodule.map (π.op g).toLinearMap E) =
    Module.finrank ℂ E
  rw [← he]
  exact e.finrank_map_eq E

private noncomputable def groupOperator_isometryEquiv (π : GroupUnitaryRepresentation G)
    (g : G) : π.H ≃ₗᵢ[ℂ] π.H := by
  let U := π.op g
  have hstar : star U * U = 1 := by
    dsimp [U]
    exact (π.isUnitary g).1
  have hnorm (x : π.H) : ‖U x‖ = ‖x‖ := by
    have hinner : inner ℂ (U x) (U x) = inner ℂ x x := by
      calc
        inner ℂ (U x) (U x) = inner ℂ (star U (U x)) x := by
          rw [ContinuousLinearMap.star_eq_adjoint]
          exact (ContinuousLinearMap.adjoint_inner_left U x (U x)).symm
        _ = inner ℂ x x := by
          change inner ℂ ((star U * U) x) x = inner ℂ x x
          rw [hstar]
          simp
    have hnormsq' : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
      calc
        ‖U x‖ ^ 2 = RCLike.re (inner ℂ (U x) (U x)) :=
          (inner_self_eq_norm_sq (U x)).symm
        _ = RCLike.re (inner ℂ x x) := congrArg RCLike.re hinner
        _ = ‖x‖ ^ 2 := inner_self_eq_norm_sq x
    nlinarith [hnormsq', norm_nonneg (U x), norm_nonneg x]
  let f : π.H →ₗᵢ[ℂ] π.H :=
    { toLinearMap := U.toLinearMap
      norm_map' := hnorm }
  apply LinearIsometryEquiv.ofSurjective f
  intro y
  refine ⟨π.op g⁻¹ y, ?_⟩
  change π.op g (π.op g⁻¹ y) = y
  change (π.op g * π.op g⁻¹) y = y
  rw [← π.map_mul, mul_inv_cancel, π.map_one]
  rfl

private lemma groupOperator_starProjection_commute (π : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ π.H] (H : Subgroup G) (F : Submodule ℂ π.H)
    (hFinv : ∀ h : H, ∀ ξ, ξ ∈ F → π.op h.1 ξ ∈ F)
    (h : H) (x : π.H) :
    F.starProjection (π.op h.1 x) = π.op h.1 (F.starProjection x) := by
  let U := groupOperator_isometryEquiv G π h.1
  have hU_apply (y : π.H) : U y = π.op h.1 y := rfl
  have hUsymm (y : π.H) : U.symm y = π.op h.1⁻¹ y := by
    apply U.injective
    calc
      U (U.symm y) = y := U.apply_symm_apply y
      _ = π.op h.1 (π.op h.1⁻¹ y) := by
        symm
        change (π.op h.1 * π.op h.1⁻¹) y = y
        rw [← π.map_mul, mul_inv_cancel, π.map_one]
        simp
      _ = U (π.op h.1⁻¹ y) := (hU_apply _).symm
  let M : Submodule ℂ π.H := F.map (U.toLinearEquiv : π.H ≃ₗ[ℂ] π.H).toLinearMap
  have hmap : M = F := by
    apply le_antisymm
    · rintro y ⟨x, hx, rfl⟩
      change π.op h.1 x ∈ F
      exact hFinv h x hx
    · intro y hy
      refine ⟨U.symm y, ?_, ?_⟩
      · rw [hUsymm]
        exact hFinv h⁻¹ y hy
      · simp
  let v : π.H := M.starProjection (U x)
  have hmemM : v ∈ M := M.starProjection_apply_mem (U x)
  have hmem : v ∈ F := hmap ▸ hmemM
  have horth : U x - v ∈ Fᗮ := by
    rw [Submodule.mem_orthogonal']
    intro y hy
    have hyM : y ∈ M := hmap.symm ▸ hy
    exact M.starProjection_inner_eq_zero (U x) y hyM
  have hproj : F.starProjection (U x) = v :=
    F.eq_starProjection_of_mem_orthogonal hmem horth
  calc
    F.starProjection (π.op h.1 x) = F.starProjection (U x) := by rw [hU_apply]
    _ = v := hproj
    _ = M.starProjection (U x) := rfl
    _ = U (F.starProjection (U.symm (U x))) :=
      Submodule.starProjection_map_apply U F (U x)
    _ = π.op h.1 (F.starProjection x) := by
      rw [U.symm_apply_apply, hU_apply]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
private lemma exists_nonzero_translate_projection (π : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ π.H] (hπ : π.IsIrreducible)
    (E F : Submodule ℂ π.H) (hEne : E ≠ ⊥) (hFne : F ≠ ⊥) :
    ∃ g : G, ∃ η : π.H, η ∈ E ∧ F.starProjection (π.op g η) ≠ 0 := by
  classical
  by_contra hn
  have hzero : ∀ g : G, ∀ η : π.H, η ∈ E → F.starProjection (π.op g η) = 0 := by
    intro g η hη
    by_contra hne
    exact hn ⟨g, η, hη, hne⟩
  have hgens : ∀ ξ : π.H,
      ξ ∈ {z | ∃ g : G, ∃ η : π.H, η ∈ E ∧ z = π.op g η} → ξ ∈ Fᗮ := by
    intro ξ hξ
    rcases hξ with ⟨g, η, hη, rfl⟩
    have hproj : F.orthogonalProjectionOnto (π.op g η) = 0 := by
      apply Subtype.ext
      change F.starProjection (π.op g η) = 0
      exact hzero g η hη
    exact F.orthogonalProjectionOnto_eq_zero_iff.mp hproj
  have hspanle : Submodule.span ℂ
      {z : π.H | ∃ g : G, ∃ η : π.H, η ∈ E ∧ z = π.op g η} ≤ Fᗮ :=
    Submodule.span_le.mpr hgens
  have hspan : Submodule.span ℂ
      {z : π.H | ∃ g : G, ∃ η : π.H, η ∈ E ∧ z = π.op g η} = ⊤ :=
    span_group_translates_eq_top G π hπ E hEne
  obtain ⟨ξ, hξ, hξne⟩ : ∃ ξ : π.H, ξ ∈ F ∧ ξ ≠ 0 := by
    by_contra h
    apply hFne
    ext ξ
    constructor
    · intro hξ
      by_contra hξne
      exact h ⟨ξ, hξ, hξne⟩
    · intro hξ
      have hξ0 : ξ = 0 := by simpa using hξ
      subst ξ
      exact F.zero_mem
  have hξspan : ξ ∈ Submodule.span ℂ
      {z : π.H | ∃ g : G, ∃ η : π.H, η ∈ E ∧ z = π.op g η} := by
    rw [hspan]
    simp
  have hξorth : ξ ∈ Fᗮ := hspanle hξspan
  have hinner : inner ℂ ξ ξ = 0 :=
    (Submodule.mem_orthogonal' F ξ).mp hξorth ξ hξ
  exact hξne (inner_self_eq_zero.mp hinner)

private lemma minimal_H_submodules_have_same_dimension
    (π : GroupUnitaryRepresentation G) [FiniteDimensional ℂ π.H]
    (hπ : π.IsIrreducible) (H : Subgroup G) [H.Normal]
    (E F : Submodule ℂ π.H)
    (hEen : E ≠ ⊥) (hFin : F ≠ ⊥)
    (hEinv : ∀ h : H, ∀ ξ, ξ ∈ E → π.op h.1 ξ ∈ E)
    (hFinv : ∀ h : H, ∀ ξ, ξ ∈ F → π.op h.1 ξ ∈ F)
    (hEmin : ∀ W : Submodule ℂ π.H, W ≤ E → W ≠ ⊥ →
      (∀ h : H, ∀ ξ, ξ ∈ W → π.op h.1 ξ ∈ W) → W = E)
    (hFmin : ∀ W : Submodule ℂ π.H, W ≤ F → W ≠ ⊥ →
      (∀ h : H, ∀ ξ, ξ ∈ W → π.op h.1 ξ ∈ W) → W = F) :
    Module.finrank ℂ E = Module.finrank ℂ F := by
  classical
  obtain ⟨g, η, hη, hproj⟩ :=
    exists_nonzero_translate_projection G π hπ E F hEen hFin
  let L : E →ₗ[ℂ] F :=
    { toFun := fun z => ⟨F.starProjection (π.op g z.1), F.starProjection_apply_mem _⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simp
      map_smul' := by
        intro c x
        apply Subtype.ext
        simp }
  have hLne : ∃ z : E, L z ≠ 0 := by
    refine ⟨⟨η, hη⟩, ?_⟩
    intro hz
    apply hproj
    have := congrArg Subtype.val hz
    simpa [L] using this
  have hLcomm (h : H) (z : E) :
      L ⟨π.op (g⁻¹ * h.1 * g) z.1,
        hEinv ⟨g⁻¹ * h.1 * g,
          Subgroup.Normal.conj_mem' (inferInstance : H.Normal) h.1 h.2 g⟩ z z.2⟩ =
        ⟨π.op h.1 (L z).1, hFinv h (L z).1 (L z).2⟩ := by
    apply Subtype.ext
    change F.starProjection (π.op g (π.op (g⁻¹ * h.1 * g) z.1)) =
      π.op h.1 (F.starProjection (π.op g z.1))
    have hfactor : g * (g⁻¹ * h.1 * g) = h.1 * g := by group
    have hcomp (a b : G) (ξ : π.H) :
        π.op a (π.op b ξ) = π.op (a * b) ξ := by
      rw [π.map_mul, mul_apply_eq_comp]
    calc
      F.starProjection (π.op g (π.op (g⁻¹ * h.1 * g) z.1)) =
          F.starProjection (π.op (g * (g⁻¹ * h.1 * g)) z.1) := by
        rw [hcomp]
      _ = F.starProjection (π.op (h.1 * g) z.1) := by rw [hfactor]
      _ = F.starProjection (π.op h.1 (π.op g z.1)) := by
        rw [← hcomp]
      _ = π.op h.1 (F.starProjection (π.op g z.1)) :=
        groupOperator_starProjection_commute G π H F hFinv h (π.op g z.1)
  let K : Submodule ℂ π.H :=
    Submodule.map (E.subtypeL : E →ₗ[ℂ] π.H) (LinearMap.ker L)
  have hKle : K ≤ E := by
    rintro ξ ⟨z, hz, rfl⟩
    exact z.2
  have hKinv : ∀ h : H, ∀ ξ, ξ ∈ K → π.op h.1 ξ ∈ K := by
    intro h ξ hξ
    rcases hξ with ⟨z, hz, rfl⟩
    let h' : H := ⟨g * h.1 * g⁻¹,
      Subgroup.Normal.conj_mem (inferInstance : H.Normal) h.1 h.2 g⟩
    have hfactor : g⁻¹ * h'.1 * g = h.1 := by simp [h']; group
    let z' : E := ⟨π.op h.1 z.1, hEinv h z z.2⟩
    have hz' : z' ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker]
      have hcomm := hLcomm h' z
      let z'' : E := ⟨π.op (g⁻¹ * h'.1 * g) z.1,
        hEinv ⟨g⁻¹ * h'.1 * g,
          Subgroup.Normal.conj_mem' (inferInstance : H.Normal) h'.1 h'.2 g⟩ z z.2⟩
      have harg : z'' = z' := by
        apply Subtype.ext
        change π.op (g⁻¹ * h'.1 * g) z.1 = π.op h.1 z.1
        rw [hfactor]
      have hcomm' : L z' = ⟨π.op h'.1 (L z).1, hFinv h' (L z).1 (L z).2⟩ :=
        harg ▸ hcomm
      rw [hcomm', LinearMap.mem_ker.mp hz]
      simp
    refine ⟨z', hz', ?_⟩
    rfl
  have hKbot : K = ⊥ := by
    by_contra hKne
    have hKE : K = E := hEmin K hKle hKne hKinv
    obtain ⟨z, hz⟩ := hLne
    have hzK : (z : π.H) ∈ K := hKE.symm ▸ z.2
    rcases hzK with ⟨z', hz', hzz'⟩
    have heq : z' = z := Subtype.ext hzz'
    exact hz (heq ▸ LinearMap.mem_ker.mp hz')
  have hLin : Function.Injective L := by
    intro z₁ z₂ hEq
    have hzker : z₁ - z₂ ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker]
      simp [map_sub, hEq]
    have hzinK : ((z₁ - z₂ : E) : π.H) ∈ K := ⟨z₁ - z₂, hzker, rfl⟩
    rw [hKbot] at hzinK
    have hz : z₁ - z₂ = 0 := by
      apply Subtype.ext
      have hz' : ((z₁ - z₂ : E) : π.H) = 0 := by simpa using hzinK
      exact hz'
    exact sub_eq_zero.mp hz
  let R : Submodule ℂ π.H :=
    Submodule.map (F.subtypeL : F →ₗ[ℂ] π.H) L.range
  have hRle : R ≤ F := by
    rintro ξ ⟨y, hy, rfl⟩
    exact y.2
  have hRne : R ≠ ⊥ := by
    intro hRbot
    obtain ⟨z, hz⟩ := hLne
    have hzR : (L z : π.H) ∈ R := ⟨L z, ⟨z, rfl⟩, rfl⟩
    rw [hRbot] at hzR
    have hzero : (L z : π.H) = 0 := by simpa using hzR
    exact hz (Subtype.ext hzero)
  have hRinv : ∀ h : H, ∀ ξ, ξ ∈ R → π.op h.1 ξ ∈ R := by
    intro h ξ hξ
    rcases hξ with ⟨y, hy, rfl⟩
    rcases hy with ⟨z, rfl⟩
    let k : H := ⟨g⁻¹ * h.1 * g,
      Subgroup.Normal.conj_mem' (inferInstance : H.Normal) h.1 h.2 g⟩
    let z' : E := ⟨π.op k.1 z.1, hEinv k z z.2⟩
    have hEq : L z' = ⟨π.op h.1 (L z).1, hFinv h (L z).1 (L z).2⟩ := by
      exact hLcomm h z
    refine ⟨L z', ⟨z', rfl⟩, ?_⟩
    exact congrArg Subtype.val hEq
  have hRF : R = F := hFmin R hRle hRne hRinv
  have hLsurj : Function.Surjective L := by
    intro y
    have hyR : (y : π.H) ∈ R := by rw [hRF]; exact y.2
    rcases hyR with ⟨z, hz, hzy⟩
    rcases hz with ⟨z, rfl⟩
    exact ⟨z, Subtype.ext hzy⟩
  let e : E ≃ₗ[ℂ] F := LinearEquiv.ofBijective L ⟨hLin, hLsurj⟩
  exact e.finrank_eq

/-- For [a strongly continuous unitary representation π on a finite-dimensional
space](hyp:π), [a subgroup H](hyp:H), and [a linear subspace E of that space](hyp:E)
[preserved by every element of H](hyp:hE), the [invariant-subspace representation](goal)
is the strongly continuous unitary representation of H obtained by restricting π to E. -/
noncomputable abbrev invariantSubspaceRepresentation
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G]
    (π : GroupUnitaryRepresentation G) (H : Subgroup G)
    (E : Submodule ℂ π.H) [FiniteDimensional ℂ π.H]
    (hE : ∀ h : H, ∀ ξ, ξ ∈ E → π.op h.1 ξ ∈ E) :
    GroupUnitaryRepresentation H := by
  classical
  let opL (h : H) : E →L[ℂ] E :=
    let f : E →ₗ[ℂ] E :=
      ((π.op h.1).toLinearMap.comp E.subtype).codRestrict E (fun x => hE h x x.2)
    ⟨f, f.continuous_of_finiteDimensional⟩
  have hopOne : opL 1 = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    simp [opL, π.map_one]
  have hopMul (a b : H) : opL (a * b) = opL a * opL b := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change π.op (a.1 * b.1) (x : π.H) = π.op a.1 (π.op b.1 (x : π.H))
    rw [π.map_mul, mul_apply_eq_comp]
  have hstarAmbient (h : H) : star (π.op h.1) = π.op h.1⁻¹ := by
    calc
      star (π.op h.1) = star (π.op h.1) * 1 := by simp
      _ = star (π.op h.1) * (π.op h.1 * π.op h.1⁻¹) := by
        rw [← π.map_mul, mul_inv_cancel, π.map_one]
      _ = (star (π.op h.1) * π.op h.1) * π.op h.1⁻¹ := by rw [mul_assoc]
      _ = 1 * π.op h.1⁻¹ := by rw [(π.isUnitary h.1).1]
      _ = π.op h.1⁻¹ := by simp
  have hinner (h : H) (x y : E) :
      inner ℂ y (opL h x) = inner ℂ (opL h⁻¹ y) x := by
    change inner ℂ (y : π.H) (π.op h.1 (x : π.H)) =
      inner ℂ (π.op h.1⁻¹ (y : π.H)) (x : π.H)
    calc
      _ = inner ℂ (star (π.op h.1) (y : π.H)) (x : π.H) := by
        rw [ContinuousLinearMap.star_eq_adjoint]
        exact (ContinuousLinearMap.adjoint_inner_left (π.op h.1) (x : π.H) (y : π.H)).symm
      _ = _ := by rw [hstarAmbient]
  have hstar (h : H) : star (opL h) = opL h⁻¹ := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    calc
      inner ℂ y (star (opL h) x) = inner ℂ (opL h y) x := by
        rw [ContinuousLinearMap.star_eq_adjoint]
        exact ContinuousLinearMap.adjoint_inner_right (opL h) y x
      _ = inner ℂ y (opL h⁻¹ x) := by simpa using (hinner h⁻¹ x y).symm
  have hunitary (h : H) : star (opL h) * opL h = 1 ∧ opL h * star (opL h) = 1 := by
    constructor
    · rw [hstar h, ← hopMul h⁻¹ h, inv_mul_cancel, hopOne]
    · rw [hstar h, ← hopMul h h⁻¹, mul_inv_cancel, hopOne]
  exact
    { H := E
      op := opL
      map_one := hopOne
      map_mul := hopMul
      isUnitary := hunitary
      stronglyContinuous := fun x =>
        ((π.stronglyContinuous x.1).comp continuous_subtype_val).subtype_mk
          (fun h => hE h x x.2) }

private lemma invariantSubspaceRepresentation_irreducible
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G]
    (π : GroupUnitaryRepresentation G) (H : Subgroup G)
    (E : Submodule ℂ π.H) [FiniteDimensional ℂ π.H]
    (hE : ∀ h : H, ∀ ξ, ξ ∈ E → π.op h.1 ξ ∈ E)
    (hEne : E ≠ ⊥)
    (hEmin : ∀ W : Submodule ℂ π.H, W ≤ E → W ≠ ⊥ →
      (∀ h : H, ∀ ξ, ξ ∈ W → π.op h.1 ξ ∈ W) → W = E) :
    (invariantSubspaceRepresentation π H E hE).IsIrreducible := by
  classical
  change Nontrivial E ∧
    ∀ W : Submodule ℂ E, IsClosed (W : Set E) →
      (∀ h : H, ∀ x, x ∈ W →
        (invariantSubspaceRepresentation π H E hE).op h x ∈ W) →
      W = ⊥ ∨ W = ⊤
  have hNontrivial : Nontrivial E :=
    (Submodule.nontrivial_iff_ne_bot).mpr hEne
  refine ⟨hNontrivial, ?_⟩
  intro W _hWclosed hWinv
  by_cases hWbot : W = ⊥
  · exact Or.inl hWbot
  · let S : Submodule ℂ π.H := Submodule.map E.subtype W
    have hSle : S ≤ E := by
      rintro ξ ⟨x, hx, rfl⟩
      exact x.2
    have hSne : S ≠ ⊥ := by
      intro hSbot
      apply hWbot
      ext x
      constructor
      · intro hx
        have hxS : (x : π.H) ∈ S := ⟨x, hx, rfl⟩
        rw [hSbot] at hxS
        have hzero : (x : π.H) = 0 := by simpa using hxS
        exact Subtype.ext hzero
      · intro hx
        have hzero : x = 0 := by simpa using hx
        subst x
        exact W.zero_mem
    have hSinv : ∀ h : H, ∀ ξ, ξ ∈ S → π.op h.1 ξ ∈ S := by
      intro h ξ hξ
      rcases hξ with ⟨x, hx, rfl⟩
      let x' : E := ⟨π.op h.1 x.1, hE h x x.2⟩
      have hx' : (invariantSubspaceRepresentation π H E hE).op h x = x' := by
        apply Subtype.ext
        rfl
      have hx'W : x' ∈ W := hx' ▸ hWinv h x hx
      exact ⟨x', hx'W, rfl⟩
    have hSE : S = E := hEmin S hSle hSne hSinv
    apply Or.inr
    ext x
    constructor
    · intro _
      exact Submodule.mem_top
    · intro hx
      have hxS : (x : π.H) ∈ S := by rw [hSE]; exact x.2
      rcases hxS with ⟨y, hy, hxy⟩
      have hyx : y = x := Subtype.ext hxy
      exact hyx ▸ hy

/-- If [every element of H preserves the subspace E](hyp:hE), then [integrating any
Haar-integrable function f against the restriction of the finite-dimensional unitary
representation π to H sends each vector x in E back into E](goal). -/
lemma integratedL1Form_preserves_invariantSubspace
    (π : GroupUnitaryRepresentation G) [FiniteDimensional ℂ π.H]
    (H : Subgroup G) [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H]
    (E : Submodule ℂ π.H)
    (hE : ∀ h : H, ∀ ξ, ξ ∈ E → π.op h.1 ξ ∈ E)
    (f : HaarL1 H) (x : E) :
    integratedL1Form H (restrictUnitary π H.subtype continuous_subtype_val) f
      (x : π.H) ∈ E := by
  classical
  let τ := restrictUnitary π H.subtype continuous_subtype_val
  let hf : HaarL1Representative H f :=
    ⟨fun h => f h, Filter.Eventually.of_forall (fun _ => rfl), f.1.aestronglyMeasurable⟩
  let D : IntegratedL1FormData H (fullGroupCStarConstruction H).l1 τ :=
    Classical.choice (blackadar_integrated_l1_form_exists H
      (fullGroupCStarConstruction H).l1 τ)
  have hcoeff (y : Eᗮ) :
      inner ℂ (y : π.H)
        (integratedL1Form H τ f (x : π.H)) = 0 := by
    change inner ℂ ((y : π.H) : τ.H) (D.toContinuousLinearMap f ((x : π.H) : τ.H)) = 0
    let ξ : τ.H := (x : π.H)
    let η : τ.H := (y : π.H)
    change inner ℂ η (D.toContinuousLinearMap f ξ) = 0
    rw [D.coefficient_formula f hf ξ η]
    apply MeasureTheory.integral_eq_zero_of_ae
    filter_upwards with h
    have hmem : π.op h.1 (x : π.H) ∈ E := hE h (x : π.H) x.2
    have hinner : inner ℂ (y : π.H) (π.op h.1 (x : π.H)) = 0 :=
      Iff.mp (Submodule.mem_orthogonal' E y) y.2 _ hmem
    have hinnerτ : inner ℂ η (τ.op h ξ) = 0 := by
      exact hinner
    simp [hinnerτ]
  have hdouble :
      integratedL1Form H τ f (x : π.H) ∈ Eᗮᗮ :=
    (Submodule.mem_orthogonal (K := Eᗮ)
      (integratedL1Form H τ f (x : π.H))).2 (fun y hy => hcoeff ⟨y, hy⟩)
  simpa only [Submodule.orthogonal_orthogonal] using hdouble
/-- If [every element of H preserves the subspace E](hyp:hE), then [integrating a
Haar-integrable function f in the representation restricted to E gives the same vector
as integrating f in the ambient representation restricted to H, regarded as a vector
of E](goal). -/
lemma integratedL1Form_restrict_invariantSubspace
    (π : GroupUnitaryRepresentation G) [FiniteDimensional ℂ π.H]
    (H : Subgroup G) [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H]
    (E : Submodule ℂ π.H)
    (hE : ∀ h : H, ∀ ξ, ξ ∈ E → π.op h.1 ξ ∈ E)
    (f : HaarL1 H) (x : E) :
    integratedL1Form H (invariantSubspaceRepresentation π H E hE) f x =
      ⟨integratedL1Form H (restrictUnitary π H.subtype continuous_subtype_val) f
        (x : π.H),
        integratedL1Form_preserves_invariantSubspace (G := G) π H E hE f x⟩ := by
  classical
  have hcont : Continuous (H.subtype : H → G) := by
    change Continuous (fun h : H => (h : G))
    exact continuous_subtype_val
  let τ := restrictUnitary π H.subtype hcont
  have hτH : τ.H = π.H := rfl
  let xτ : τ.H := hτH.symm ▸ (x : π.H)
  let hf : HaarL1Representative H f :=
    ⟨fun h => f h, Filter.Eventually.of_forall (fun _ => rfl), f.1.aestronglyMeasurable⟩
  let Dρ : IntegratedL1FormData H (fullGroupCStarConstruction H).l1
      (invariantSubspaceRepresentation π H E hE) :=
    Classical.choice (blackadar_integrated_l1_form_exists H
      (fullGroupCStarConstruction H).l1 (invariantSubspaceRepresentation π H E hE))
  let Dτ : IntegratedL1FormData H (fullGroupCStarConstruction H).l1 τ :=
    Classical.choice (blackadar_integrated_l1_form_exists H
      (fullGroupCStarConstruction H).l1 τ)
  apply ext_inner_left ℂ
  intro y
  let yE : E := y
  let yτ : τ.H := hτH.symm ▸ (yE : π.H)
  have hpres : integratedL1Form H τ f xτ ∈ E := by
    simpa [τ, xτ, hτH] using
      integratedL1Form_preserves_invariantSubspace (G := G) π H E hE f x
  change inner ℂ yE (Dρ.toContinuousLinearMap f x) =
    inner ℂ yτ (Dτ.toContinuousLinearMap f xτ)
  rw [Dρ.coefficient_formula f hf x yE,
    Dτ.coefficient_formula f hf xτ yτ]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with h
  apply congrArg (fun z : ℂ => hf.toFun h * z)
  change inner ℂ yE
      ⟨π.op h.1 (x : π.H), hE h x x.2⟩ =
    inner ℂ yE
      ⟨π.op h.1 (x : π.H), hE h x x.2⟩
  rfl
-- @node: helper:integrated-form-preserves-invariant-subspace
/-- If [every element of H preserves the subspace E](hyp:hE), then [the integrated
representation of the full group C*-algebra of H sends each vector x in E back into E
under every algebra element a](goal). -/
lemma integratedForm_preserves_invariantSubspace
    (π : GroupUnitaryRepresentation G) [FiniteDimensional ℂ π.H]
    (H : Subgroup G) [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H]
    (E : Submodule ℂ π.H)
    (hE : ∀ h : H, ∀ ξ, ξ ∈ E → π.op h.1 ξ ∈ E)
    (a : FullGroupCStarAlgebra H) (x : E) :
    integratedForm H (restrictUnitary π H.subtype continuous_subtype_val) a
      (x : π.H) ∈ E := by
  classical
  let τ := restrictUnitary π H.subtype continuous_subtype_val
  let N := (fullGroupCStarConstruction H).completion.nullSubmodule
  let F : HaarL1 H → FullGroupCStarAlgebra H := fun f =>
    fullGroupCStarCompletionMap H (Submodule.mkQ N f)
  let S : Set (FullGroupCStarAlgebra H) :=
    ⋂ y : E, (fun b => integratedForm H τ b (y : π.H)) ⁻¹' (E : Set π.H)
  have hSclosed : IsClosed S := by
    apply isClosed_iInter
    intro y
    apply E.closed_of_finiteDimensional.preimage
    have hmap : Continuous (integratedForm H τ :
        FullGroupCStarAlgebra H → (π.H →L[ℂ] π.H)) := map_continuous _
    have heval : Continuous (fun T : π.H →L[ℂ] π.H => T (y : π.H)) := by
      have hbilin := isBoundedBilinearMap_apply (𝕜 := ℂ) (E := π.H) (F := π.H)
      exact (hbilin.isBoundedLinearMap_left (y : π.H)).toContinuousLinearMap.continuous
    exact heval.comp hmap
  have hF_dense : Dense (Set.range F) := by
    have hRange : Set.range F = Set.range (fullGroupCStarCompletionMap H) := by
      ext b
      constructor
      · rintro ⟨f, rfl⟩
        exact ⟨Submodule.mkQ N f, rfl⟩
      · rintro ⟨q, rfl⟩
        obtain ⟨f, hf⟩ := Submodule.mkQ_surjective N q
        refine ⟨f, ?_⟩
        dsimp [F]
        exact congrArg (fullGroupCStarCompletionMap H) hf
    rw [hRange]
    change Dense (Set.range
      (fullGroupCStarConstruction H).completion.completionMap)
    exact (fullGroupCStarConstruction H).completion.dense_range
  have hF_subset : Set.range F ⊆ S := by
    rintro b ⟨f, rfl⟩
    simp only [S, Set.mem_iInter]
    intro y
    change integratedForm H τ
      (fullGroupCStarCompletionMap H (Submodule.mkQ N f)) (y : π.H) ∈ E
    rw [integratedForm_agrees]
    simpa [τ] using integratedL1Form_preserves_invariantSubspace (G := G) π H E hE f y
  have hS : closure (Set.range F) ⊆ S := closure_minimal hF_subset hSclosed
  have haS : a ∈ S := by
    apply hS
    rw [hF_dense.closure_eq]
    exact Set.mem_univ a
  exact Set.mem_iInter.mp haS x
-- @node: helper:integrated-form-restrict-invariant-subspace
/-- If [every element of H preserves the subspace E](hyp:hE), then [applying an element
a of the full group C*-algebra of H in the integrated representation on E gives the
same vector as applying a in the ambient integrated representation, regarded as a
vector of E](goal). -/
lemma integratedForm_restrict_invariantSubspace
    (π : GroupUnitaryRepresentation G) [FiniteDimensional ℂ π.H]
    (H : Subgroup G) [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H]
    (E : Submodule ℂ π.H)
    (hE : ∀ h : H, ∀ ξ, ξ ∈ E → π.op h.1 ξ ∈ E)
    (a : FullGroupCStarAlgebra H) (x : E) :
    integratedForm H (invariantSubspaceRepresentation π H E hE) a x =
      ⟨integratedForm H (restrictUnitary π H.subtype continuous_subtype_val) a
        (x : π.H),
        integratedForm_preserves_invariantSubspace (G := G) π H E hE a x⟩ := by
  classical
  have hcont : Continuous (H.subtype : H → G) := by
    change Continuous (fun h : H => (h : G))
    exact continuous_subtype_val
  let τ := restrictUnitary π H.subtype hcont
  have hτH : τ.H = π.H := rfl
  let xτ : τ.H := hτH.symm ▸ (x : π.H)
  let ρ := invariantSubspaceRepresentation π H E hE
  let L : FullGroupCStarAlgebra H → π.H := fun b =>
    ((integratedForm H ρ b x : E) : π.H)
  let R : FullGroupCStarAlgebra H → π.H := fun b =>
    hτH ▸ integratedForm H τ b xτ
  have hLcont : Continuous L := by
    have hmap : Continuous (integratedForm H ρ :
        FullGroupCStarAlgebra H → (E →L[ℂ] E)) := map_continuous _
    have heval : Continuous (fun T : E →L[ℂ] E => T x) := by
      have hbilin := isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E) (F := E)
      exact (hbilin.isBoundedLinearMap_left x).toContinuousLinearMap.continuous
    exact continuous_subtype_val.comp (heval.comp hmap)
  have hRcont : Continuous R := by
    have hmap : Continuous (integratedForm H τ :
        FullGroupCStarAlgebra H → (τ.H →L[ℂ] τ.H)) := map_continuous _
    have heval : Continuous (fun T : τ.H →L[ℂ] τ.H => T xτ) := by
      have hbilin := isBoundedBilinearMap_apply (𝕜 := ℂ) (E := τ.H) (F := τ.H)
      exact (hbilin.isBoundedLinearMap_left xτ).toContinuousLinearMap.continuous
    have hcast : Continuous (fun v : τ.H => hτH ▸ v) := by
      change Continuous (fun v : π.H => v)
      exact continuous_id
    change Continuous (fun b => hτH ▸ integratedForm H τ b xτ)
    exact hcast.comp (heval.comp hmap)
  let S : Set (FullGroupCStarAlgebra H) := {b | L b = R b}
  have hSclosed : IsClosed S := by
    exact isClosed_eq hLcont hRcont
  let N := (fullGroupCStarConstruction H).completion.nullSubmodule
  let F : HaarL1 H → FullGroupCStarAlgebra H := fun f =>
    fullGroupCStarCompletionMap H (Submodule.mkQ N f)
  have hF_dense : Dense (Set.range F) := by
    have hRange : Set.range F = Set.range (fullGroupCStarCompletionMap H) := by
      ext b
      constructor
      · rintro ⟨f, rfl⟩
        exact ⟨Submodule.mkQ N f, rfl⟩
      · rintro ⟨q, rfl⟩
        obtain ⟨f, hf⟩ := Submodule.mkQ_surjective N q
        refine ⟨f, ?_⟩
        dsimp [F]
        exact congrArg (fullGroupCStarCompletionMap H) hf
    rw [hRange]
    change Dense (Set.range
      (fullGroupCStarConstruction H).completion.completionMap)
    exact (fullGroupCStarConstruction H).completion.dense_range
  have hF_subset : Set.range F ⊆ S := by
    rintro b ⟨f, rfl⟩
    change L (fullGroupCStarCompletionMap H
      (Submodule.mkQ (fullGroupCStarConstruction H).completion.nullSubmodule f)) =
      R (fullGroupCStarCompletionMap H
        (Submodule.mkQ (fullGroupCStarConstruction H).completion.nullSubmodule f))
    change ((integratedForm H ρ
      (fullGroupCStarCompletionMap H
        (Submodule.mkQ (fullGroupCStarConstruction H).completion.nullSubmodule f)) x : E) : π.H) =
      hτH ▸ integratedForm H τ
        (fullGroupCStarCompletionMap H
          (Submodule.mkQ (fullGroupCStarConstruction H).completion.nullSubmodule f)) xτ
    rw [integratedForm_agrees H ρ f, integratedForm_agrees H τ f]
    have hL1 := integratedL1Form_restrict_invariantSubspace (G := G) π H E hE f x
    have hL1' : (integratedL1Form H ρ f x : π.H) =
        hτH ▸ integratedL1Form H τ f xτ := by
      simpa [τ, ρ, xτ, hτH] using congrArg (fun z : E => (z : π.H)) hL1
    exact hL1'
  have hS : closure (Set.range F) ⊆ S := closure_minimal hF_subset hSclosed
  have haS : a ∈ S := by
    apply hS
    rw [hF_dense.closure_eq]
    exact Set.mem_univ a
  apply Subtype.ext
  simpa [L, R, τ, ρ, xτ, hτH] using Set.mem_setOf_eq.mp haS
private lemma groupDimension_quotient_eq_finrank
    (hMoore : IsMooreGroup G)
    (π : GroupIrreducibleRepresentation G) :
    groupDimension G (Quotient.mk (irreducibleGroupRepresentationSetoid G) π) =
      (Module.finrank ℂ π.1.H : ℕ∞) := by
  let t : UnitaryDual G :=
    Quotient.mk (irreducibleGroupRepresentationSetoid G) π
  have hrel :
      Quotient.mk (irreducibleGroupRepresentationSetoid G) (Quotient.out t) =
        Quotient.mk (irreducibleGroupRepresentationSetoid G) π := by
    calc
      Quotient.mk (irreducibleGroupRepresentationSetoid G) (Quotient.out t) = t :=
        Quotient.out_eq t
      _ = Quotient.mk (irreducibleGroupRepresentationSetoid G) π := rfl
  obtain ⟨U, hU⟩ := Quotient.exact hrel
  calc
    groupDimension G t = (Module.finrank ℂ (Quotient.out t).1.H : ℕ∞) := by
      unfold groupDimension HilbertRepresentation.hilbertDimension
      simp [hMoore (Quotient.out t)]
    _ = (Module.finrank ℂ π.1.H : ℕ∞) := by
      exact_mod_cast U.toLinearEquiv.finrank_eq

private def IsMinimalHInvariantSubmodule
    (π : GroupUnitaryRepresentation G) (H : Subgroup G)
    (E : Submodule ℂ π.H) : Prop :=
  E ≠ ⊥ ∧
    (∀ h : H, ∀ ξ, ξ ∈ E → π.op h.1 ξ ∈ E) ∧
    ∀ W : Submodule ℂ π.H, W ≤ E → W ≠ ⊥ →
      (∀ h : H, ∀ ξ, ξ ∈ W → π.op h.1 ξ ∈ W) → W = E

private lemma span_minimalHInvariantSubmodules_eq_top
    (π : GroupUnitaryRepresentation G) [FiniteDimensional ℂ π.H]
    (H : Subgroup G) :
    Submodule.span ℂ
      {ξ : π.H | ∃ E : Submodule ℂ π.H,
        IsMinimalHInvariantSubmodule G π H E ∧ ξ ∈ E} = ⊤ := by
  classical
  let M : Set (Submodule ℂ π.H) :=
    {E | IsMinimalHInvariantSubmodule G π H E}
  let S : Submodule ℂ π.H :=
    Submodule.span ℂ {ξ : π.H | ∃ E, E ∈ M ∧ ξ ∈ E}
  change S = ⊤
  have hSinv : ∀ h : H, ∀ ξ, ξ ∈ S → π.op h.1 ξ ∈ S := by
    intro h ξ hξ
    induction hξ using Submodule.span_induction with
    | mem ξ hξ =>
        rcases hξ with ⟨E, hE, hξE⟩
        apply Submodule.subset_span
        exact ⟨E, hE, hE.2.1 h ξ hξE⟩
    | zero => simp
    | add ξ ζ hξ hζ hξS hζS =>
        rw [map_add]
        exact S.add_mem hξS hζS
    | smul c ξ hξ hξS =>
        rw [map_smul]
        exact S.smul_mem c hξS
  by_contra hStop
  have hSperp_ne : Sᗮ ≠ ⊥ := by
    intro hzero
    apply hStop
    exact Submodule.orthogonal_eq_bot_iff.mp hzero
  have hSperpInv : ∀ h : H, ∀ ξ, ξ ∈ Sᗮ → π.op h.1 ξ ∈ Sᗮ :=
    orthogonalComplement_HInvariant G π H S hSinv
  obtain ⟨E, hESperp, hEne, hEinv, hEmin⟩ :=
    exists_minimalHInvariantSubmoduleBelow G π H Sᗮ hSperp_ne hSperpInv
  have hEminimal : IsMinimalHInvariantSubmodule G π H E :=
    ⟨hEne, hEinv, hEmin⟩
  have hES : E ≤ S := by
    intro ξ hξ
    exact Submodule.subset_span ⟨E, hEminimal, hξ⟩
  have hbot : E = ⊥ := by
    apply le_antisymm
    · intro ξ hξ
      have hξboth : ξ ∈ S ⊓ Sᗮ := ⟨hES hξ, hESperp hξ⟩
      simpa [S.inf_orthogonal_eq_bot] using hξboth
    · exact bot_le
  exact hEne hbot

-- @node: helper:pahor-dimension-fiber-clopen
private lemma groupDimension_fiber_isClopen
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H]
    (K : Subgroup H) [K.Normal] (hP : Assumptions.pahor_group H K) (n : ℕ) :
    IsOpen {q : UnitaryDual H | groupDimension H q = (n : ℕ∞)} ∧
      IsClosed {q : UnitaryDual H | groupDimension H q = (n : ℕ∞)} := by
  classical
  obtain ⟨ι, U, hUopen, _hUdisjoint, hUcover, hUdim⟩ := pahorStatement H K hP
  let d : ι → ℕ∞ := fun i => Classical.choose (hUdim i)
  have hd (i : ι) : ∀ q ∈ U i, groupDimension H q = d i :=
    Classical.choose_spec (hUdim i)
  let A : Set ι := {i | d i = (n : ℕ∞)}
  let B : Set ι := {i | d i ≠ (n : ℕ∞)}
  have hfiber : {q : UnitaryDual H | groupDimension H q = (n : ℕ∞)} =
      ⋃ i ∈ A, U i := by
    ext q
    constructor
    · intro hq
      have hqcover : q ∈ ⋃ i, U i := by
        rw [hUcover]
        exact Set.mem_univ q
      rcases Set.mem_iUnion.mp hqcover with ⟨i, hi⟩
      have hdi : d i = (n : ℕ∞) := (hd i q hi).symm.trans hq
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hdi, hi⟩⟩
    · intro hq
      rcases Set.mem_iUnion.mp hq with ⟨i, hi⟩
      rcases Set.mem_iUnion.mp hi with ⟨hdi, hiU⟩
      exact (hd i q hiU).trans hdi
  have hcompl : {q : UnitaryDual H | groupDimension H q ≠ (n : ℕ∞)} =
      ⋃ i ∈ B, U i := by
    ext q
    constructor
    · intro hq
      have hqcover : q ∈ ⋃ i, U i := by
        rw [hUcover]
        exact Set.mem_univ q
      rcases Set.mem_iUnion.mp hqcover with ⟨i, hi⟩
      have hdi : d i ≠ (n : ℕ∞) := by
        intro hdi
        exact hq ((hd i q hi).trans hdi)
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hdi, hi⟩⟩
    · intro hq hdim
      rcases Set.mem_iUnion.mp hq with ⟨i, hi⟩
      rcases Set.mem_iUnion.mp hi with ⟨hdi, hiU⟩
      exact hdi ((hd i q hiU).symm.trans hdim)
  have hfiberOpen : IsOpen {q : UnitaryDual H | groupDimension H q = (n : ℕ∞)} := by
    rw [hfiber]
    exact isOpen_iUnion fun i => isOpen_iUnion fun _ => hUopen i
  have hcomplOpen : IsOpen {q : UnitaryDual H | groupDimension H q ≠ (n : ℕ∞)} := by
    rw [hcompl]
    exact isOpen_iUnion fun i => isOpen_iUnion fun _ => hUopen i
  have hfiberClosed : IsClosed {q : UnitaryDual H | groupDimension H q = (n : ℕ∞)} := by
    have h := hcomplOpen.isClosed_compl
    convert h using 1
    ext q
    simp
  exact ⟨hfiberOpen, hfiberClosed⟩

private lemma groupIntegratedRepresentation_unitaryEquivalent_of_groupUnitaryEquivalent
    (π σ : GroupUnitaryRepresentation G)
    (h : GroupRepresentationUnitaryEquivalent G π σ) :
    (groupIntegratedRepresentation G π).UnitaryEquivalent
      (groupIntegratedRepresentation G σ) := by
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  have hq : Quotient.mk (groupRepresentationSetoid G) π =
      Quotient.mk (groupRepresentationSetoid G) σ := Quotient.sound h
  have hall := congrArg (blackadar_full_group_representation_classes_equiv G) hq
  rw [blackadar_full_group_representation_classes_equiv_spec G π,
    blackadar_full_group_representation_classes_equiv_spec G σ] at hall
  have hFull : (integratedHilbertRepresentation G π).UnitaryEquivalent
      (integratedHilbertRepresentation G σ) := Quotient.exact hall
  have hinst : groupAlgebraCStar G =
      (by
        letI : MeasurableSpace G := borel G
        letI : BorelSpace G := ⟨rfl⟩
        exact fullGroupCStarAlgebra_inst G) := by rfl
  simpa only [groupIntegratedRepresentation, hinst] using hFull

private lemma groupRestriction_weaklyContained_in_minimal_dimension_fiber
    (π : GroupUnitaryRepresentation G) [FiniteDimensional ℂ π.H]
    (hπ : π.IsIrreducible) (H : Subgroup G) [H.Normal]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H]
    (hMooreH : IsMooreGroup H)
    (E₀ : Submodule ℂ π.H)
    (hE₀min : IsMinimalHInvariantSubmodule G π H E₀) :
    groupWeaklyContained H (restrictUnitary π H.subtype continuous_subtype_val)
      {q : UnitaryDual H |
        groupDimension H q = (Module.finrank ℂ E₀ : ℕ∞)} := by
  classical
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  have hcont : Continuous (H.subtype : H → G) := by
    change Continuous (fun h : H => (h : G))
    exact continuous_subtype_val
  let τ := restrictUnitary π H.subtype hcont
  let hτH : τ.H = π.H := rfl
  let X : Set (UnitaryDual H) :=
    {q | groupDimension H q = (Module.finrank ℂ E₀ : ℕ∞)}
  change HilbertRepresentation.WeaklyContained (groupIntegratedRepresentation H τ)
    ((fun σ : UnitaryDual H =>
      groupIntegratedRepresentation H (Quotient.out σ).1) '' X)
  intro a ha
  change integratedForm H τ a = 0
  have hkillMinimal : ∀ E : Submodule ℂ π.H,
      IsMinimalHInvariantSubmodule G π H E →
      ∀ x : π.H, x ∈ E → integratedForm H τ a (hτH.symm ▸ x) = 0 := by
    intro E hE x hx
    let hEinv : ∀ h : H, ∀ ξ, ξ ∈ E → π.op h.1 ξ ∈ E := hE.2.1
    let ρ : GroupUnitaryRepresentation H := invariantSubspaceRepresentation π H E hEinv
    let xτ : τ.H := hτH.symm ▸ (x : π.H)
    have hρirr : ρ.IsIrreducible :=
      invariantSubspaceRepresentation_irreducible π H E hEinv hE.1 hE.2.2
    let σ : GroupIrreducibleRepresentation H := ⟨ρ, hρirr⟩
    let q : UnitaryDual H := Quotient.mk (irreducibleGroupRepresentationSetoid H) σ
    have hdim : groupDimension H q = (Module.finrank ℂ E₀ : ℕ∞) := by
      calc
        groupDimension H q = (Module.finrank ℂ σ.1.H : ℕ∞) :=
          groupDimension_quotient_eq_finrank H hMooreH σ
        _ = (Module.finrank ℂ E₀ : ℕ∞) := by
          have hfin : Module.finrank ℂ σ.1.H = Module.finrank ℂ E₀ := by
            change Module.finrank ℂ E = Module.finrank ℂ E₀
            exact (minimal_H_submodules_have_same_dimension G π hπ H E₀ E
              hE₀min.1 hE.1 hE₀min.2.1 hE.2.1 hE₀min.2.2 hE.2.2).symm
          exact_mod_cast hfin
    have hkernelQ : a ∈
        (groupIntegratedRepresentation H (Quotient.out q).1).kernel :=
      ha _ ⟨q, hdim, rfl⟩
    have hqrep :
        Quotient.mk (irreducibleGroupRepresentationSetoid H) (Quotient.out q) =
          Quotient.mk (irreducibleGroupRepresentationSetoid H) σ := by
      calc
        Quotient.mk (irreducibleGroupRepresentationSetoid H) (Quotient.out q) = q :=
          Quotient.out_eq q
        _ = Quotient.mk (irreducibleGroupRepresentationSetoid H) σ := rfl
    have hgroupEq : GroupRepresentationUnitaryEquivalent H
        (Quotient.out q).1 ρ := Quotient.exact hqrep
    have hkernelEq := HilbertRepresentation.kernel_eq_of_unitaryEquivalent
      (groupIntegratedRepresentation_unitaryEquivalent_of_groupUnitaryEquivalent H
        (Quotient.out q).1 ρ hgroupEq)
    have hkernelρ : a ∈ (groupIntegratedRepresentation H ρ).kernel := by
      rw [← hkernelEq]
      exact hkernelQ
    have hρzero : integratedForm H ρ a = 0 := by
      change (groupIntegratedRepresentation H ρ).ρ a = 0 at hkernelρ
      change integratedForm H ρ a = 0 at hkernelρ
      exact hkernelρ
    have hrestrict := integratedForm_restrict_invariantSubspace
      (G := G) π H E hEinv a ⟨x, hx⟩
    have hvalue : ((integratedForm H ρ a ⟨x, hx⟩ : E) : π.H) =
        hτH ▸ integratedForm H τ a xτ := by
      simpa [τ, ρ, xτ, hτH] using
        congrArg (fun z : E => (z : π.H)) hrestrict
    have hzero : ((integratedForm H ρ a ⟨x, hx⟩ : E) : π.H) = 0 :=
      congrArg (fun z : E => (z : π.H)) (congrArg (fun S => S ⟨x, hx⟩) hρzero)
    have hzero' : Equiv.cast hτH (integratedForm H τ a xτ) = 0 := by
      calc
        Equiv.cast hτH (integratedForm H τ a xτ) =
            ((integratedForm H ρ a ⟨x, hx⟩ : E) : π.H) := hvalue.symm
        _ = 0 := hzero
    have hcastZero : Equiv.cast hτH (0 : τ.H) = (0 : π.H) := by
      rw [Equiv.cast_eq_iff_heq]
      cases hτH
      rfl
    have hxzero : integratedForm H τ a xτ = 0 := by
      have hzeroCast : Equiv.cast hτH (integratedForm H τ a xτ) = Equiv.cast hτH 0 := by
        rw [hzero']
        exact hcastZero.symm
      exact (Equiv.cast hτH).injective hzeroCast
    simpa only [xτ] using hxzero
  have hkillSpan : ∀ x : π.H,
      x ∈ Submodule.span ℂ
        {ξ : π.H | ∃ E : Submodule ℂ π.H,
          IsMinimalHInvariantSubmodule G π H E ∧ ξ ∈ E} →
      integratedForm H τ a (hτH.symm ▸ x) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem ξ hξ =>
        rcases hξ with ⟨E, hE, hξE⟩
        exact hkillMinimal E hE ξ hξE
    | zero =>
        cases hτH
        exact map_zero (integratedForm H τ a)
    | add ξ ζ hξ hζ hξ' hζ' =>
        have hcast : hτH.symm ▸ (ξ + ζ) = (hτH.symm ▸ ξ) + (hτH.symm ▸ ζ) := by
          cases hτH
          rfl
        rw [hcast, map_add, hξ', hζ']
        simp
    | smul c ξ hξ hξ' =>
        have hcast : hτH.symm ▸ (c • ξ) = c • (hτH.symm ▸ ξ) := by
          cases hτH
          rfl
        rw [hcast, map_smul, hξ']
        simp
  apply ContinuousLinearMap.ext
  intro x
  have hspan := span_minimalHInvariantSubmodules_eq_top (G := G) π H
  have hxspan : hτH ▸ x ∈ Submodule.span ℂ
      {ξ : π.H | ∃ E : Submodule ℂ π.H,
        IsMinimalHInvariantSubmodule G π H E ∧ ξ ∈ E} := by
    rw [hspan]
    exact Submodule.mem_top
  have hzero := hkillSpan (hτH ▸ x) hxspan
  cases hτH
  simpa using hzero
private lemma finrank_is_multiple_of_minimal_H_submodule
    (π : GroupUnitaryRepresentation G) [FiniteDimensional ℂ π.H]
    (hπ : π.IsIrreducible) (H : Subgroup G) [H.Normal]
    (E₀ : Submodule ℂ π.H) (hE₀ne : E₀ ≠ ⊥)
    (hE₀inv : ∀ h : H, ∀ ξ, ξ ∈ E₀ → π.op h.1 ξ ∈ E₀)
    (hE₀min : ∀ W : Submodule ℂ π.H, W ≤ E₀ → W ≠ ⊥ →
      (∀ h : H, ∀ ξ, ξ ∈ W → π.op h.1 ξ ∈ W) → W = E₀) :
    ∃ m : ℕ, Module.finrank ℂ π.H = m * Module.finrank ℂ E₀ := by
  classical
  have hmain : ∀ n : ℕ, ∀ S : Submodule ℂ π.H,
      Module.finrank ℂ S = n →
      (∀ h : H, ∀ ξ, ξ ∈ S → π.op h.1 ξ ∈ S) →
      ∃ m : ℕ, Module.finrank ℂ S = m * Module.finrank ℂ E₀ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hSdim hSinv
      by_cases hSne : S = ⊥
      · subst S
        refine ⟨0, ?_⟩
        simp
      · obtain ⟨A, hAS, hAne, hAinv, hAmin⟩ :=
          exists_minimalHInvariantSubmoduleBelow G π H S hSne hSinv
        have hAdim : Module.finrank ℂ A = Module.finrank ℂ E₀ :=
          minimal_H_submodules_have_same_dimension G π hπ H E₀ A
            hE₀ne hAne hE₀inv hAinv hE₀min hAmin |>.symm
        let S' : Submodule ℂ π.H := Aᗮ ⊓ S
        have hS'inv : ∀ h : H, ∀ ξ, ξ ∈ S' → π.op h.1 ξ ∈ S' := by
          intro h ξ hξ
          change ξ ∈ Aᗮ ∧ ξ ∈ S at hξ
          exact ⟨orthogonalComplement_HInvariant G π H A hAinv h ξ hξ.1,
            hSinv h ξ hξ.2⟩
        have hsplit : Module.finrank ℂ A + Module.finrank ℂ S' =
            Module.finrank ℂ S := by
          exact Submodule.finrank_add_inf_finrank_orthogonal hAS
        have hApos : 0 < Module.finrank ℂ A := by
          have hAneq : Module.finrank ℂ A ≠ 0 := by
            intro hzero
            exact hAne (Submodule.finrank_eq_zero.mp hzero)
          omega
        have hS'dim : Module.finrank ℂ S' < n := by
          rw [← hSdim]
          omega
        obtain ⟨m, hm⟩ := ih (Module.finrank ℂ S') hS'dim S' rfl hS'inv
        refine ⟨m + 1, ?_⟩
        calc
          Module.finrank ℂ S = Module.finrank ℂ A + Module.finrank ℂ S' := hsplit.symm
          _ = Module.finrank ℂ E₀ + m * Module.finrank ℂ E₀ := by rw [hAdim, hm]
          _ = (m + 1) * Module.finrank ℂ E₀ := by ring
  have htopinv : ∀ h : H, ∀ ξ : π.H,
      ξ ∈ (⊤ : Submodule ℂ π.H) → π.op h.1 ξ ∈ (⊤ : Submodule ℂ π.H) := by
    intro h ξ _
    exact Submodule.mem_top
  obtain ⟨m, hm⟩ := hmain (Module.finrank ℂ (⊤ : Submodule ℂ π.H)) ⊤ rfl htopinv
  refine ⟨m, ?_⟩
  calc
    Module.finrank ℂ π.H = Module.finrank ℂ (⊤ : Submodule ℂ π.H) := by simp
    _ = m * Module.finrank ℂ E₀ := hm

-- @node: helper:restriction-irreducible-constituent
/-- If [the finite-dimensional unitary representation π is irreducible](hyp:hπ), then
[its restriction to a locally compact Hausdorff subgroup H contains an irreducible
unitary representation of H, embedded by a complex-linear isometry that intertwines
the actions of H](goal). -/
lemma exists_irreducible_restriction_constituent
    (π : GroupUnitaryRepresentation G) (H : Subgroup G)
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [FiniteDimensional ℂ π.H] (hπ : π.IsIrreducible) :
    ∃ σ : GroupIrreducibleRepresentation H,
      ∃ U : σ.1.H →ₗᵢ[ℂ] π.H,
        ∀ h ξ, U (σ.1.op h ξ) = π.op h.1 (U ξ) := by
  classical
  letI : Nontrivial π.H := hπ.1
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : π.H)
  have htopne : (⊤ : Submodule ℂ π.H) ≠ ⊥ := by
    intro h
    have hξbot : ξ ∈ (⊥ : Submodule ℂ π.H) := by
      rw [← h]
      exact Submodule.mem_top
    exact hξ (by simpa using hξbot)
  have htopInv : ∀ h : H, ∀ x : π.H,
      x ∈ (⊤ : Submodule ℂ π.H) → π.op h.1 x ∈ (⊤ : Submodule ℂ π.H) := by
    intro h x _
    exact Submodule.mem_top
  obtain ⟨E, _, hEne, hEinv, hEmin⟩ :=
    exists_minimalHInvariantSubmoduleBelow G π H ⊤ htopne htopInv
  let ρ : GroupUnitaryRepresentation H := invariantSubspaceRepresentation π H E hEinv
  have hρirr : ρ.IsIrreducible :=
    invariantSubspaceRepresentation_irreducible π H E hEinv hEne hEmin
  let σ : GroupIrreducibleRepresentation H := ⟨ρ, hρirr⟩
  let U : σ.1.H →ₗᵢ[ℂ] π.H :=
    { toLinearMap := E.subtype
      norm_map' := fun _ => rfl }
  refine ⟨σ, U, ?_⟩
  intro h x
  change ((ρ.op h (x : E) : E) : π.H) = π.op h.1 (x : E)
  rfl

/-- If [E is a nonzero subspace of a finite-dimensional unitary representation π](hyp:hEne)
and [every element of the subgroup K preserves E](hyp:hEinv), then [there is an irreducible
unitary representation of K with a complex-linear isometric embedding into the space
of π whose image lies in E and which intertwines the actions of K](goal). -/
lemma exists_irreducible_constituent_in_submodule
    (π : GroupUnitaryRepresentation G) (K : Subgroup G)
    [IsTopologicalGroup K] [LocallyCompactSpace K] [T2Space K]
    [FiniteDimensional ℂ π.H] (E : Submodule ℂ π.H) (hEne : E ≠ ⊥)
    (hEinv : ∀ k : K, ∀ ξ, ξ ∈ E → π.op k.1 ξ ∈ E) :
    ∃ σ : GroupIrreducibleRepresentation K,
      ∃ U : σ.1.H →ₗᵢ[ℂ] π.H,
        (∀ ξ, U ξ ∈ E) ∧ (∀ k ξ, U (σ.1.op k ξ) = π.op k.1 (U ξ)) := by
  classical
  obtain ⟨V, hVE, hVne, hVinv, hVmin⟩ :=
    exists_minimalHInvariantSubmoduleBelow G π K E hEne hEinv
  let ρ : GroupUnitaryRepresentation K := invariantSubspaceRepresentation π K V hVinv
  have hρ : ρ.IsIrreducible :=
    invariantSubspaceRepresentation_irreducible π K V hVinv hVne hVmin
  let σ : GroupIrreducibleRepresentation K := ⟨ρ, hρ⟩
  let U : σ.1.H →ₗᵢ[ℂ] π.H := {
    toLinearMap := V.subtype
    norm_map' := fun _ ↦ rfl }
  refine ⟨σ, U, ?_, ?_⟩
  · intro ξ
    exact hVE ξ.2
  · intro k ξ
    rfl
private lemma groupWeakContainment_passes_to_invariantSubspace
    (π : GroupUnitaryRepresentation G) [FiniteDimensional ℂ π.H]
    (H : Subgroup G) [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H]
    (E : Submodule ℂ π.H)
    (hEinv : ∀ h : H, ∀ ξ, ξ ∈ E → π.op h.1 ξ ∈ E)
    (X : Set (UnitaryDual H))
    (hweak : groupWeaklyContained H
      (restrictUnitary π H.subtype continuous_subtype_val) X) :
    groupWeaklyContained H (invariantSubspaceRepresentation π H E hEinv) X := by
  classical
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  let τ := restrictUnitary π H.subtype continuous_subtype_val
  let ρ := invariantSubspaceRepresentation π H E hEinv
  intro a ha
  change a ∈ (groupIntegratedRepresentation H ρ).kernel
  let a' : FullGroupCStarAlgebra H := a
  have hτzero : integratedForm H τ a' = 0 := by
    have hz := hweak a ha
    change (groupIntegratedRepresentation H τ).ρ a = 0 at hz
    change integratedForm H τ a' = 0
    exact hz
  change integratedForm H ρ a' = 0
  apply ContinuousLinearMap.ext
  intro x
  rw [integratedForm_restrict_invariantSubspace (G := G) π H E hEinv a' x]
  have hxzero : integratedForm H τ a (x : π.H) = 0 := by
    exact congrArg (fun T : π.H →L[ℂ] π.H => T (x : π.H)) hτzero
  exact Subtype.ext hxzero

private lemma groupWeaklyContained_irreducible_iff_mem_closure
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H]
    (σ : GroupIrreducibleRepresentation H) (X : Set (UnitaryDual H)) :
    groupWeaklyContained H σ.1 X ↔
      Quotient.mk (irreducibleGroupRepresentationSetoid H) σ ∈ closure X := by
  classical
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  let q : UnitaryDual H :=
    Quotient.mk (irreducibleGroupRepresentationSetoid H) σ
  have hrel :
      Quotient.mk (irreducibleGroupRepresentationSetoid H) (Quotient.out q) =
        Quotient.mk (irreducibleGroupRepresentationSetoid H) σ := by
    calc
      Quotient.mk (irreducibleGroupRepresentationSetoid H) (Quotient.out q) = q :=
        Quotient.out_eq q
      _ = Quotient.mk (irreducibleGroupRepresentationSetoid H) σ := rfl
  have hclass : GroupRepresentationUnitaryEquivalent H (Quotient.out q).1 σ.1 :=
    Quotient.exact hrel
  have hkernelEq := HilbertRepresentation.kernel_eq_of_unitaryEquivalent
    (groupIntegratedRepresentation_unitaryEquivalent_of_groupUnitaryEquivalent H
      (Quotient.out q).1 σ.1 hclass)
  have hweakEq : groupWeaklyContained H (Quotient.out q).1 X ↔
      groupWeaklyContained H σ.1 X := by
    constructor
    · intro h a ha
      have hz := h a ha
      exact hkernelEq ▸ hz
    · intro h a ha
      have hz := h a ha
      exact hkernelEq.symm ▸ hz
  exact hweakEq.symm.trans (groupWeaklyContained_iff_mem_closure H q X)

private lemma restrictionWeakContainment_minimalClass_mem_closure
    (π : GroupUnitaryRepresentation G) [FiniteDimensional ℂ π.H]
    (H : Subgroup G) [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H]
    (E : Submodule ℂ π.H) (hEmin : IsMinimalHInvariantSubmodule G π H E)
    (X : Set (UnitaryDual H))
    (hweak : groupWeaklyContained H
      (restrictUnitary π H.subtype continuous_subtype_val) X) :
    Quotient.mk (irreducibleGroupRepresentationSetoid H)
      ⟨invariantSubspaceRepresentation π H E hEmin.2.1,
        invariantSubspaceRepresentation_irreducible π H E hEmin.2.1
          hEmin.1 hEmin.2.2⟩ ∈ closure X := by
  have hρweak := groupWeakContainment_passes_to_invariantSubspace
    (G := G) π H E hEmin.2.1 X hweak
  exact (groupWeaklyContained_irreducible_iff_mem_closure (H := H)
    ⟨invariantSubspaceRepresentation π H E hEmin.2.1,
      invariantSubspaceRepresentation_irreducible π H E hEmin.2.1
        hEmin.1 hEmin.2.2⟩ X).mp hρweak

private lemma restrictionWeaklyContained_iff_minimalDimension
    (π : GroupUnitaryRepresentation G) [FiniteDimensional ℂ π.H]
    (hπ : π.IsIrreducible) (H : Subgroup G) [H.Normal]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H]
    (hMooreH : IsMooreGroup H)
    (E₀ : Submodule ℂ π.H)
    (hE₀min : IsMinimalHInvariantSubmodule G π H E₀)
    (n : ℕ)
    (hXclosed : IsClosed
      {q : UnitaryDual H | groupDimension H q = (n : ℕ∞)}) :
    groupWeaklyContained H (restrictUnitary π H.subtype continuous_subtype_val)
      {q : UnitaryDual H | groupDimension H q = (n : ℕ∞)} ↔
        Module.finrank ℂ E₀ = n := by
  classical
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  let ρ : GroupUnitaryRepresentation H :=
    invariantSubspaceRepresentation π H E₀ hE₀min.2.1
  have hρirr : ρ.IsIrreducible :=
    invariantSubspaceRepresentation_irreducible π H E₀ hE₀min.2.1
      hE₀min.1 hE₀min.2.2
  let σ : GroupIrreducibleRepresentation H := ⟨ρ, hρirr⟩
  constructor
  · intro hweak
    have hclose := restrictionWeakContainment_minimalClass_mem_closure
      (G := G) π H E₀ hE₀min
      {q : UnitaryDual H | groupDimension H q = (n : ℕ∞)} hweak
    have hmem : Quotient.mk (irreducibleGroupRepresentationSetoid H) σ ∈
        {q : UnitaryDual H | groupDimension H q = (n : ℕ∞)} :=
      hXclosed.closure_eq ▸ hclose
    change groupDimension H
      (Quotient.mk (irreducibleGroupRepresentationSetoid H) σ) = (n : ℕ∞) at hmem
    rw [groupDimension_quotient_eq_finrank H hMooreH σ] at hmem
    exact_mod_cast hmem
  · intro hdim
    simpa [hdim] using groupRestriction_weaklyContained_in_minimal_dimension_fiber
      (G := G) π hπ H hMooreH E₀ hE₀min

-- @node: thm:pedersen-length-bound
/-- If [G is second countable and every irreducible unitary representation of G is
finite dimensional](hyp:hG), then [the Pedersen length of G is strictly less than ω](goal). -/
theorem pedersenLength_lt_omega (hG : Assumptions.pedersen_length_bound_group G) :
    groupPedersenLength G < omega0 := by
  classical
  obtain ⟨hCount, hMoore⟩ := hG
  obtain ⟨H₀, hchar, hindex, hcompactTarget, hcomm⟩ := (robertsonStatement G).mp hMoore
  have hSelected : Assumptions.pedersen_length_bound_subgroup_choice G H₀ :=
    ⟨hchar, hindex, hcompactTarget, hcomm⟩
  have hchar := hSelected.1
  have hindex := hSelected.2.1
  have hcomm := hSelected.2.2.2
  have hchar' : IsTopologicallyCharacteristic G H₀ := hchar
  have hH₀normal : H₀.Normal := by
    change IsTopologicallyCharacteristic G H₀ at hchar'
    refine ⟨fun n hn g => ?_⟩
    let e : G ≃ₜ* G :=
      { MulAut.conj g with
        continuous_toFun := IsTopologicalGroup.continuous_conj g
        continuous_invFun := by
          change Continuous (fun h : G => g⁻¹ * h * g)
          exact (continuous_const.mul continuous_id).mul continuous_const }
    exact (hchar' e n).mpr hn
  letI : H₀.Normal := hH₀normal
  let H : Subgroup G := H₀.topologicalClosure
  letI : H.Normal := H₀.is_normal_topologicalClosure
  letI : H₀.FiniteIndex := hindex
  have hHindex : H.FiniteIndex := Subgroup.finiteIndex_of_le H₀.le_topologicalClosure
  letI : H.FiniteIndex := hHindex
  have hHopen : IsOpen (H : Set G) :=
    H.isOpen_of_isClosed_of_finiteIndex H₀.isClosed_topologicalClosure
  have hHclosed : IsClosed (H : Set G) := Subgroup.isClosed_of_isOpen H hHopen
  letI : SecondCountableTopology G := hCount
  letI : LocallyCompactSpace H := closedSubgroup_locallyCompact G H hHclosed
  have hSecondH : SecondCountableTopology H :=
    (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ H)).secondCountableTopology
  letI : SecondCountableTopology H := hSecondH
  have hMooreH : IsMooreGroup H := mooreFiniteIndexStatement G hMoore H hHopen hHindex
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  have hcommH : IsCompact (closure (commutator H : Set H)) := by
    simpa [H] using
      Toolkit.Tricks.Topology.isCompact_commutator_closure_topologicalClosure H₀ hcomm
  have hSelectedClosed : Assumptions.pedersen_length_bound_subgroup_closed G H :=
    ⟨hHclosed, hcommH⟩
  have hHclosed := hSelectedClosed.1
  have hcommH := hSelectedClosed.2
  let K : Subgroup H := (commutator H).topologicalClosure
  letI : K.Normal := Subgroup.is_normal_topologicalClosure (commutator H)
  have hKcompact : IsCompact (K : Set H) := by
    change IsCompact (closure (commutator H : Set H))
    exact hcommH
  have hcommMem : ∀ x y : H, x * y * x⁻¹ * y⁻¹ ∈ K := by
    intro x y
    have hxy : ⁅x, y⁆ ∈ commutator H := by
      change ⁅x, y⁆ ∈ ⁅(⊤ : Subgroup H), ⊤⁆
      exact Subgroup.commutator_mem_commutator (by simp) (by simp)
    change ⁅x, y⁆ ∈ K
    exact (commutator H).le_topologicalClosure hxy
  have hPahor : Assumptions.pahor_group H K :=
    ⟨hSecondH, mooreGroup_typeI H hMooreH, hKcompact, hcommMem⟩
  let X : ℕ → Set (UnitaryDual H) := fun n =>
    {q | groupDimension H q = (n : ℕ∞)}
  let Y : ℕ → Set (UnitaryDual G) := fun n =>
    {q | restrictionWeaklyContained G H hHclosed q (X n)}
  let Yc : ℕ → Set (UnitaryDual G) := fun n =>
    {q | restrictionWeaklyContained G H hHclosed q (X n)ᶜ}
  have hFiber (n : ℕ) : IsOpen (X n) ∧ IsClosed (X n) := by
    simpa [X] using groupDimension_fiber_isClopen (H := H) K hPahor n
  have hExistsE (q : UnitaryDual G) :
      ∃ E : Submodule ℂ (Quotient.out q).1.H,
        IsMinimalHInvariantSubmodule G (Quotient.out q).1 H E := by
    let π : GroupUnitaryRepresentation G := (Quotient.out q).1
    letI : FiniteDimensional ℂ π.H := hMoore (Quotient.out q)
    have hπ : π.IsIrreducible := (Quotient.out q).2
    letI : Nontrivial π.H := hπ.1
    obtain ⟨ξ, hξ⟩ := exists_ne (0 : π.H)
    have htopne : (⊤ : Submodule ℂ π.H) ≠ ⊥ := by
      intro htop
      have hξbot : ξ ∈ (⊥ : Submodule ℂ π.H) := by
        rw [← htop]
        exact Submodule.mem_top
      exact hξ (by simpa using hξbot)
    have htopinv : ∀ h : H, ∀ ζ : π.H,
        ζ ∈ (⊤ : Submodule ℂ π.H) → π.op h.1 ζ ∈ (⊤ : Submodule ℂ π.H) := by
      intro h ζ _
      exact Submodule.mem_top
    obtain ⟨E, _, hEne, hEinv, hEmin⟩ :=
      exists_minimalHInvariantSubmoduleBelow G π H ⊤ htopne htopinv
    exact ⟨E, ⟨hEne, hEinv, hEmin⟩⟩
  let E : (q : UnitaryDual G) → Submodule ℂ (Quotient.out q).1.H :=
    fun q => Classical.choose (hExistsE q)
  have hEmin (q : UnitaryDual G) :
      IsMinimalHInvariantSubmodule G (Quotient.out q).1 H (E q) :=
    Classical.choose_spec (hExistsE q)
  have hYmember (q : UnitaryDual G) (n : ℕ) :
      q ∈ Y n ↔ Module.finrank ℂ (E q) = n := by
    let π : GroupUnitaryRepresentation G := (Quotient.out q).1
    letI : FiniteDimensional ℂ π.H := hMoore (Quotient.out q)
    have hπ : π.IsIrreducible := (Quotient.out q).2
    change groupWeaklyContained H (restrictUnitary π H.subtype continuous_subtype_val)
      {r : UnitaryDual H | groupDimension H r = (n : ℕ∞)} ↔ _
    exact restrictionWeaklyContained_iff_minimalDimension
      (G := G) π hπ H hMooreH (E q) (hEmin q) n (hFiber n).2
  have hYcomp (n : ℕ) :
      (Y n)ᶜ = Yc n := by
    ext q
    constructor
    · intro hq
      have hdne : Module.finrank ℂ (E q) ≠ n := by
        intro hd
        exact hq ((hYmember q n).2 hd)
      let π : GroupUnitaryRepresentation G := (Quotient.out q).1
      letI : FiniteDimensional ℂ π.H := hMoore (Quotient.out q)
      have hπ : π.IsIrreducible := (Quotient.out q).2
      have hweak := groupRestriction_weaklyContained_in_minimal_dimension_fiber
        (G := G) π hπ H hMooreH (E q) (hEmin q)
      have hsubset : X (Module.finrank ℂ (E q)) ⊆ (X n)ᶜ := by
        intro r hr
        change groupDimension H r = (Module.finrank ℂ (E q) : ℕ∞) at hr
        change groupDimension H r ≠ (n : ℕ∞)
        intro hdim
        apply hdne
        exact_mod_cast hr.symm.trans hdim
      have hweakComp : groupWeaklyContained H
          (restrictUnitary π H.subtype continuous_subtype_val) ((X n)ᶜ) := by
        intro a ha
        apply hweak a
        intro ρ hρ
        rcases hρ with ⟨r, hr, rfl⟩
        exact ha (groupIntegratedRepresentation H (Quotient.out r).1)
          ⟨r, hsubset hr, rfl⟩
      change groupWeaklyContained H
        (restrictUnitary (Quotient.out q).1 H.subtype continuous_subtype_val) ((X n)ᶜ)
      simpa [π] using hweakComp
    · intro hqcomp hq
      have hdimE := (hYmember q n).mp hq
      let π : GroupUnitaryRepresentation G := (Quotient.out q).1
      have hπ : π.IsIrreducible := (Quotient.out q).2
      letI : FiniteDimensional ℂ π.H := hMoore (Quotient.out q)
      change restrictionWeaklyContained G H hHclosed q ((X n)ᶜ) at hqcomp
      change groupWeaklyContained H
        (restrictUnitary (Quotient.out q).1 H.subtype continuous_subtype_val) ((X n)ᶜ) at hqcomp
      have hweakComp : groupWeaklyContained H
          (restrictUnitary π H.subtype continuous_subtype_val) ((X n)ᶜ) := by
        simpa [π] using hqcomp
      have hclassClose := restrictionWeakContainment_minimalClass_mem_closure
        (G := G) π H (E q) (hEmin q) ((X n)ᶜ) hweakComp
      have hclassMem :
          Quotient.mk (irreducibleGroupRepresentationSetoid H)
            ⟨invariantSubspaceRepresentation π H (E q) (hEmin q).2.1,
              invariantSubspaceRepresentation_irreducible π H (E q) (hEmin q).2.1
                (hEmin q).1 (hEmin q).2.2⟩ ∈ (X n)ᶜ :=
        (hFiber n).1.isClosed_compl.closure_eq ▸ hclassClose
      change groupDimension H
          (Quotient.mk (irreducibleGroupRepresentationSetoid H)
            ⟨invariantSubspaceRepresentation π H (E q) (hEmin q).2.1,
              invariantSubspaceRepresentation_irreducible π H (E q) (hEmin q).2.1
                (hEmin q).1 (hEmin q).2.2⟩) ≠ (n : ℕ∞) at hclassMem
      have hclassDim := groupDimension_quotient_eq_finrank H hMooreH
        (⟨invariantSubspaceRepresentation π H (E q) (hEmin q).2.1,
          invariantSubspaceRepresentation_irreducible π H (E q) (hEmin q).2.1
            (hEmin q).1 (hEmin q).2.2⟩ : GroupIrreducibleRepresentation H)
      apply hclassMem
      rw [hclassDim]
      exact_mod_cast hdimE
  have hYopen (n : ℕ) : IsOpen (Y n) := by
    have hYcclosed : IsClosed (Yc n) := by
      simpa [Yc] using restrictionWeakContainment_isClosed G H hHclosed ((X n)ᶜ)
    have hYeq : Y n = (Yc n)ᶜ := by
      have h := congrArg (fun S : Set (UnitaryDual G) => Sᶜ) (hYcomp n)
      simpa using h
    rw [hYeq]
    exact hYcclosed.isOpen_compl
  have hCover : (⋃ n : ℕ, Y n) = Set.univ := by
    ext q
    constructor
    · intro _
      exact Set.mem_univ q
    · intro _
      obtain ⟨E₀, hE₀min⟩ := hExistsE q
      let π : GroupUnitaryRepresentation G := (Quotient.out q).1
      letI : FiniteDimensional ℂ π.H := hMoore (Quotient.out q)
      have hπ : π.IsIrreducible := (Quotient.out q).2
      let n := Module.finrank ℂ E₀
      have hweak := groupRestriction_weaklyContained_in_minimal_dimension_fiber
        (G := G) π hπ H hMooreH E₀ hE₀min
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      simpa [Y, restrictionWeaklyContained, n] using hweak
  have hDisjoint : Pairwise (fun i j : ℕ => Disjoint (Y i) (Y j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro q hi hj
    have hi' := (hYmember q i).mp hi
    have hj' := (hYmember q j).mp hj
    omega
  have hRange (n : ℕ) :
      (groupNaturalWeight G '' Y n).Finite ∧
        (groupNaturalWeight G '' Y n).ncard ≤ H.index := by
    let v : Fin H.index → ℕ := fun k => (k.1 + 1) * n
    let F : Set ℕ := Set.range v
    have hFfinite : F.Finite := Set.finite_range v
    have hFcard : F.ncard ≤ H.index := by
      have heq : F = v '' (Set.univ : Set (Fin H.index)) := by
        ext m
        simp [F]
      calc
        F.ncard = (v '' (Set.univ : Set (Fin H.index))).ncard := congrArg Set.ncard heq
        _ ≤ (Set.univ : Set (Fin H.index)).ncard := Set.ncard_image_le
        _ = H.index := by simp
    have hValues : groupNaturalWeight G '' Y n ⊆ F := by
      rintro w ⟨q, hq, rfl⟩
      let π : GroupUnitaryRepresentation G := (Quotient.out q).1
      letI : FiniteDimensional ℂ π.H := hMoore (Quotient.out q)
      have hπ : π.IsIrreducible := (Quotient.out q).2
      let E₀ := E q
      have hE₀min := hEmin q
      have hdimE : Module.finrank ℂ E₀ = n := (hYmember q n).mp hq
      obtain ⟨m, hm⟩ := finrank_is_multiple_of_minimal_H_submodule
        (G := G) π hπ H E₀ hE₀min.1 hE₀min.2.1 hE₀min.2.2
      have hbound := finrank_le_index_mul_finrank_of_invariant
        (G := G) π hπ H E₀ hE₀min.1 hE₀min.2.1
      have hE₀neZero : Module.finrank ℂ E₀ ≠ 0 := by
        intro hz
        exact hE₀min.1 (Submodule.finrank_eq_zero.mp hz)
      have hE₀pos : 0 < Module.finrank ℂ E₀ := Nat.pos_of_ne_zero hE₀neZero
      have hmpos : 1 ≤ m := by
        by_contra hmpos
        have hm0 : m = 0 := by omega
        have hπzero : Module.finrank ℂ π.H = 0 := by simpa [hm0] using hm
        have hπrankne : Module.finrank ℂ π.H ≠ 0 := by
          letI : Nontrivial π.H := hπ.1
          obtain ⟨ξ, hξ⟩ := exists_ne (0 : π.H)
          intro hz
          have htopbot : (⊤ : Submodule ℂ π.H) = ⊥ := by
            apply Submodule.finrank_eq_zero.mp
            simpa using hz
          have hξbot : ξ ∈ (⊥ : Submodule ℂ π.H) := by
            rw [← htopbot]
            exact Submodule.mem_top
          exact hξ (by simpa using hξbot)
        exact hπrankne hπzero
      have hbound' : m * Module.finrank ℂ E₀ ≤ H.index * Module.finrank ℂ E₀ := by
        simpa [hm] using hbound
      have hmle : m ≤ H.index := by nlinarith [hbound', hE₀pos]
      have hweightDim : groupNaturalWeight G q = Module.finrank ℂ π.H := by
        have hdim := groupDimension_quotient_eq_finrank G hMoore (Quotient.out q)
        rw [Quotient.out_eq q] at hdim
        have hnat := groupDimension_eq_natCast_of_isMoore G hMoore q
        exact_mod_cast hnat.symm.trans hdim
      have hweight : groupNaturalWeight G q = m * n := by
        rw [hweightDim, hm, hdimE]
      let k : Fin H.index := ⟨m - 1, by omega⟩
      have hk : k.1 + 1 = m := by simp [k]; omega
      change groupNaturalWeight G q ∈ Set.range v
      rw [hweight]
      refine ⟨k, ?_⟩
      dsimp [v]
      rw [hk]
    exact ⟨hFfinite.subset hValues, (Set.ncard_le_ncard hValues).trans hFcard⟩
  have hDisjointOpen : Assumptions.disjoint_open_range (groupNaturalWeight G) H.index := by
    refine ⟨ULift.{u + 1} ℕ, fun i => Y i.down, ?_, ?_, ?_, ?_⟩
    · intro i
      exact hYopen i.down
    · intro i j hij
      apply hDisjoint
      intro heq
      exact hij (ULift.ext i j heq)
    · have hULift : (⋃ i : ULift.{u + 1} ℕ, Y i.down) = ⋃ n : ℕ, Y n := by
        ext q
        simp
      rw [hULift, hCover]
    · intro i
      exact hRange i.down
  have hBound : groupPedersenLength G ≤ (H.index : Ordinal) := by
    simpa [groupPedersenLength] using
      disjointOpen_order_bound (groupNaturalWeight G)
        (groupDual_preliminary G ⟨hCount, hMoore⟩)
        H.index hDisjointOpen
  exact lt_of_le_of_lt hBound (Ordinal.natCast_lt_omega0 H.index)


end Papers.PedersenFellMooreRanks



