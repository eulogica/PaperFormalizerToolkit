module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseCARCompletion
public import Papers.DixmierSpectra260926319v2.Certificate.PureStateOrbitPublishedResults
public import Papers.DixmierSpectra260926319v2.Certificate.StrictBorelComparison
public import Toolkit.Staging.GlimmTower.StateLift
public import Toolkit.Staging.GlimmTower.Subquotient

/-!
# Pure states of the CAR algebra in an algebra which is not of type I

Glimm's construction gives, in the unitization of a separable C*-algebra which is not of type I, a
C*-subalgebra with the CAR algebra as a quotient, which compresses the whole algebra. The pure
states of the CAR algebra therefore extend uniquely, and the extension is a continuous map which
preserves and reflects the equivalence of the GNS representations. The first element of the tower is
chosen in the original algebra, so that the extensions restrict to pure states of that algebra.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open TopologicalSpace
open Toolkit.Tricks.Analysis.Normed Toolkit.Foundations.Operator Toolkit.Staging.GlimmTower
open scoped Matrix.Norms.L2Operator InnerProductSpace

universe u v w

local notation "Pure[" A "]" => {f : WeakDual ℂ A // IsPureState f}

/-- The entries of the connecting maps of the CAR system. -/
theorem isStep_carMatrixStep (n : ℕ) (x : CARMatrix n) :
    IsStep (carStepIndex n) x (carMatrixStep n x) := fun s i t j => by
  change Matrix.blockDiagonal (fun _ : Fin 2 => x)
    ((carStepIndex n).symm (carStepIndex n (s, i)))
    ((carStepIndex n).symm (carStepIndex n (t, j))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.blockDiagonal_apply]

/-- The CAR algebra is the limit of its matrix stages. -/
theorem isMatrixLimit_carInclusion : IsMatrixLimit carStepIndex carInclusion where
  norm_map n x := (carInclusion_isometry n).norm_map_of_map_zero (map_zero _) x
  step n x y hy := by
    have h1 : y = carMatrixStep n x := by
      ext i k
      obtain ⟨⟨s, i⟩, rfl⟩ := (carStepIndex n).surjective i
      obtain ⟨⟨t, k⟩, rfl⟩ := (carStepIndex n).surjective k
      rw [hy, isStep_carMatrixStep n x]
    have h2 := DFunLike.congr_fun (carInclusion_comp (Nat.le_succ n)) x
    rw [carStageMap_succ le_rfl, carStageMap_self] at h2
    rw [h1]
    exact h2
  dense := dense_iUnion_carInclusion

/-- A pure state of a unital algebra has the value one at the unit. -/
theorem isPureState_apply_one {A : Type u} [CStarAlgebra A] (f : Pure[A]) : f.val 1 = 1 := by
  rw [quasiState_apply_one_eq_norm f.property.2.1, isPureState_norm_eq_one f.property,
    Complex.ofReal_one]

/-- Two pure states of a unital algebra are equivalent if one of them is conjugate
to the other by an element of the algebra. -/
theorem pureStateGNSEquivalent_iff_exists_conj {A : Type u} [CStarAlgebra A] (f g : Pure[A]) :
    pureStateGNSEquivalent f g ↔ ∃ c : A, ∀ a, f.val a = g.val (star c * a * c) := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := (glimmKadison_corollary_8_pure_state_conjugacy f g).mp h
    exact ⟨v, hv⟩
  · rintro ⟨c, hc⟩
    let e := pureStateGNS g
    let η := e.rep.val.hom c e.vector
    have hη (a : A) : ⟪η, e.rep.val.hom a η⟫_ℂ = f.val a := by
      refine (inner_conj e.rep.val.hom c a e.vector).trans ?_
      rw [e.eval, hc]
    have h1 : e.rep.val.hom 1 η = η := by
      rw [irreducibleRepresentation_hom_one]
      rfl
    have hη1 : ‖η‖ = 1 := by
      have h2 := hη 1
      rw [h1, isPureState_apply_one, inner_self_eq_norm_sq_to_K] at h2
      have h3 : ‖η‖ ^ 2 = 1 := Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans h2)
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h3
    have hη0 : η ≠ 0 := norm_ne_zero_iff.mp (by rw [hη1]; exact one_ne_zero)
    let d : PureStateGNSData f :=
      ⟨e.rep, η, hη1, hη, e.rep.dense_orbit_span η hη0⟩
    exact (pureStateGNS f).unitaryEquivalent d

/-- A dominated subquotient D of a unital algebra A gives a continuous map of the pure
states of D into the pure states of A. The equivalence of the GNS representations is
preserved and reflected. -/
theorem exists_continuous_pureState_lift {A : Type u} [CStarAlgebra A] {B : Type v}
    [CStarAlgebra B] {D : Type w} [CStarAlgebra D] {i : B →⋆ₐ[ℂ] A} {π : B →⋆ₐ[ℂ] D}
    (h : IsDominatedSubquotient i π) :
    ∃ F : Pure[D] → Pure[A], Continuous F ∧
      (∀ φ ψ, pureStateGNSEquivalent φ ψ ↔ pureStateGNSEquivalent (F φ) (F ψ)) ∧
      ∀ φ b, (F φ).val (i b) = φ.val (π b) := by
  choose f hf using fun φ : Pure[D] => h.exists_lift φ.property.2.1 (isPureState_apply_one φ)
  let F : Pure[D] → Pure[A] := fun φ =>
    ⟨f φ, h.isPureState_lift φ.property (isPureState_apply_one φ) (hf φ)⟩
  refine ⟨F, ?_, fun φ ψ => ?_, fun φ b => (hf φ).2 b⟩
  · apply continuous_induced_rng.mpr
    apply WeakDual.continuous_of_continuous_eval
    intro a
    refine continuous_of_uniform_approx_of_continuous fun V hV => ?_
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.mp hV
    obtain ⟨x, hx⟩ := h.exists_approx a (half_pos hε)
    refine ⟨fun φ => φ.val x, (WeakDual.eval_continuous x).comp continuous_subtype_val,
      fun φ => hεV ?_⟩
    rw [dist_eq_norm]
    exact (hx φ.val (f φ) (isPureState_apply_one φ) (hf φ)).trans_lt (half_lt_self hε)
  · rw [pureStateGNSEquivalent_iff_exists_conj, pureStateGNSEquivalent_iff_exists_conj]
    constructor
    · rintro ⟨c, hc⟩
      exact h.exists_conj (isPureState_apply_one φ) (hf φ) (hf ψ) hc
    · rintro ⟨c, hc⟩
      let e := pureStateGNS ψ
      obtain ⟨η, hη⟩ := h.exists_vector (isPureState_apply_one φ) (isPureState_apply_one ψ)
        (hf φ) (hf ψ) hc e.rep.val.hom e.eval
      have he0 : e.vector ≠ 0 := norm_ne_zero_iff.mp (by rw [e.norm_vector]; exact one_ne_zero)
      obtain ⟨d, rfl⟩ :=
        (irreducibleRepresentation_isIrreducibleAction e.rep).exists_apply_eq he0 η
      refine ⟨d, fun x => ?_⟩
      rw [← hη, ← e.eval]
      exact inner_conj e.rep.val.hom d x e.vector

/-- **Glimm's construction for the CAR algebra**: a separable unital algebra with an irreducible
representation without nonzero compact operators in its range has the CAR algebra as a dominated
subquotient, and a given self-adjoint contraction c, which acts as a unit on an element with a
nonzero image, has its square over the unit of the CAR algebra. -/
theorem exists_dominatedSubquotient_CAR {A : Type u} [CStarAlgebra A] [SeparableSpace A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hρ : IsIrreducibleAction ρ)
    (hcomp : ∀ a, IsCompactOperator (ρ a) → ρ a = 0) {c : A} (hc : IsSelfAdjoint c)
    (hc1 : ‖c‖ ≤ 1) (hs : Supports ρ c) :
    ∃ (B : Type u) (_ : CStarAlgebra B) (i : B →⋆ₐ[ℂ] A) (π : B →⋆ₐ[ℂ] CARAlgebra),
      IsDominatedSubquotient i π ∧ ∃ h, i h = c * c ∧ π h = 1 := by
  obtain ⟨a, ha⟩ := exists_dense_seq A
  let ε : ℕ → ℝ := fun n => (1 / 8 : ℝ) ^ n
  have hε : Filter.Tendsto (fun n => (2 ^ n : ℝ) * (2 ^ n * ε n)) Filter.atTop (nhds 0) := by
    have h1 : (fun n : ℕ => (2 ^ n : ℝ) * (2 ^ n * ε n)) = fun n => (1 / 2 : ℝ) ^ n := by
      ext n
      simp only [ε]
      rw [← mul_assoc, ← mul_pow, ← mul_pow]
      norm_num
    rw [h1]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨c', v, u, hT, hc0⟩ :=
    exists_isTower hρ hcomp carStepIndex a (fun n => by positivity : ∀ n, 0 < ε n) hc hc1 hs
  obtain ⟨B, hB, i, π, hi, hπ, happ, h, hh, -, -, hh1⟩ :=
    exists_subquotient hT isMatrixLimit_carInclusion ha hε
  exact ⟨B, hB, i, π, ⟨hi, hπ, happ⟩, h, by rw [hh, hc0], hh1⟩

/-- **Reduction of the pure states of the CAR algebra**: if a separable C*-algebra is not of type I,
then there is a continuous map of the pure states of the CAR algebra into its pure states which
preserves and reflects the equivalence of the GNS representations. -/
theorem exists_continuous_car_reduction {A : Type u} [NonUnitalCStarAlgebra A] [SeparableSpace A]
    (hA : ¬ IsTypeI A) :
    ∃ F : Pure[CARAlgebra] → Pure[A], Continuous F ∧
      ∀ φ ψ, pureStateGNSEquivalent φ ψ ↔ pureStateGNSEquivalent (F φ) (F ψ) := by
  let U := Unitization ℂ A
  have : PolishSpace U := polishSpace_complexUnitization
  -- An irreducible representation without nonzero compact operators in its range.
  obtain ⟨π, T, hT, hTπ⟩ : ∃ (π : IrreducibleRepresentation A) (T : π.val.H →L[ℂ] π.val.H),
      IsCompactOperator T ∧ ∀ a : A, π.val.hom a ≠ T := by
    simpa only [IsTypeI, not_forall, not_exists, exists_prop] using hA
  have hcomp (a : A) (ha : IsCompactOperator (π.val.hom a)) : π.val.hom a = 0 := by
    by_contra h0
    obtain ⟨b, hb⟩ :=
      (irreducibleRepresentation_isIrreducibleAction π).mem_range_of_isCompactOperator ha h0 hT
    exact hTπ b hb
  let ρ : U →⋆ₙₐ[ℂ] (π.val.H →L[ℂ] π.val.H) := (unitizedHilbertRepresentation π.val).hom
  have hρ : IsIrreducibleAction ρ :=
    irreducibleRepresentation_isIrreducibleAction (unitizedIrreducibleRepresentation π)
  have hρA (a : A) : ρ (a : U) = π.val.hom a := unitizedHilbertRepresentation_inr π.val a
  have hcompU (b : U) (hb : IsCompactOperator (ρ b)) : ρ b = 0 := by
    ext η
    refine π.eq_zero_of_forall_apply_eq_zero _ fun a => ?_
    have h1 : (a : U) * b = ((b.fst • a + a * b.snd : A) : U) := by
      refine Unitization.ext ?_ ?_
      · change ((a : U) * b).fst = ((b.fst • a + a * b.snd : A) : U).fst
        rw [Unitization.fst_mul, Unitization.fst_inr, Unitization.fst_inr, zero_mul]
      · change ((a : U) * b).snd = ((b.fst • a + a * b.snd : A) : U).snd
        rw [Unitization.snd_mul, Unitization.fst_inr, Unitization.snd_inr, Unitization.snd_inr,
          zero_smul, zero_add]
    have h2 : ρ ((a : U) * b) = 0 := by
      have h3 : IsCompactOperator (ρ ((a : U) * b)) := by
        rw [map_mul]
        exact hb.clm_comp (ρ (a : U))
      rw [h1, hρA] at h3 ⊢
      exact hcomp _ h3
    rw [map_mul, hρA] at h2
    exact DFunLike.congr_fun h2 η
  -- The first element of the tower.
  obtain ⟨a, ha⟩ := π.property.1
  let k : U := ((star a * a : A) : U)
  have hk : k = star (a : U) * (a : U) := by
    simp only [k, Unitization.inr_mul, Unitization.inr_star]
  have hkpos : IsPos k := hk ▸ isPos_star_mul_self (a : U)
  have hk0 : 0 < ‖ρ k‖ := by
    rw [hk, map_mul, map_star, CStarRing.norm_star_mul_self, hρA]
    have := norm_pos_iff.mpr ha
    positivity
  let r : ℝ := ‖ρ k‖ / 2
  have hr : 0 < r := half_pos hk0
  let c : U := flat r k
  have hcfst : c.fst = 0 := by
    change (flat r k).fst = 0
    rw [flat_eq_mul hr hkpos.1, Unitization.fst_mul]
    simp only [k, Unitization.fst_inr, zero_mul]
  obtain ⟨B, _, i, q, hq, h, hh, hh1⟩ := exists_dominatedSubquotient_CAR hρ hcompU
    (isSelfAdjoint_flat r k) (norm_flat_le hr hkpos) (supports_flat hr hkpos (half_lt_self hk0))
  obtain ⟨F, hF, hFE, hFi⟩ := exists_continuous_pureState_lift hq
  have hcc : ((c * c).snd : U) = c * c := by
    refine Unitization.ext ?_ (Unitization.snd_inr _ _)
    rw [Unitization.fst_inr, Unitization.fst_mul, hcfst, zero_mul]
  have hmem (φ : Pure[CARAlgebra]) : F φ ∈ unitizationNonAugmentationSubMulAction (A := A) := by
    change ∃ a : A, (F φ).val (a : U) ≠ 0
    refine ⟨(c * c).snd, ?_⟩
    rw [hcc, ← hh, hFi, hh1, isPureState_apply_one]
    exact one_ne_zero
  let G : Pure[CARAlgebra] → unitizationNonAugmentationSubMulAction (A := A) := fun φ =>
    ⟨F φ, hmem φ⟩
  let e := unitizationNonAugmentationPureStateHomeomorph (A := A)
  refine ⟨fun φ => e (G φ), e.continuous.comp (hF.subtype_mk hmem), fun φ ψ => ?_⟩
  have h1 (φ : Pure[CARAlgebra]) : (unitizationPureStateLift (e (G φ))).val = F φ :=
    congrArg Subtype.val (e.symm_apply_apply (G φ))
  refine (hFE φ ψ).trans ?_
  change _ ↔ pureStateGNSEquivalent (e (G φ)) (e (G ψ))
  rw [← pureStateGNSEquivalent_unitization_iff (e (G φ)) (e (G ψ)), h1, h1]

/-- The Borel form of the reduction. -/
theorem borelReduces_car_of_not_isTypeI {A : Type u} [NonUnitalCStarAlgebra A] [SeparableSpace A]
    [MeasurableSpace (WeakDual ℂ A)] [BorelSpace (WeakDual ℂ A)]
    [MeasurableSpace (WeakDual ℂ CARAlgebra)] [BorelSpace (WeakDual ℂ CARAlgebra)]
    (hA : ¬ IsTypeI A) :
    BorelReduces (pureStateGNSEquivalent (A := CARAlgebra)) (pureStateGNSEquivalent (A := A)) := by
  obtain ⟨F, hF, h⟩ := exists_continuous_car_reduction hA
  exact ⟨F, hF.measurable, h⟩

end Papers.DixmierSpectra260926319v2.Certificate
