module

public import Papers.PedersenFellMooreRanks.Helpers.ElementaryRepresentationTools
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedral

/-!
# Explicit unitary models for the infinite dihedral group

Rotations act diagonally with reciprocal unit-circle eigenvalues and a reflection swaps the
coordinates. The models are irreducible except at the two real parameters. At each endpoint
the plus and minus reflection eigenlines are independent and span the carrier. Parameter
continuity here is operator-norm continuity on the fixed finite-dimensional Hilbert carrier;
identification with the entire group dual and its doubled-endpoint topology is a separate step.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks
/-- The [dihedral exponent map](goal) identifies integers viewed modulo zero with ordinary
integers, preserving addition and multiplication. -/
def dihedralExponent : ZMod 0 →+* ℤ := ZMod.castHom (dvd_refl 0) ℤ
/-- For [a unit-circle parameter z](hyp:z) and [an infinite dihedral group element g](hyp:g),
the [two-coordinate linear action](goal) [multiplies the coordinates by z to the integer
exponent and its reciprocal for a rotation](step:1), and [swaps the coordinates and multiplies
them by the reciprocal power and the original power for a reflected rotation](step:2). -/
noncomputable def dihedralModelAction (z : Circle) (g : DihedralGroup 0) :
    (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := match g with
    | DihedralGroup.r n => ![(z ^ dihedralExponent n : Circle) * v 0, (z ^ (-dihedralExponent n) : Circle) * v 1]
    | DihedralGroup.sr n => ![(z ^ (-dihedralExponent n) : Circle) * v 1, (z ^ dihedralExponent n : Circle) * v 0]
  map_add' v w := by cases g <;> ext i <;> fin_cases i <;> simp [mul_add]
  map_smul' a v := by cases g <;> ext i <;> fin_cases i <;> simp [mul_left_comm]

/-- For [a unit-circle parameter z](hyp:z), the [two-dimensional complex dihedral
representation](goal) makes rotations act by reciprocal powers of z on the two coordinates
and reflected rotations act by the corresponding weighted coordinate swap. -/
noncomputable def dihedralModelRepresentation (z : Circle) :
    Representation ℂ (DihedralGroup 0) (Fin 2 → ℂ) where
  toFun := dihedralModelAction z
  map_one' := by
    change dihedralModelAction z (DihedralGroup.r 0) = 1
    ext v i
    fin_cases i <;> simp [dihedralModelAction]
  map_mul' g h := by
    cases g <;> cases h <;> ext v i <;> fin_cases i <;>
      simp [dihedralModelAction, map_add, map_sub, neg_sub,
        zpow_add₀ z.coe_ne_zero, zpow_sub₀ z.coe_ne_zero, mul_assoc] <;> ring

end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
/-- For [a unit-circle parameter z](hyp:z), the [continuous dihedral representation on
two-dimensional complex Euclidean space](goal) transports the coordinate representation
through the standard coordinate basis. -/
noncomputable def dihedralHilbertModel (z : Circle) :
    ContRepresentation ℂ infiniteDihedralGroup (EuclideanSpace ℂ (Fin 2)) :=
  finiteBasisContModel (dihedralModelRepresentation z) (Pi.basisFun ℂ (Fin 2))

/-- For [a unit-circle parameter z](hyp:z), [a dihedral group element g](hyp:g), and [a vector v
in two-dimensional complex Euclidean space](hyp:v), [the Hilbert-space action on v is obtained
by applying the coordinate representation to its coordinates and returning to Euclidean
space](goal). -/
lemma dihedralHilbertModel_apply (z : Circle) (g : infiniteDihedralGroup)
    (v : EuclideanSpace ℂ (Fin 2)) :
    dihedralHilbertModel z g v =
      WithLp.toLp 2 (dihedralModelRepresentation z g (WithLp.ofLp v)) := by
  rfl

/-- For [a unit-circle parameter z](hyp:z), [every operator in the dihedral Hilbert-space
model is unitary, preserving the complex inner product](goal). -/
lemma dihedralHilbertModel_isUnitary (z : Circle) :
    (dihedralHilbertModel z).IsUnitary := by
  apply (ContRepresentation.isUnitary_iff_norm_map _).mpr
  intro g v
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [dihedralHilbertModel_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  cases g <;>
    simp [dihedralModelRepresentation, dihedralModelAction, Fin.sum_univ_two,
      Circle.norm_coe, add_comm]

end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
/-- For [a unit-circle parameter z](hyp:z) and [a two-coordinate complex vector v](hyp:v),
[subtracting the reciprocal of z times v from its basic translation leaves only the first
coordinate, equal to the first coordinate of v times the difference between z and its
reciprocal](goal). -/
lemma dihedralModel_projection (z : Circle) (v : Fin 2 → ℂ) :
    dihedralModelRepresentation z (DihedralGroup.r 1) v - ((z⁻¹ : Circle) : ℂ) • v =
      (((z : ℂ) - (z⁻¹ : Circle)) * v 0) • Pi.single 0 (1 : ℂ) := by
  ext i
  fin_cases i
  · simp [dihedralModelRepresentation, dihedralModelAction]
    ring
  · simp [dihedralModelRepresentation, dihedralModelAction]

/-- For [a unit-circle parameter z](hyp:z) and [a two-coordinate complex vector v](hyp:v),
[the basic reflection in the dihedral coordinate model swaps the two coordinates of v](goal). -/
lemma dihedralModel_reflection (z : Circle) (v : Fin 2 → ℂ) :
    dihedralModelRepresentation z (DihedralGroup.sr 0) v = ![v 1, v 0] := by
  ext i
  fin_cases i <;> simp [dihedralModelRepresentation, dihedralModelAction]

/-- For [a unit-circle parameter z](hyp:z) that [differs from its reciprocal](hyp:hz),
[the dihedral coordinate representation is irreducible: its only invariant complex linear
subspaces are zero and the whole space](goal). -/
theorem dihedralModelRepresentation_isIrreducible
    (z : Circle) (hz : z ≠ z⁻¹) : (dihedralModelRepresentation z).IsIrreducible := by
  classical
  apply IsSimpleOrder.of_forall_eq_top
  intro W hW
  have hW' : W.toSubmodule ≠ ⊥ := by
    intro he
    apply hW
    apply Subrepresentation.toSubmodule_injective
    simpa only [Subrepresentation.toSubmodule_bot] using he
  obtain ⟨v, hv, hvne⟩ := W.toSubmodule.ne_bot_iff.mp hW'
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ W.toSubmodule, w 0 ≠ 0 := by
    by_cases h : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro he
        apply hvne
        ext i
        fin_cases i <;> assumption
      refine ⟨_, W.apply_mem_toSubmodule (DihedralGroup.sr 0) hv, ?_⟩
      simpa only [dihedralModel_reflection, Matrix.cons_val_zero] using h1
    · exact ⟨v, hv, h⟩
  have hdiff : (z : ℂ) - (z⁻¹ : Circle) ≠ 0 :=
    sub_ne_zero.mpr (fun he ↦ hz (Circle.coe_injective he))
  have hc : (((z : ℂ) - (z⁻¹ : Circle)) * w 0) ≠ 0 := mul_ne_zero hdiff hw0
  have hp : (((z : ℂ) - (z⁻¹ : Circle)) * w 0) • Pi.single 0 (1 : ℂ) ∈
      W.toSubmodule := by
    rw [← dihedralModel_projection]
    exact W.toSubmodule.sub_mem (W.apply_mem_toSubmodule (DihedralGroup.r 1) hw)
      (W.toSubmodule.smul_mem _ hw)
  have he0 : Pi.single 0 (1 : ℂ) ∈ W.toSubmodule := by
    have hm := W.toSubmodule.smul_mem (((z : ℂ) - (z⁻¹ : Circle)) * w 0)⁻¹ hp
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hm
  have he1 : Pi.single 1 (1 : ℂ) ∈ W.toSubmodule := by
    have hm := W.apply_mem_toSubmodule (DihedralGroup.sr 0) he0
    rw [dihedralModel_reflection] at hm
    convert hm using 1
    ext i
    fin_cases i <;> simp
  apply Subrepresentation.toSubmodule_injective
  change W.toSubmodule = (⊤ : Submodule ℂ (Fin 2 → ℂ))
  apply (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun ℂ (Fin 2))).mpr
  intro i
  fin_cases i
  · convert he0 using 1
    ext j
    fin_cases j <;> simp
  · convert he1 using 1
    ext j
    fin_cases j <;> simp

/-- For [a unit-circle parameter z](hyp:z) that [differs from its reciprocal](hyp:hz), the
[irreducible unitary dihedral representation](goal) is obtained by [taking the continuous
two-dimensional Hilbert-space model at z](step:1) and equipping it with its unitarity and
irreducibility guarantees. -/
noncomputable def dihedralIrreducibleRepresentation (z : Circle) (hz : z ≠ z⁻¹) :
    GroupIrreducibleRepresentation infiniteDihedralGroup := by
  let π := dihedralHilbertModel z
  have hc : Continuous π := continuous_of_discreteTopology
  have hmodel : π.toRepresentation.IsIrreducible :=
    Representation.isIrreducible_of_linearEquiv
      (finiteBasisHilbertEquiv (Pi.basisFun ℂ (Fin 2)))
      (finiteBasisContModel_equivariant (dihedralModelRepresentation z)
        (Pi.basisFun ℂ (Fin 2)))
      (dihedralModelRepresentation_isIrreducible z hz)
  exact ⟨contUnitaryToPaper π hc (dihedralHilbertModel_isUnitary z),
    contUnitaryToPaper_irreducible π hc (dihedralHilbertModel_isUnitary z) hmodel⟩

/-- For [a unit-circle parameter z](hyp:z) that [differs from its reciprocal](hyp:hz),
[the associated irreducible dihedral representation has complex dimension two](goal). -/
lemma dihedralIrreducibleRepresentation_finrank (z : Circle) (hz : z ≠ z⁻¹) :
    Module.finrank ℂ (dihedralIrreducibleRepresentation z hz).1.H = 2 := by
  change Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2
  simp

end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
/-- For [a real angle u](hyp:u) that [is positive](hyp:hu) and [is less than π](hyp:huπ),
[the point on the unit circle with angle u differs from its reciprocal](goal). -/
lemma dihedralAngle_parameter_ne_inv (u : ℝ) (hu : 0 < u) (huπ : u < Real.pi) :
    Circle.exp u ≠ (Circle.exp u)⁻¹ := by
  intro he
  have harg := congrArg (fun z : Circle ↦ Complex.arg (z : ℂ)) he
  rw [← Circle.exp_neg] at harg
  rw [Circle.arg_exp (by linarith) (le_of_lt huπ),
    Circle.arg_exp (by linarith) (by linarith [Real.pi_pos])] at harg
  linarith

/-- For [a real angle u](hyp:u) that [is positive](hyp:hu) and [is less than π](hyp:huπ), the
[interior irreducible dihedral representation](goal) is the two-dimensional unitary model
whose basic translation has eigenvalues with angles u and −u. -/
noncomputable def dihedralInteriorIrreducible (u : ℝ)
    (hu : 0 < u) (huπ : u < Real.pi) :
    GroupIrreducibleRepresentation infiniteDihedralGroup :=
  dihedralIrreducibleRepresentation (Circle.exp u) (dihedralAngle_parameter_ne_inv u hu huπ)

/-- For [a real angle u](hyp:u) that [is positive](hyp:hu) and [is less than π](hyp:huπ),
[the interior irreducible dihedral representation has complex dimension two](goal). -/
lemma dihedralInteriorIrreducible_finrank (u : ℝ) (hu : 0 < u) (huπ : u < Real.pi) :
    Module.finrank ℂ (dihedralInteriorIrreducible u hu huπ).1.H = 2 :=
  dihedralIrreducibleRepresentation_finrank _ _

/-- For [a unit-circle parameter z](hyp:z) that [equals its reciprocal](hyp:hz) and [an integer
n](hyp:n), [the powers of z with exponents −n and n are equal](goal). -/
lemma dihedralEndpoint_zpow_neg (z : Circle) (hz : z = z⁻¹) (n : ℤ) :
    z ^ (-n) = z ^ n := by
  simpa only [inv_zpow, zpow_neg] using congrArg (fun w : Circle ↦ w ^ n) hz.symm

-- keep: Preserve dihedralEndpoint_plus as an independent law or endpoint of the draft's concrete DihedralModels model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- For [a unit-circle parameter z](hyp:z) that [equals its reciprocal](hyp:hz) and [any
dihedral group element g](hyp:g), [the action of g on the vector (1, 1) is a complex scalar
multiple of that vector](goal). -/
lemma dihedralEndpoint_plus (z : Circle) (hz : z = z⁻¹) (g : DihedralGroup 0) :
    ∃ c : ℂ, dihedralModelRepresentation z g ![1, 1] = c • ![1, 1] := by
  cases g with
  | r n =>
    refine ⟨(z ^ dihedralExponent n : Circle), ?_⟩
    ext i
    fin_cases i <;> simp [dihedralModelRepresentation, dihedralModelAction,
      dihedralEndpoint_zpow_neg z hz]
  | sr n =>
    refine ⟨(z ^ dihedralExponent n : Circle), ?_⟩
    ext i
    fin_cases i <;> simp [dihedralModelRepresentation, dihedralModelAction,
      dihedralEndpoint_zpow_neg z hz]

-- keep: Preserve dihedralEndpoint_minus as an independent law or endpoint of the draft's concrete DihedralModels model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- For [a unit-circle parameter z](hyp:z) that [equals its reciprocal](hyp:hz) and [any
dihedral group element g](hyp:g), [the action of g on the vector (1, −1) is a complex scalar
multiple of that vector](goal). -/
lemma dihedralEndpoint_minus (z : Circle) (hz : z = z⁻¹) (g : DihedralGroup 0) :
    ∃ c : ℂ, dihedralModelRepresentation z g ![1, -1] = c • ![1, -1] := by
  cases g with
  | r n =>
    refine ⟨(z ^ dihedralExponent n : Circle), ?_⟩
    ext i
    fin_cases i <;> simp [dihedralModelRepresentation, dihedralModelAction,
      dihedralEndpoint_zpow_neg z hz]
  | sr n =>
    refine ⟨-(z ^ dihedralExponent n : Circle), ?_⟩
    ext i
    fin_cases i <;> simp [dihedralModelRepresentation, dihedralModelAction,
      dihedralEndpoint_zpow_neg z hz]

-- keep: Preserve dihedralEndpoint_span as an independent law or endpoint of the draft's concrete DihedralModels model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- [The vectors (1, 1) and (1, −1) span the entire two-dimensional complex coordinate
space](goal). -/
lemma dihedralEndpoint_span :
    Submodule.span ℂ ({![1, 1], ![1, -1]} : Set (Fin 2 → ℂ)) = ⊤ := by
  apply (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun ℂ (Fin 2))).mpr
  intro i
  let W := Submodule.span ℂ ({![1, 1], ![1, -1]} : Set (Fin 2 → ℂ))
  have hp : ![1, 1] ∈ W := Submodule.subset_span (by simp)
  have hm : ![1, -1] ∈ W := Submodule.subset_span (by simp)
  fin_cases i
  · have h := W.smul_mem (1 / 2 : ℂ) (W.add_mem hp hm)
    convert h using 1
    ext j
    fin_cases j <;> norm_num
  · have h := W.smul_mem (1 / 2 : ℂ) (W.sub_mem hp hm)
    convert h using 1
    ext j
    fin_cases j <;> norm_num

end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
/-- For [a fixed infinite dihedral group element g](hyp:g), [its operator in the dihedral
Hilbert-space model depends continuously in operator norm on the unit-circle parameter](goal). -/
lemma dihedralHilbertModel_parameter_continuous (g : infiniteDihedralGroup) :
    Continuous (fun z : Circle ↦
      (dihedralHilbertModel z g : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2))) := by
  apply continuous_clm_apply.mpr
  intro v
  simp_rw [dihedralHilbertModel_apply]
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp
  apply continuous_pi
  intro i
  have hp (n : ℤ) : Continuous (fun z : Circle ↦ ((z ^ n : Circle) : ℂ)) :=
    continuous_subtype_val.comp (continuous_zpow n)
  cases g with
  | r n =>
    fin_cases i
    · change Continuous (fun z : Circle ↦ ((z ^ dihedralExponent n : Circle) : ℂ) * v 0)
      exact (hp _).mul continuous_const
    · change Continuous (fun z : Circle ↦ ((z ^ (-dihedralExponent n) : Circle) : ℂ) * v 1)
      exact (hp _).mul continuous_const
  | sr n =>
    fin_cases i
    · change Continuous (fun z : Circle ↦ ((z ^ (-dihedralExponent n) : Circle) : ℂ) * v 1)
      exact (hp _).mul continuous_const
    · change Continuous (fun z : Circle ↦ ((z ^ dihedralExponent n : Circle) : ℂ) * v 0)
      exact (hp _).mul continuous_const

/-- For [a unit-circle parameter z](hyp:z) and [a vector v in two-dimensional complex
Euclidean space](hyp:v), [the basic translation multiplies the first coordinate by z and
the second by its reciprocal](goal). -/
lemma dihedralHilbertModel_translation (z : Circle) (v : EuclideanSpace ℂ (Fin 2)) :
    dihedralHilbertModel z dihedralTranslation v =
      WithLp.toLp 2 ![(z : ℂ) * v 0, (z⁻¹ : Circle) * v 1] := by
  rw [dihedralHilbertModel_apply]
  ext i
  fin_cases i <;> simp [dihedralTranslation, dihedralModelRepresentation,
    dihedralModelAction]

/-- For [a unit-circle parameter z](hyp:z) and [a vector v in two-dimensional complex
Euclidean space](hyp:v), [the basic reflection in the Hilbert-space model swaps the two
coordinates of v](goal). -/
lemma dihedralHilbertModel_reflection (z : Circle) (v : EuclideanSpace ℂ (Fin 2)) :
    dihedralHilbertModel z dihedralReflection v = WithLp.toLp 2 ![v 1, v 0] := by
  rw [dihedralHilbertModel_apply, dihedralReflection, dihedralModel_reflection]

end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
-- keep: Preserve dihedralEndpoint_vectors_linearIndependent as an independent law or endpoint of the draft's concrete DihedralModels model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- [The two complex coordinate vectors (1, 1) and (1, −1) are linearly independent](goal). -/
lemma dihedralEndpoint_vectors_linearIndependent :
    LinearIndependent ℂ (![(![1, 1] : Fin 2 → ℂ), ![1, -1]] : Fin 2 → (Fin 2 → ℂ)) := by
  apply linearIndependent_fin2.mpr
  constructor
  · intro he
    have h := congrFun he 0
    norm_num at h
  · intro a he
    have h0 : a = 1 := by simpa using congrFun he 0
    have h1 : -a = 1 := by simpa using congrFun he 1
    rw [h0] at h1
    norm_num at h1

/-- For [a unit-circle parameter z](hyp:z), [z equals its reciprocal exactly when it is
either 1 or −1](goal). -/
lemma dihedralEndpoint_parameter_iff (z : Circle) :
    z = z⁻¹ ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro hz
    have hz' : (z : ℂ) = (z : ℂ)⁻¹ := congrArg (fun w : Circle ↦ (w : ℂ)) hz
    have hsq : (z : ℂ) ^ 2 = 1 := by
      calc
        (z : ℂ) ^ 2 = (z : ℂ) * (z : ℂ) := pow_two _
        _ = (z : ℂ)⁻¹ * (z : ℂ) := congrArg (fun w : ℂ ↦ w * (z : ℂ)) hz'
        _ = 1 := inv_mul_cancel₀ z.coe_ne_zero
    rcases sq_eq_one_iff.mp hsq with hp | hm
    · exact Or.inl (Circle.coe_injective hp)
    · exact Or.inr (Circle.coe_injective hm)
  · rintro (rfl | rfl) <;> simp

end Papers.PedersenFellMooreRanks
