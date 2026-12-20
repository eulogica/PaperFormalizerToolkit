module

public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedralClassification
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryCompactRanks
public import Mathlib.Topology.Homeomorph.Quotient

/-!
# The doubled-endpoint parameter space of the infinite dihedral dual

The compact source has an angle in [0, pi] and an independent plus/minus label. Its actual
irreducible class is two-dimensional at interior angles and is the corresponding translation
and reflection sign character at either endpoint. The map is onto the full group dual, and
its fibers identify exactly equal interior angles while retaining both endpoint labels.
The resulting explicit quotient is the segment with both endpoints doubled.

This module proves the set-level classification and weight formulas. Continuity and the
homeomorphism to the actual group dual are proved separately in ElementaryDihedralTopology.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
namespace Papers.PedersenFellMooreRanks
open Set
open scoped Topology
/-- The [endpoint labels](goal) are [plus](hyp:plus) and [minus](hyp:minus), distinguishing
the two reflection signs. Equality of labels is decidable. -/
inductive DihedralEndpointLabel
  | plus
  | minus
  deriving DecidableEq

/-- The [decidable equality on dihedral endpoint labels](goal) compares the plus and minus constructors. -/
add_decl_doc Papers.PedersenFellMooreRanks.instDecidableEqDihedralEndpointLabel

/-- The [finite enumeration of endpoint labels](goal) consists of plus and minus. -/
instance : Fintype DihedralEndpointLabel :=
  ⟨{.plus, .minus}, by intro e; cases e <;> simp⟩
/-- The [topology on endpoint labels](goal) is the discrete topology. -/
instance : TopologicalSpace DihedralEndpointLabel := ⊥
/-- The endpoint labels [form a discrete topological space](goal). -/
instance : DiscreteTopology DihedralEndpointLabel := discreteTopology_bot _
/-- The endpoint labels [form a compact topological space](goal). -/
instance : CompactSpace DihedralEndpointLabel := inferInstance

/-- The [angle parameter interval](goal) is the closed real interval from zero to π. -/
abbrev DihedralParameterInterval := Set.Icc (0 : ℝ) Real.pi
/-- The [dihedral parameter space](goal) consists of an angle between zero and π together
with an independent plus or minus label. -/
abbrev DihedralParameterSpace := DihedralParameterInterval × DihedralEndpointLabel

/-- The [zero angle parameter](goal) is zero, viewed as a point of the closed angle interval. -/
def dihedralZeroParameter : DihedralParameterInterval := ⟨0, le_rfl, Real.pi_pos.le⟩
/-- The [π angle parameter](goal) is π, viewed as a point of the closed angle interval. -/
noncomputable def dihedralPiParameter : DihedralParameterInterval := ⟨Real.pi, Real.pi_pos.le, le_rfl⟩
/-- The [endpoint parameter set](goal) consists of the angles zero and π, each with either
endpoint label. -/
noncomputable def dihedralParameterEndpoints : Set DihedralParameterSpace :=
  ({dihedralZeroParameter, dihedralPiParameter} : Set DihedralParameterInterval) ×ˢ Set.univ

/-- The set of endpoint parameters [is finite](goal). -/
lemma dihedralParameterEndpoints_finite : dihedralParameterEndpoints.Finite :=
  ((Set.finite_singleton dihedralPiParameter).insert dihedralZeroParameter).prod
    (Set.toFinite Set.univ)

/-- The [parameter flip](goal) is the homeomorphism that keeps the angle fixed and exchanges
the plus and minus labels. -/
def dihedralParameterFlip : DihedralParameterSpace ≃ₜ DihedralParameterSpace :=
  (Homeomorph.refl DihedralParameterInterval).prodCongr {
    toEquiv := {
      toFun := fun e ↦ match e with | .plus => .minus | .minus => .plus
      invFun := fun e ↦ match e with | .plus => .minus | .minus => .plus
      left_inv := by intro e; cases e <;> rfl
      right_inv := by intro e; cases e <;> rfl }
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

/-- The [endpoint sign map](goal) sends [plus to one](step:1) and [minus to negative one](step:2)
on the unit circle. -/
noncomputable def dihedralEndpointSign : DihedralEndpointLabel → Circle
  | .plus => 1
  | .minus => -1

/-- For an endpoint label, [its sign equals its multiplicative inverse](goal). -/
lemma dihedralEndpointSign_selfInverse (e : DihedralEndpointLabel) :
    dihedralEndpointSign e = (dihedralEndpointSign e)⁻¹ := by
  cases e <;> simp [dihedralEndpointSign]

/-- The endpoint sign map [assigns different signs to different labels](goal). -/
lemma dihedralEndpointSign_injective : Function.Injective dihedralEndpointSign := by
  intro e f h
  have hc := congrArg (fun z : Circle ↦ (z : ℂ)) h
  cases e <;> cases f
  · rfl
  · norm_num [dihedralEndpointSign] at hc
  · norm_num [dihedralEndpointSign] at hc
  · rfl

/-- For [an angle in the closed interval from zero to π](hyp:u), the [interior condition](goal)
requires that [the angle is strictly positive](step:1) and [strictly less than π](step:2). -/
def dihedralAngleInterior (u : DihedralParameterInterval) : Prop :=
  0 < u.1 ∧ u.1 < Real.pi

/-- If [an angle in the closed interval from zero to π is not interior](hyp:h),
then [it equals zero or π](goal). -/
lemma dihedralAngle_notInterior (u : DihedralParameterInterval) (h : ¬dihedralAngleInterior u) :
    u.1 = 0 ∨ u.1 = Real.pi := by
  by_cases h0 : u.1 = 0
  · exact Or.inl h0
  · right
    have hpos : 0 < u.1 := lt_of_le_of_ne u.2.1 (Ne.symm h0)
    exact le_antisymm u.2.2 (le_of_not_gt (fun hp ↦ h ⟨hpos, hp⟩))

/-- The unit-circle exponential [takes the angle π to negative one](goal). -/
lemma dihedral_exp_pi : Circle.exp Real.pi = -1 := by
  apply Circle.coe_injective
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  rfl

/-- If [an angle in the closed interval from zero to π is not interior](hyp:h), then
[its unit-circle exponential equals its multiplicative inverse](goal). -/
lemma dihedralAngle_endpoint_selfInverse
    (u : DihedralParameterInterval) (h : ¬dihedralAngleInterior u) :
    Circle.exp u.1 = (Circle.exp u.1)⁻¹ := by
  rcases dihedralAngle_notInterior u h with hz | hπ
  · rw [hz, Circle.exp_zero, inv_one]
  · rw [hπ, dihedral_exp_pi]
    simp

/-- For [an angle and endpoint label](hyp:p), the [associated point of the unitary dual](goal)
is the class of the two-dimensional interior representation when the angle is interior,
and otherwise the character with translation sign given by the angle's unit-circle
exponential and reflection sign given by the label. -/
noncomputable def dihedralParameterToDual (p : DihedralParameterSpace) :
    UnitaryDual infiniteDihedralGroup := by
  classical
  exact if h : dihedralAngleInterior p.1 then
    Quotient.mk _ (dihedralInteriorIrreducible p.1.1 h.1 h.2)
  else Quotient.mk _ (dihedralEndpointIrreducible (Circle.exp p.1.1)
    (dihedralEndpointSign p.2) (dihedralAngle_endpoint_selfInverse p.1 h)
      (dihedralEndpointSign_selfInverse p.2))

/-- If [a parameter's angle lies strictly between zero and π](hyp:h), then
[its image in the unitary dual is the class of the interior representation at that angle](goal). -/
lemma dihedralParameterToDual_interior (p : DihedralParameterSpace)
    (h : dihedralAngleInterior p.1) :
    dihedralParameterToDual p =
      Quotient.mk _ (dihedralInteriorIrreducible p.1.1 h.1 h.2) := by
  simp only [dihedralParameterToDual, dif_pos h]

/-- If [a parameter's angle is not interior](hyp:h), then [its image in the unitary dual is
the character whose translation sign is the angle's unit-circle exponential and whose
reflection sign is determined by the label](goal). -/
lemma dihedralParameterToDual_endpoint (p : DihedralParameterSpace)
    (h : ¬dihedralAngleInterior p.1) :
    dihedralParameterToDual p = Quotient.mk _
      (dihedralEndpointIrreducible (Circle.exp p.1.1) (dihedralEndpointSign p.2)
        (dihedralAngle_endpoint_selfInverse p.1 h) (dihedralEndpointSign_selfInverse p.2)) := by
  simp only [dihedralParameterToDual, dif_neg h]

/-- If [a parameter's angle is interior](hyp:h), then [its image in the unitary dual has
natural weight two](goal). -/
lemma dihedralParameterToDual_weight_interior (p : DihedralParameterSpace)
    (h : dihedralAngleInterior p.1) :
    groupNaturalWeight infiniteDihedralGroup (dihedralParameterToDual p) = 2 := by
  rw [dihedralParameterToDual_interior p h]
  have : FiniteDimensional ℂ (dihedralInteriorIrreducible p.1.1 h.1 h.2).1.H := by
    change FiniteDimensional ℂ (EuclideanSpace ℂ (Fin 2))
    infer_instance
  rw [groupNaturalWeight_mk]
  exact dihedralInteriorIrreducible_finrank _ _ _

/-- If [a parameter's angle is not interior](hyp:h), then [its image in the unitary dual has
natural weight one](goal). -/
lemma dihedralParameterToDual_weight_endpoint (p : DihedralParameterSpace)
    (h : ¬dihedralAngleInterior p.1) :
    groupNaturalWeight infiniteDihedralGroup (dihedralParameterToDual p) = 1 := by
  rw [dihedralParameterToDual_endpoint p h]
  have : FiniteDimensional ℂ (dihedralEndpointIrreducible (Circle.exp p.1.1)
      (dihedralEndpointSign p.2) (dihedralAngle_endpoint_selfInverse p.1 h)
        (dihedralEndpointSign_selfInverse p.2)).1.H := by
    change FiniteDimensional ℂ ℂ
    infer_instance
  rw [groupNaturalWeight_mk]
  exact dihedralEndpointIrreducible_finrank _ _ _ _

/-- If [a point on the unit circle is one or negative one](hyp:he), then
[some endpoint label has that point as its sign](goal). -/
lemma dihedralEndpointSign_surjective_sign (e : Circle) (he : e = 1 ∨ e = -1) :
    ∃ l : DihedralEndpointLabel, dihedralEndpointSign l = e := by
  rcases he with rfl | rfl
  · exact ⟨.plus, rfl⟩
  · exact ⟨.minus, rfl⟩

/-- If [a point on the unit circle is one or negative one](hyp:hz), then
[there is a noninterior angle between zero and π whose unit-circle exponential is that point](goal). -/
lemma dihedralAngle_endpoint_surjective (z : Circle) (hz : z = 1 ∨ z = -1) :
    ∃ u : DihedralParameterInterval, ¬dihedralAngleInterior u ∧ Circle.exp u.1 = z := by
  rcases hz with rfl | rfl
  · exact ⟨dihedralZeroParameter, by simp [dihedralAngleInterior, dihedralZeroParameter],
      Circle.exp_zero⟩
  · exact ⟨dihedralPiParameter, by simp [dihedralAngleInterior, dihedralPiParameter],
      dihedral_exp_pi⟩

/-- [Every point of the infinite dihedral group's unitary dual comes from an angle and
endpoint label](goal). -/
lemma dihedralParameterToDual_surjective : Function.Surjective dihedralParameterToDual := by
  intro q
  induction q using Quotient.inductionOn with
  | _ π =>
    rcases dihedral_irreducible_models π with ⟨u, hu, huπ, hπ⟩ |
      ⟨z, e, hzsign, hesign, hz, he, hπ⟩
    · let p : DihedralParameterSpace := (⟨u, hu.le, huπ.le⟩, .plus)
      refine ⟨p, ?_⟩
      rw [dihedralParameterToDual_interior p ⟨hu, huπ⟩]
      exact Quotient.sound hπ
    · obtain ⟨u, hu, huz⟩ := dihedralAngle_endpoint_surjective z hzsign
      obtain ⟨l, hle⟩ := dihedralEndpointSign_surjective_sign e hesign
      refine ⟨(u, l), ?_⟩
      rw [dihedralParameterToDual_endpoint (u, l) hu]
      apply Quotient.sound
      apply groupRepresentationUnitaryEquivalent_trans infiniteDihedralGroup _ hπ
      exact (dihedralEndpointIrreducible_equivalent_iff _ _ _ _ _ _ _ _).mpr ⟨huz, hle⟩

/-- The unit-circle exponential [takes distinct angles between zero and π to distinct points](goal). -/
lemma dihedralAngle_exp_injective : Function.Injective (fun u : DihedralParameterInterval ↦
    Circle.exp u.1) := by
  intro u v h
  apply Subtype.ext
  have ha := congrArg (fun z : Circle ↦ Complex.arg (z : ℂ)) h
  rw [Circle.arg_exp (by linarith [u.2.1, Real.pi_pos]) u.2.2,
    Circle.arg_exp (by linarith [v.2.1, Real.pi_pos]) v.2.2] at ha
  exact ha

/-- For [a first angle and label](hyp:p) and [a second angle and label](hyp:q),
[parameter equivalence](goal) means that [their angles agree](step:1) and
[either the first angle is interior or their labels agree](step:2). -/
def dihedralParameterRelation (p q : DihedralParameterSpace) : Prop :=
  p.1 = q.1 ∧ (dihedralAngleInterior p.1 ∨ p.2 = q.2)

/-- [Two parameters have the same image in the unitary dual exactly when their angles agree
and either that angle is interior or their labels agree](goal). -/
lemma dihedralParameterToDual_fiber (p q : DihedralParameterSpace) :
    dihedralParameterToDual p = dihedralParameterToDual q ↔ dihedralParameterRelation p q := by
  classical
  by_cases hp : dihedralAngleInterior p.1
  · by_cases hq : dihedralAngleInterior q.1
    · rw [dihedralParameterToDual_interior p hp, dihedralParameterToDual_interior q hq]
      constructor
      · intro h
        have he := (dihedralInteriorIrreducible_equivalent_iff _ _ hp.1 hp.2 hq.1 hq.2).mp
          (Quotient.exact h)
        exact ⟨Subtype.ext he, Or.inl hp⟩
      · rintro ⟨hu, _⟩
        exact Quotient.sound ((dihedralInteriorIrreducible_equivalent_iff _ _ _ _ _ _).mpr
          (congrArg Subtype.val hu))
    · constructor
      · intro h
        have hw := congrArg (groupNaturalWeight infiniteDihedralGroup) h
        rw [dihedralParameterToDual_weight_interior p hp,
          dihedralParameterToDual_weight_endpoint q hq] at hw
        exact False.elim (by norm_num at hw)
      · rintro ⟨hu, _⟩
        exact False.elim (hq (hu ▸ hp))
  · by_cases hq : dihedralAngleInterior q.1
    · constructor
      · intro h
        have hw := congrArg (groupNaturalWeight infiniteDihedralGroup) h
        rw [dihedralParameterToDual_weight_endpoint p hp,
          dihedralParameterToDual_weight_interior q hq] at hw
        exact False.elim (by norm_num at hw)
      · rintro ⟨hu, _⟩
        exact False.elim (hp (hu ▸ hq))
    · rw [dihedralParameterToDual_endpoint p hp, dihedralParameterToDual_endpoint q hq]
      constructor
      · intro h
        have he := (dihedralEndpointIrreducible_equivalent_iff _ _ _ _ _ _ _ _).mp
          (Quotient.exact h)
        exact ⟨dihedralAngle_exp_injective he.1,
          Or.inr (dihedralEndpointSign_injective he.2)⟩
      · rintro ⟨hu, hi | hl⟩
        · exact False.elim (hp hi)
        · apply Quotient.sound
          exact (dihedralEndpointIrreducible_equivalent_iff _ _ _ _ _ _ _ _).mpr
            ⟨congrArg (fun u : DihedralParameterInterval ↦ Circle.exp u.1) hu,
              congrArg dihedralEndpointSign hl⟩

/-- [A parameter lies outside the endpoint set exactly when its angle is strictly between
zero and π](goal). -/
lemma dihedralParameter_notEndpoint_iff (p : DihedralParameterSpace) :
    p ∉ dihedralParameterEndpoints ↔ dihedralAngleInterior p.1 := by
  simp only [dihedralParameterEndpoints, mem_prod, mem_insert_iff, mem_singleton_iff,
    mem_univ, and_true, not_or]
  constructor
  · rintro ⟨h0, hπ⟩
    constructor
    · exact lt_of_le_of_ne p.1.2.1 (Ne.symm (fun h ↦ h0 (Subtype.ext h)))
    · exact lt_of_le_of_ne p.1.2.2 (fun h ↦ hπ (Subtype.ext h))
  · intro h
    constructor
    · intro he
      have hv := congrArg Subtype.val he
      change p.1.1 = 0 at hv
      exact (ne_of_gt h.1) hv
    · intro he
      have hv := congrArg Subtype.val he
      change p.1.1 = Real.pi at hv
      exact (ne_of_lt h.2) hv

/-- [The image of any parameter in the unitary dual has natural weight at most two](goal). -/
lemma dihedralParameterToDual_weight_le (p : DihedralParameterSpace) :
    groupNaturalWeight infiniteDihedralGroup (dihedralParameterToDual p) ≤ 2 := by
  by_cases h : dihedralAngleInterior p.1
  · rw [dihedralParameterToDual_weight_interior p h]
  · rw [dihedralParameterToDual_weight_endpoint p h]
    norm_num

/-- If [a parameter lies outside the endpoint set](hyp:h), then [flipping its label leaves
its image in the unitary dual unchanged](goal). -/
lemma dihedralParameterToDual_flip_interior (p : DihedralParameterSpace)
    (h : p ∉ dihedralParameterEndpoints) :
    dihedralParameterToDual (dihedralParameterFlip p) = dihedralParameterToDual p := by
  apply (dihedralParameterToDual_fiber _ _).mpr
  exact ⟨rfl, Or.inl ((dihedralParameter_notEndpoint_iff p).mp h)⟩

/-- If [a parameter belongs to the endpoint set](hyp:h), then [its image in the unitary dual
differs from the image obtained by flipping its label](goal). -/
lemma dihedralParameterToDual_flip_endpoint (p : DihedralParameterSpace)
    (h : p ∈ dihedralParameterEndpoints) :
    dihedralParameterToDual p ≠ dihedralParameterToDual (dihedralParameterFlip p) := by
  intro he
  have hf := (dihedralParameterToDual_fiber _ _).mp he
  have hn : ¬dihedralAngleInterior p.1 := by
    intro hi
    exact (dihedralParameter_notEndpoint_iff p).mpr hi h
  have hl : p.2 = (dihedralParameterFlip p).2 := hf.2.resolve_left hn
  cases hp : p.2 <;> simp [dihedralParameterFlip, hp] at hl

/-- The [equivalence relation on dihedral parameters](goal) identifies equal interior angles
regardless of label and identifies endpoint parameters only when both angle and label agree. -/
instance : Setoid DihedralParameterSpace where
  r := dihedralParameterRelation
  iseqv := by
    constructor
    · intro p
      exact (dihedralParameterToDual_fiber p p).mp rfl
    · intro p q h
      exact (dihedralParameterToDual_fiber q p).mp
        (((dihedralParameterToDual_fiber p q).mpr h).symm)
    · intro p q r hpq hqr
      exact (dihedralParameterToDual_fiber p r).mp
        (((dihedralParameterToDual_fiber p q).mpr hpq).trans
          ((dihedralParameterToDual_fiber q r).mpr hqr))

/-- The [doubled interval](goal) is the quotient of the angle-and-label space that identifies
the two labels at each interior angle and retains both labels at each endpoint. -/
abbrev DihedralDoubledInterval := Quotient (inferInstance : Setoid DihedralParameterSpace)

/-- The [bijection from the doubled interval to the infinite dihedral group's unitary dual](goal)
sends each parameter class to its associated irreducible representation class. -/
noncomputable def dihedralDoubledIntervalEquiv :
    DihedralDoubledInterval ≃ UnitaryDual infiniteDihedralGroup :=
  Equiv.ofBijective
    (Quotient.lift dihedralParameterToDual
      (fun p q h ↦ (dihedralParameterToDual_fiber p q).mpr h)) (by
      constructor
      · intro x y
        induction x using Quotient.inductionOn with
        | _ p =>
          induction y using Quotient.inductionOn with
          | _ q =>
            intro h
            exact Quotient.sound ((dihedralParameterToDual_fiber p q).mp h)
      · intro q
        obtain ⟨p, hp⟩ := dihedralParameterToDual_surjective q
        exact ⟨Quotient.mk _ p, hp⟩)

end Papers.PedersenFellMooreRanks
