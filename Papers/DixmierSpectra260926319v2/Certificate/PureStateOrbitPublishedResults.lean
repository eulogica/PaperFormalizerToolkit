module

public import Papers.DixmierSpectra260926319v2.Certificate.PureStateGNSUnitization
public import Toolkit.Foundations.Operator.DisjointRepresentations
public import Toolkit.Foundations.Operator.KadisonTransitivity
import Mathlib.Tactic.NormNum

/-!
# The orbit and closed-cover inputs for pure-state equivalence

The named source statements concern GNS equivalence on the actual
weak-star pure-state subtype, and are proved here. Conjugacy by a unitary
(Glimm–Kadison, Corollary 8) comes from Kadison's transitivity theorem and
the uniqueness of the GNS representation. The norm criterion (Corollary 9)
comes from the density theorem for two inequivalent irreducible
representations. For the closed cover (Farah, Proposition 7) take a dense
sequence uₙ in the unitary group of the unitization: f and g are equivalent
exactly when, for some n, f is at distance at most one from the conjugate
of g by uₙ, and this condition is weak-star closed.

The unitary action, its restriction to the augmentation puncture, and the
comparison with original-algebra GNS equivalence are proved by the
certificate as well.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed

universe u

local notation "Pure[" B "]" => {f : WeakDual ℂ B // IsPureState f}

/-- An irreducible representation in the bundled form is irreducible as an action. -/
theorem irreducibleRepresentation_isIrreducibleAction
    {A : Type u} [NonUnitalCStarAlgebra A] (π : IrreducibleRepresentation A) :
    Toolkit.Foundations.Operator.IsIrreducibleAction π.val.hom :=
  ⟨π.2.1, fun V hV hinv => (π.2.2 ⟨V, hV⟩ hinv).imp
    (congrArg ClosedSubmodule.toSubmodule) (congrArg ClosedSubmodule.toSubmodule)⟩

/-- An irreducible representation of a unital algebra is unital. -/
theorem irreducibleRepresentation_hom_one
    {B : Type u} [CStarAlgebra B] (π : IrreducibleRepresentation B) : π.val.hom 1 = 1 := by
  refine ContinuousLinearMap.ext fun v => sub_eq_zero.mp ?_
  refine π.eq_zero_of_forall_apply_eq_zero _ fun a => ?_
  have h1 : π.val.hom a (π.val.hom 1 v) = π.val.hom a v := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_one]
  rw [map_sub, h1]
  exact sub_self _

/-- An irreducible representation of a unital algebra, as a unital star homomorphism. -/
noncomputable def irreducibleRepresentationUnital
    {B : Type u} [CStarAlgebra B] (π : IrreducibleRepresentation B) :
    B →⋆ₐ[ℂ] (π.val.H →L[ℂ] π.val.H) :=
  { π.val.hom with
    map_one' := irreducibleRepresentation_hom_one π
    commutes' := fun c => by
      change π.val.hom (algebraMap ℂ B c) = _
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
        irreducibleRepresentation_hom_one] }

/-- The vector functional of the vector `σ(v)η` is the conjugate of the one of `η`. -/
theorem inner_hom_unitary
    {B : Type u} [CStarAlgebra B] (π : HilbertRepresentation B) (v b : B) (η : π.H) :
    inner ℂ (π.hom v η) (π.hom b (π.hom v η)) = inner ℂ η (π.hom (star v * b * v) η) := by
  rw [map_mul, map_mul, map_star, mul_apply_eq_comp, mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- Glimm–Kadison, *Unitary Operators in C*-Algebras*, Pacific J. Math.
10 (1960), pp. 547–556, Corollary 8. Two pure states induce equivalent
representations exactly when they are conjugate by an algebra unitary.
The certificate uses the unital case for the algebra or its unitization.
https://doi.org/10.2140/pjm.1960.10.547 -/
theorem glimmKadison_corollary_8_pure_state_conjugacy
    {B : Type u} [CStarAlgebra B] (f g : Pure[B]) :
    pureStateGNSEquivalent f g ↔ ∃ v : unitary B, ∀ b : B,
      f.val b = g.val (star (v : B) * b * (v : B)) := by
  let d := pureStateGNS f
  let e := pureStateGNS g
  constructor
  · rintro ⟨W, hW⟩
    obtain ⟨v, hv⟩ := Toolkit.Foundations.Operator.exists_unitary_apply_eq
      (irreducibleRepresentationUnital e.rep) (irreducibleRepresentation_isIrreducibleAction e.rep)
      e.norm_vector ((W.norm_map d.vector).trans d.norm_vector)
    change e.rep.val.hom (v : B) e.vector = W d.vector at hv
    refine ⟨v, fun b => ?_⟩
    calc f.val b = inner ℂ d.vector (d.rep.val.hom b d.vector) := (d.eval b).symm
      _ = inner ℂ (W d.vector) (W (d.rep.val.hom b d.vector)) := (W.inner_map_map _ _).symm
      _ = inner ℂ (W d.vector) (e.rep.val.hom b (W d.vector)) :=
          congrArg (inner ℂ (W d.vector)) (hW b d.vector)
      _ = inner ℂ e.vector (e.rep.val.hom (star (v : B) * b * v) e.vector) := by
          rw [← hv, inner_hom_unitary]
      _ = _ := e.eval _
  · rintro ⟨v, hv⟩
    have hnorm : ‖e.rep.val.hom (v : B) e.vector‖ = 1 := by
      have h1 := inner_hom_unitary e.rep.val (v : B) 1 e.vector
      rw [mul_one, Unitary.coe_star_mul_self, irreducibleRepresentation_hom_one,
        one_apply_eq_self, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, e.norm_vector] at h1
      have h2 : ‖e.rep.val.hom (v : B) e.vector‖ ^ 2 = 1 := by
        rw [RCLike.ofReal_one, one_pow] at h1
        exact Complex.ofReal_injective
          ((Complex.ofReal_pow _ _).trans (h1.trans Complex.ofReal_one.symm))
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
    let d' : PureStateGNSData f :=
      { rep := e.rep
        vector := e.rep.val.hom (v : B) e.vector
        norm_vector := hnorm
        eval := fun b => by rw [inner_hom_unitary, e.eval, hv]
        cyclic := e.rep.dense_orbit_span _ fun h => by simp [h] at hnorm }
    exact d.unitaryEquivalent d'

/-- Glimm–Kadison, *Unitary Operators in C*-Algebras*, Corollary 9,
p. 551. Pure states at dual norm distance strictly less than two
induce equivalent representations.
https://doi.org/10.2140/pjm.1960.10.547 -/
theorem glimmKadison_corollary_9_pure_state_norm_lt_two
    {B : Type u} [CStarAlgebra B] (f g : Pure[B])
    (h : ‖f.val.toStrongDual - g.val.toStrongDual‖ < 2) :
    pureStateGNSEquivalent f g := by
  let d := pureStateGNS f
  let e := pureStateGNS g
  by_contra hne
  have hzero (T : d.rep.val.H →L[ℂ] e.rep.val.H)
      (hT : ∀ (a : B) (x : d.rep.val.H), T (d.rep.val.hom a x) = e.rep.val.hom a (T x)) :
      T = 0 := by
    by_contra h0
    obtain ⟨_, U, _, _, hU⟩ := derezinskiGerard_theorem_6_29_schur d.rep e.rep T h0 hT
    exact hne ⟨U, hU⟩
  obtain ⟨a, ha, h1⟩ := Toolkit.Foundations.Operator.exists_two_sub_lt_norm_of_disjoint
    (π := irreducibleRepresentationUnital d.rep) (ρ := irreducibleRepresentationUnital e.rep)
    (irreducibleRepresentation_isIrreducibleAction d.rep)
    (irreducibleRepresentation_isIrreducibleAction e.rep) hzero d.norm_vector e.norm_vector
    (sub_pos.mpr h)
  have h2 : ‖f.val a - g.val a‖ ≤ ‖f.val.toStrongDual - g.val.toStrongDual‖ := by
    have h3 := (f.val.toStrongDual - g.val.toStrongDual).le_opNorm_of_le ha
    rw [mul_one] at h3
    exact h3
  rw [sub_sub_cancel] at h1
  refine absurd h1 (not_lt.mpr ?_)
  refine le_trans (le_of_eq ?_) h2
  rw [← d.eval a, ← e.eval a]
  rfl

/-- Conjugation by nearby unitaries moves a contraction by at most twice their distance. -/
theorem norm_conjugate_sub_conjugate_le
    {B : Type u} [CStarAlgebra B] (u v : unitary B) {b : B} (hb : ‖b‖ ≤ 1) :
    ‖star (v : B) * b * v - star (u : B) * b * u‖ ≤ 2 * ‖(v : B) - u‖ := by
  have h1 : star (v : B) * b * v - star (u : B) * b * u =
      star ((v : B) - u) * b * v + star (u : B) * b * ((v : B) - u) := by
    rw [star_sub]
    noncomm_ring
  have hu (w : unitary B) : ‖(w : B)‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial B with h | h
    · rw [Subsingleton.elim (w : B) 0, norm_zero]
      exact zero_le_one
    · exact (CStarRing.norm_coe_unitary w).le
  rw [h1, two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc _ ≤ ‖star ((v : B) - u)‖ * ‖b‖ * ‖(v : B)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖star ((v : B) - u)‖ * 1 * 1 := by gcongr; exact hu v
      _ = _ := by rw [mul_one, mul_one, norm_star]
  · calc _ ≤ ‖star (u : B)‖ * ‖b‖ * ‖(v : B) - u‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * 1 * ‖(v : B) - u‖ := by gcongr; exact (norm_star _).trans_le (hu u)
      _ = _ := by rw [one_mul, one_mul]

/-- For a sequence dense in the unitary group, equivalence of pure states means that one of them is
at distance at most one from a conjugate of the other by a member of the sequence. -/
theorem pureStateGNSEquivalent_iff_exists_near
    {B : Type u} [CStarAlgebra B] {w : ℕ → unitary B} (hw : DenseRange w) (f g : Pure[B]) :
    pureStateGNSEquivalent f g ↔ ∃ n, ∀ b : B, ‖b‖ ≤ 1 →
      ‖f.val b - g.val (star (w n : B) * b * (w n : B))‖ ≤ 1 := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := (glimmKadison_corollary_8_pure_state_conjugacy f g).mp h
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hw v (1 / 2) (by norm_num)
    refine ⟨n, fun b hb => ?_⟩
    rw [hv, ← map_sub]
    have h1 := g.val.toStrongDual.le_opNorm (star (v : B) * b * v - star (w n : B) * b * w n)
    rw [isPureState_norm_eq_one g.property, one_mul] at h1
    refine h1.trans ((norm_conjugate_sub_conjugate_le (w n) v hb).trans ?_)
    have h2 : ‖(v : B) - w n‖ < 1 / 2 := by
      rw [← dist_eq_norm]
      exact hn
    linarith
  · rintro ⟨n, hn⟩
    let _ : MulAction (unitary B) Pure[B] := unitaryPureStateAction
    have h1 : pureStateGNSEquivalent f (w n • g) := by
      refine glimmKadison_corollary_9_pure_state_norm_lt_two f (w n • g)
        (lt_of_le_of_lt ?_ one_lt_two)
      refine ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun b hb => ?_
      have h2 := hn b hb.le
      rw [← unitaryPureStateAction_smul_eval (w n) g b] at h2
      exact h2
    have h2 : pureStateGNSEquivalent (w n • g) g :=
      (glimmKadison_corollary_8_pure_state_conjugacy _ g).mpr
        ⟨w n, fun b => unitaryPureStateAction_smul_eval (w n) g b⟩
    exact pureStateGNSEquivalent_equivalence.trans h1 h2

/-- Farah, *A Dichotomy for the Mackey Borel Structure*, Proposition 7
in the author's version, pp. 4–5. For a separable C*-algebra the
equivalence of pure states is a countable union of closed sets in the
product of the weak-star pure-state topologies.
https://arxiv.org/abs/0908.1943v2
https://doi.org/10.1142/9789814360548_0005 -/
theorem farah_proposition_7_pure_state_equivalence_closed_cover
    {B : Type u} [NonUnitalCStarAlgebra B] [TopologicalSpace.SeparableSpace B] :
    ∃ C : ℕ → Set (Pure[B] × Pure[B]), (∀ n, IsClosed (C n)) ∧
      {p : Pure[B] × Pure[B] | pureStateGNSEquivalent p.1 p.2} = ⋃ n, C n := by
  have : SecondCountableTopology (Unitization ℂ B) := by
    have : SecondCountableTopology B :=
      UniformSpace.secondCountable_of_separable B
    exact (Unitization.uniformEquivProd (𝕜 := ℂ) (A := B)).toHomeomorph.secondCountableTopology
  obtain ⟨w, hw⟩ := TopologicalSpace.exists_dense_seq (unitary (Unitization ℂ B))
  let F : Pure[B] → Pure[Unitization ℂ B] := fun f => (unitizationPureStateLift f).val
  have hF (b : Unitization ℂ B) : Continuous fun f : Pure[B] => (F f).val b :=
    (WeakDual.eval_continuous b).comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp unitizationNonAugmentationPureStateHomeomorph.symm.continuous))
  refine ⟨fun n => {p | ∀ b : Unitization ℂ B, ‖b‖ ≤ 1 →
    ‖(F p.1).val b - (F p.2).val (star (w n : Unitization ℂ B) * b * (w n : Unitization ℂ B))‖ ≤ 1},
    fun n => ?_, ?_⟩
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun b => isClosed_iInter fun _ => ?_
    exact isClosed_le (((hF _).comp continuous_fst).sub ((hF _).comp continuous_snd)).norm
      continuous_const
  · ext p
    rw [Set.mem_iUnion]
    change pureStateGNSEquivalent p.1 p.2 ↔ _
    rw [← pureStateGNSEquivalent_unitization_iff]
    exact pureStateGNSEquivalent_iff_exists_near hw _ _

/-- On the actual weak-star pure-state space, the GNS relation is the
orbit relation of the norm-unitary group. -/
theorem pureStateGNSEquivalent_iff_unitary_orbit
    {B : Type u} [CStarAlgebra B] (f g : Pure[B]) :
    letI : MulAction (unitary B) Pure[B] := unitaryPureStateAction
    pureStateGNSEquivalent f g ↔ ∃ v : unitary B, v • g = f := by
  letI : MulAction (unitary B) Pure[B] := unitaryPureStateAction
  rw [glimmKadison_corollary_8_pure_state_conjugacy f g]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, Subtype.ext ?_⟩
    apply WeakDual.toStrongDual.injective
    apply ContinuousLinearMap.ext
    intro b
    change (v • g).val b = f.val b
    exact (unitaryPureStateAction_smul_eval v g b).trans (hv b).symm
  · rintro ⟨v, hv⟩
    refine ⟨v, fun b => ?_⟩
    exact (congrArg (fun s : Pure[B] => s.val b) hv).symm.trans
      (unitaryPureStateAction_smul_eval v g b)

/-- The original-algebra GNS relation is the restricted unitization
orbit relation under the pure-state homeomorphism. -/
theorem pureStateGNSEquivalent_iff_nonaugmentation_orbit
    {A : Type u} [NonUnitalCStarAlgebra A] (f g : Pure[A]) :
    pureStateGNSEquivalent f g ↔
      ∃ v : unitary (Unitization ℂ A),
        v • unitizationPureStateLift g = unitizationPureStateLift f := by
  letI : MulAction (unitary (Unitization ℂ A)) Pure[Unitization ℂ A] :=
    unitaryPureStateAction
  rw [← pureStateGNSEquivalent_unitization_iff f g,
    pureStateGNSEquivalent_iff_unitary_orbit]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, Subtype.ext hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, congrArg Subtype.val hv⟩

/-- The paper uses the norm-two consequence of Glimm–Kadison
Corollary 9 for inequivalent pure states. -/
theorem pureState_norm_sub_eq_two_of_not_gns_equivalent
    {B : Type u} [CStarAlgebra B] (f g : Pure[B])
    (h : ¬pureStateGNSEquivalent f g) :
    ‖f.val.toStrongDual - g.val.toStrongDual‖ = 2 := by
  apply le_antisymm
  · calc
      _ ≤ ‖f.val.toStrongDual‖ + ‖g.val.toStrongDual‖ := norm_sub_le _ _
      _ = 2 := by
        rw [isPureState_norm_eq_one f.property, isPureState_norm_eq_one g.property]
        norm_num
  · exact le_of_not_gt (fun hDist =>
      h (glimmKadison_corollary_9_pure_state_norm_lt_two f g hDist))

/-- The unital pure-state orbit relation has the weak-star closed cover
supplied by Farah's proposition. -/
theorem pureState_unitary_orbit_closed_cover
    {B : Type u} [CStarAlgebra B] [TopologicalSpace.SeparableSpace B] :
    letI : MulAction (unitary B) Pure[B] := unitaryPureStateAction
    ∃ C : ℕ → Set (Pure[B] × Pure[B]), (∀ n, IsClosed (C n)) ∧
      {p : Pure[B] × Pure[B] | ∃ v : unitary B, v • p.2 = p.1} = ⋃ n, C n := by
  letI : MulAction (unitary B) Pure[B] := unitaryPureStateAction
  obtain ⟨C, hClosed, hCover⟩ :=
    farah_proposition_7_pure_state_equivalence_closed_cover (B := B)
  refine ⟨C, hClosed, ?_⟩
  rw [← hCover]
  ext p
  exact (pureStateGNSEquivalent_iff_unitary_orbit p.1 p.2).symm

/-- The nonunital presentation by the invariant open unitization carrier
has the same closed-cover property as the original GNS relation. -/
theorem nonaugmentation_orbit_closed_cover
    {A : Type u} [NonUnitalCStarAlgebra A] [TopologicalSpace.SeparableSpace A] :
    let S := unitizationNonAugmentationSubMulAction (A := A)
    ∃ C : ℕ → Set (S × S), (∀ n, IsClosed (C n)) ∧
      {p : S × S | ∃ v : unitary (Unitization ℂ A), v • p.2 = p.1} = ⋃ n, C n := by
  let S := unitizationNonAugmentationSubMulAction (A := A)
  let e : S ≃ₜ Pure[A] := unitizationNonAugmentationPureStateHomeomorph
  let E : S × S → Pure[A] × Pure[A] := fun p => (e p.1, e p.2)
  have hCont : Continuous E :=
    (e.continuous.comp continuous_fst).prodMk (e.continuous.comp continuous_snd)
  obtain ⟨C, hClosed, hCover⟩ :=
    farah_proposition_7_pure_state_equivalence_closed_cover (B := A)
  refine ⟨fun n => E ⁻¹' C n, fun n => (hClosed n).preimage hCont, ?_⟩
  ext p
  have hp : (∃ v : unitary (Unitization ℂ A), v • p.2 = p.1) ↔
      pureStateGNSEquivalent (e p.1) (e p.2) := by
    rw [pureStateGNSEquivalent_iff_nonaugmentation_orbit]
    change (∃ v : unitary (Unitization ℂ A), v • p.2 = p.1) ↔
      (∃ v : unitary (Unitization ℂ A), v • e.symm (e p.2) = e.symm (e p.1))
    simp only [e.symm_apply_apply]
  change (∃ v : unitary (Unitization ℂ A), v • p.2 = p.1) ↔ p ∈ ⋃ n, E ⁻¹' C n
  rw [hp]
  change E p ∈ {q : Pure[A] × Pure[A] | pureStateGNSEquivalent q.1 q.2} ↔
    p ∈ ⋃ n, E ⁻¹' C n
  rw [hCover]
  simp only [Set.mem_iUnion, Set.mem_preimage]

end Papers.DixmierSpectra260926319v2.Certificate
