module

public import Papers.DixmierSpectra260926319v2.Certificate.PureStateGNSUnitization
import Mathlib.Tactic.NormNum

/-!
# The orbit and closed-cover inputs for pure-state equivalence

The named source statements concern GNS equivalence on the actual
weak-star pure-state subtype. The unitary action, its restriction to
the augmentation puncture, and the comparison with original-algebra
GNS equivalence are proved by the certificate.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed

universe u

local notation "Pure[" B "]" => {f : WeakDual ℂ B // IsPureState f}

/-- Glimm–Kadison, *Unitary Operators in C*-Algebras*, Pacific J. Math.
10 (1960), pp. 547–556, Corollary 8. Two pure states induce equivalent
representations exactly when they are conjugate by an algebra unitary.
The certificate uses the unital case for the algebra or its unitization.
https://doi.org/10.2140/pjm.1960.10.547 -/
axiom glimmKadison_corollary_8_pure_state_conjugacy
    {B : Type u} [CStarAlgebra B] (f g : Pure[B]) :
    pureStateGNSEquivalent f g ↔ ∃ v : unitary B, ∀ b : B,
      f.val b = g.val (star (v : B) * b * (v : B))

/-- Glimm–Kadison, *Unitary Operators in C*-Algebras*, Corollary 9,
p. 551. Pure states at dual norm distance strictly less than two
induce equivalent representations.
https://doi.org/10.2140/pjm.1960.10.547 -/
axiom glimmKadison_corollary_9_pure_state_norm_lt_two
    {B : Type u} [CStarAlgebra B] (f g : Pure[B])
    (h : ‖f.val.toStrongDual - g.val.toStrongDual‖ < 2) :
    pureStateGNSEquivalent f g

/-- Farah, *A Dichotomy for the Mackey Borel Structure*, Proposition 7
in the author's version, pp. 4–5. For a separable C*-algebra the
equivalence of pure states is a countable union of closed sets in the
product of the weak-star pure-state topologies.
https://arxiv.org/abs/0908.1943v2
https://doi.org/10.1142/9789814360548_0005 -/
axiom farah_proposition_7_pure_state_equivalence_closed_cover
    {B : Type u} [NonUnitalCStarAlgebra B] [TopologicalSpace.SeparableSpace B] :
    ∃ C : ℕ → Set (Pure[B] × Pure[B]), (∀ n, IsClosed (C n)) ∧
      {p : Pure[B] × Pure[B] | pureStateGNSEquivalent p.1 p.2} = ⋃ n, C n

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
