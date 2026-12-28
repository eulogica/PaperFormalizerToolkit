module
public import Papers.PedersenFellMooreRanks.Helpers.CitedHereditary
public import Papers.PedersenFellMooreRanks.Helpers.HomogeneousLocalForm
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Fell homogeneous local form
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open Set Ordinal
open scoped ZeroAtInfty ComplexOrder

-- @node: idealAsSubalgebra_exists
/-- For a closed self-adjoint ideal I, [there is a closed complex self-adjoint subalgebra
whose underlying set is exactly I](goal). -/
lemma idealAsSubalgebra_exists {A : Type u} [NonUnitalCStarAlgebra A] (I : ClosedStarIdeal A) :
    ∃ S : NonUnitalStarSubalgebra ℂ A, IsClosed (S : Set A) ∧ (S : Set A) = I.ideal := by
  exact ⟨idealAsSubalgebra I, I.isClosed, rfl⟩

/-- For a closed ideal J and a nondegenerate representation of the quotient by J,
[the closed linear span of the operator ranges after pullback is the entire Hilbert space](goal). -/
lemma quotientPullback_nondegenerate {B : Type u} [NonUnitalCStarAlgebra B]
    (J : ClosedStarIdeal B) (π : HilbertRepresentation.{u, u} (ClosedStarIdeal.CStarQuotient J)) :
    (⨆ b : B, LinearMap.range
      ((π.ρ.comp (ClosedStarIdeal.quotientMap J)) b).toLinearMap).topologicalClosure = ⊤ := by
  change (⨆ b : B, LinearMap.range
    (π.ρ (ClosedStarIdeal.quotientMap J b)).toLinearMap).topologicalClosure = ⊤
  have hspan : (⨆ b : B, LinearMap.range
      (π.ρ (ClosedStarIdeal.quotientMap J b)).toLinearMap) =
      ⨆ q : ClosedStarIdeal.CStarQuotient J, LinearMap.range (π.ρ q).toLinearMap := by
    apply le_antisymm
    · apply iSup_le
      intro b
      exact le_iSup_of_le (ClosedStarIdeal.quotientMap J b) le_rfl
    · apply iSup_le
      intro q
      obtain ⟨b, hb⟩ := ClosedStarIdeal.quotientMap_surjective J q
      calc
        LinearMap.range (π.ρ q).toLinearMap =
            LinearMap.range (π.ρ (ClosedStarIdeal.quotientMap J b)).toLinearMap := by
          rw [hb]
        _ ≤ ⨆ b' : B, LinearMap.range
            (π.ρ (ClosedStarIdeal.quotientMap J b')).toLinearMap :=
          le_iSup_of_le b le_rfl
  rw [hspan]
  exact π.nondegenerate

/-- For [a closed self-adjoint ideal J](hyp:J) and [a representation π of the quotient by
J](hyp:π), the [pullback representation](goal) has [the same Hilbert space as π](step:1),
[acts by first applying the quotient map and then π](step:2), and
[is nondegenerate](step:3). -/
noncomputable def quotientPullbackRepresentation {B : Type u} [NonUnitalCStarAlgebra B]
    (J : ClosedStarIdeal B) (π : HilbertRepresentation.{u, u} (ClosedStarIdeal.CStarQuotient J)) :
    HilbertRepresentation.{u, u} B where
  H := π.H
  ρ := π.ρ.comp (ClosedStarIdeal.quotientMap J)
  nondegenerate := quotientPullback_nondegenerate J π

/-- For an irreducible representation of the quotient by a closed ideal J,
[its pullback along the quotient map is irreducible](goal). -/
lemma quotientPullback_irreducible {B : Type u} [NonUnitalCStarAlgebra B]
    (J : ClosedStarIdeal B)
    (π : IrreducibleHilbertRepresentation.{u, u} (ClosedStarIdeal.CStarQuotient J)) :
    (quotientPullbackRepresentation J π.1).IsIrreducible := by
  refine ⟨π.2.1, ?_⟩
  intro V hV hInv
  apply π.2.2 V hV
  intro q ξ hξ
  obtain ⟨b, hb⟩ := ClosedStarIdeal.quotientMap_surjective J q
  have hbV : (quotientPullbackRepresentation J π.1).ρ b ξ ∈ V := hInv b ξ hξ
  change π.1.ρ (ClosedStarIdeal.quotientMap J b) ξ ∈ V at hbV
  rw [hb] at hbV
  exact hbV

/-- If [an irreducible representation π annihilates every element of J](hyp:hJ),
[there is an irreducible representation of the quotient by J whose pullback is unitarily
equivalent to π](goal). -/
lemma quotientFactor_irreducible {B : Type u} [NonUnitalCStarAlgebra B]
    (J : ClosedStarIdeal B) (π : IrreducibleHilbertRepresentation.{u, u} B)
    (hJ : ∀ b : B, b ∈ J.ideal → b ∈ π.1.kernel) :
    ∃ τ : IrreducibleHilbertRepresentation.{u, u} (ClosedStarIdeal.CStarQuotient J),
      (quotientPullbackRepresentation J τ.1).UnitaryEquivalent π.1 := by
  have hvanish (b : B) (hb : b ∈ J.ideal) : π.1.ρ b = 0 := by
    have hker := hJ b hb
    change π.1.ρ b = 0 at hker
    exact hker
  obtain ⟨ψ, hψ, _⟩ := ClosedStarIdeal.factorThroughQuotient J π.1.ρ hvanish
  let ρQ : HilbertRepresentation.{u, u} (ClosedStarIdeal.CStarQuotient J) := {
    H := π.1.H
    ρ := ψ
    nondegenerate := by
      have hspan :
          (⨆ q : ClosedStarIdeal.CStarQuotient J,
            LinearMap.range (ψ q).toLinearMap) =
          (⨆ b : B, LinearMap.range (π.1.ρ b).toLinearMap) := by
        apply le_antisymm
        · apply iSup_le
          intro q
          obtain ⟨b, hb⟩ := ClosedStarIdeal.quotientMap_surjective J q
          rw [← hb, hψ b]
          exact le_iSup_of_le b le_rfl
        · apply iSup_le
          intro b
          rw [← hψ b]
          exact le_iSup_of_le (ClosedStarIdeal.quotientMap J b) le_rfl
      rw [hspan]
      exact π.1.nondegenerate
  }
  have hρQirred : ρQ.IsIrreducible := by
    refine ⟨π.2.1, ?_⟩
    intro V hV hInv
    apply π.2.2 V hV
    intro b ξ hξ
    rw [← hψ b]
    exact hInv (ClosedStarIdeal.quotientMap J b) ξ hξ
  let τ : IrreducibleHilbertRepresentation.{u, u} (ClosedStarIdeal.CStarQuotient J) :=
    ⟨ρQ, hρQirred⟩
  refine ⟨τ, ?_⟩
  refine ⟨LinearIsometryEquiv.refl ℂ π.1.H, ?_⟩
  intro b ξ
  change ψ (ClosedStarIdeal.quotientMap J b) ξ = π.1.ρ b ξ
  exact congrArg (fun T => T ξ) (hψ b)

/-- For [a closed self-adjoint ideal J](hyp:J), the [quotient dual pullback](goal) sends each
unitary equivalence class of irreducible quotient representations to the class obtained by
composition with the quotient map. -/
noncomputable def quotientDualPullback {B : Type u} [NonUnitalCStarAlgebra B]
    (J : ClosedStarIdeal B) :
    AlgebraDual.{u, u} (ClosedStarIdeal.CStarQuotient J) → AlgebraDual.{u, u} B :=
  Quotient.map
    (fun π : IrreducibleHilbertRepresentation.{u, u} (ClosedStarIdeal.CStarQuotient J) =>
      (⟨quotientPullbackRepresentation J π.1, quotientPullback_irreducible J π⟩ :
        IrreducibleHilbertRepresentation.{u, u} B))
    (by
      intro π σ h
      rcases h with ⟨U, hU⟩
      refine ⟨U, ?_⟩
      intro b ξ
      change U (π.1.ρ (ClosedStarIdeal.quotientMap J b) ξ) =
        σ.1.ρ (ClosedStarIdeal.quotientMap J b) (U ξ)
      exact hU (ClosedStarIdeal.quotientMap J b) ξ)

/-- For an irreducible representation π of a quotient by J, [pulling back its equivalence
class gives the equivalence class of its pullback representation](goal). -/
lemma quotientDualPullback_mk {B : Type u} [NonUnitalCStarAlgebra B]
    (J : ClosedStarIdeal B)
    (π : IrreducibleHilbertRepresentation.{u, u} (ClosedStarIdeal.CStarQuotient J)) :
    quotientDualPullback J (Quotient.mk _ π) =
      Quotient.mk _ ⟨quotientPullbackRepresentation J π.1,
        quotientPullback_irreducible J π⟩ := by
  rfl

/-- For a point p of the quotient dual, [a chosen representative of its pulled-back class
is unitarily equivalent to the pullback of a chosen representative of p](goal). -/
lemma quotientDualPullback_out_unitaryEquivalent {B : Type u}
    [NonUnitalCStarAlgebra B] (J : ClosedStarIdeal B)
    (p : AlgebraDual.{u, u} (ClosedStarIdeal.CStarQuotient J)) :
    (Quotient.out (quotientDualPullback J p)).1.UnitaryEquivalent
      (quotientPullbackRepresentation J (Quotient.out p).1) := by
  have hMap : quotientDualPullback J p =
      Quotient.mk _ ⟨quotientPullbackRepresentation J (Quotient.out p).1,
        quotientPullback_irreducible J (Quotient.out p)⟩ := by
    calc
      quotientDualPullback J p =
          quotientDualPullback J (Quotient.mk _ (Quotient.out p)) :=
        congrArg (quotientDualPullback J) (Quotient.out_eq p).symm
      _ = _ := quotientDualPullback_mk J (Quotient.out p)
  exact Quotient.exact (by
    calc
      Quotient.mk _ (Quotient.out (quotientDualPullback J p)) =
          quotientDualPullback J p := Quotient.out_eq _
      _ = _ := hMap)

/-- For an algebra element b, [the inverse image under quotient dual pullback of the classes
that do not annihilate b is exactly the quotient classes that do not annihilate the image of
b](goal). -/
lemma quotientDualPullback_preimage_kernelOpen {B : Type u}
    [NonUnitalCStarAlgebra B] (J : ClosedStarIdeal B) (b : B) :
    quotientDualPullback J ⁻¹' kernelOpen b =
      kernelOpen (ClosedStarIdeal.quotientMap J b) := by
  ext p
  simp only [Set.mem_preimage, kernelOpen, Set.mem_ofPred_eq]
  have hKout (q : AlgebraDual.{u, u} B) :
      algebraKernel q = (Quotient.out q).1.kernel :=
    (congrArg algebraKernel (Quotient.out_eq q)).symm
  have hKoutQ (q : AlgebraDual.{u, u} (ClosedStarIdeal.CStarQuotient J)) :
      algebraKernel q = (Quotient.out q).1.kernel :=
    (congrArg algebraKernel (Quotient.out_eq q)).symm
  have hMap : quotientDualPullback J p =
      Quotient.mk _ ⟨quotientPullbackRepresentation J (Quotient.out p).1,
        quotientPullback_irreducible J (Quotient.out p)⟩ := by
    calc
      quotientDualPullback J p =
          quotientDualPullback J (Quotient.mk _ (Quotient.out p)) :=
        congrArg (quotientDualPullback J) (Quotient.out_eq p).symm
      _ = _ := quotientDualPullback_mk J (Quotient.out p)
  have hOut : (Quotient.out (quotientDualPullback J p)).1.UnitaryEquivalent
      (quotientPullbackRepresentation J (Quotient.out p).1) :=
    Quotient.exact (by
      calc
        Quotient.mk _ (Quotient.out (quotientDualPullback J p)) =
            quotientDualPullback J p := Quotient.out_eq _
        _ = _ := hMap)
  have hK : algebraKernel (quotientDualPullback J p) =
      (quotientPullbackRepresentation J (Quotient.out p).1).kernel := by
    calc
      algebraKernel (quotientDualPullback J p) =
          (Quotient.out (quotientDualPullback J p)).1.kernel := hKout _
      _ = (quotientPullbackRepresentation J (Quotient.out p).1).kernel :=
        HilbertRepresentation.kernel_eq_of_unitaryEquivalent hOut
  rw [hK, hKoutQ p]
  change ((Quotient.out p).1.ρ.comp (ClosedStarIdeal.quotientMap J)) b ≠ 0 ↔
    (Quotient.out p).1.ρ (ClosedStarIdeal.quotientMap J b) ≠ 0
  rfl

/-- If [two quotient representations have unitarily equivalent pullbacks](hyp:h),
[the quotient representations themselves are unitarily equivalent](goal). -/
lemma quotientPullback_reflect_unitaryEquivalent {B : Type u}
    [NonUnitalCStarAlgebra B] (J : ClosedStarIdeal B)
    {π σ : HilbertRepresentation.{u, u} (ClosedStarIdeal.CStarQuotient J)}
    (h : (quotientPullbackRepresentation J π).UnitaryEquivalent
      (quotientPullbackRepresentation J σ)) : π.UnitaryEquivalent σ := by
  rcases h with ⟨U, hU⟩
  refine ⟨U, ?_⟩
  intro q ξ
  obtain ⟨b, hb⟩ := ClosedStarIdeal.quotientMap_surjective J q
  have h' := hU b ξ
  change U (π.ρ (ClosedStarIdeal.quotientMap J b) ξ) =
    σ.ρ (ClosedStarIdeal.quotientMap J b) (U ξ) at h'
  rw [hb] at h'
  exact h'

/-- For [a closed self-adjoint ideal J](hyp:J), its [closed dual hull](goal) is the set of
irreducible representation classes whose kernels contain J. -/
def quotientDualClosedHull {B : Type u} [NonUnitalCStarAlgebra B]
    (J : ClosedStarIdeal B) : Set (AlgebraDual.{u, u} B) :=
  {r | (J.ideal : Set B) ⊆ algebraKernel r}

/-- For a unitary-dual point q, [its algebra kernel equals the kernel of a chosen representative
of its representation class](goal). -/
lemma algebraKernel_eq_out_kernel {B : Type u} [NonUnitalCStarAlgebra B]
    (q : AlgebraDual.{u, u} B) : algebraKernel q = (Quotient.out q).1.kernel :=
  (congrArg algebraKernel (Quotient.out_eq q)).symm

/-- For [a closed self-adjoint ideal J](hyp:J), the [quotient dual homeomorphism](goal)
identifies the irreducible dual of the quotient by J with the classes of irreducible
representations of the original algebra that annihilate J, using pullback as the forward map. -/
noncomputable def quotientDualClosedHullHomeomorph {B : Type u}
    [NonUnitalCStarAlgebra B] (J : ClosedStarIdeal B) :
    AlgebraDual.{u, u} (ClosedStarIdeal.CStarQuotient J) ≃ₜ
      {r : AlgebraDual.{u, u} B // r ∈ quotientDualClosedHull J} := by
  classical
  let f : AlgebraDual.{u, u} (ClosedStarIdeal.CStarQuotient J) → AlgebraDual.{u, u} B :=
    quotientDualPullback J
  have hfHull (p : AlgebraDual.{u, u} (ClosedStarIdeal.CStarQuotient J)) :
      f p ∈ quotientDualClosedHull J := by
    intro b hb
    have hzero : ClosedStarIdeal.quotientMap J b = 0 := by
      have hb' : b ∈ (J.ideal : Set B) := hb
      rw [← ClosedStarIdeal.quotientMap_ker J] at hb'
      simpa only [Set.mem_setOf_eq] using hb'
    have hker : ClosedStarIdeal.quotientMap J b ∈ algebraKernel p := by
      rw [algebraKernel_eq_out_kernel p, hzero]
      change (Quotient.out p).1.ρ 0 = 0
      simp
    have hpre := quotientDualPullback_preimage_kernelOpen J b
    have hpreMem : f p ∈ kernelOpen b ↔ p ∈ kernelOpen (ClosedStarIdeal.quotientMap J b) := by
      rw [← hpre]
      change quotientDualPullback J p ∈ kernelOpen b ↔
        quotientDualPullback J p ∈ kernelOpen b
      exact Iff.rfl
    have hpnot : p ∉ kernelOpen (ClosedStarIdeal.quotientMap J b) := by
      change ¬ (ClosedStarIdeal.quotientMap J b ∉ algebraKernel p)
      exact not_not.mpr hker
    have hfnot : f p ∉ kernelOpen b := fun h ↦ hpnot (hpreMem.mp h)
    have hnotnot : ¬¬ b ∈ algebraKernel (f p) := by
      simpa only [kernelOpen, Set.mem_ofPred_eq] using hfnot
    exact not_not.mp hnotnot
  let F : AlgebraDual.{u, u} (ClosedStarIdeal.CStarQuotient J) →
      {r : AlgebraDual.{u, u} B // r ∈ quotientDualClosedHull J} :=
    fun p ↦ ⟨f p, hfHull p⟩
  let πof (r : {r : AlgebraDual.{u, u} B // r ∈ quotientDualClosedHull J}) :=
    Quotient.out r.1
  have hkill (r : {r : AlgebraDual.{u, u} B // r ∈ quotientDualClosedHull J}) :
      ∀ b : B, b ∈ J.ideal → b ∈ (πof r).1.kernel := by
    have hkernel : algebraKernel r.1 = (πof r).1.kernel :=
      algebraKernel_eq_out_kernel r.1
    intro b hb
    have h := r.2 hb
    rw [hkernel] at h
    exact h
  let τof (r : {r : AlgebraDual.{u, u} B // r ∈ quotientDualClosedHull J}) :=
    Classical.choose (quotientFactor_irreducible J (πof r) (hkill r))
  let g : {r : AlgebraDual.{u, u} B // r ∈ quotientDualClosedHull J} →
      AlgebraDual.{u, u} (ClosedStarIdeal.CStarQuotient J) :=
    fun r ↦ Quotient.mk _ (τof r)
  have hfactor (r : {r : AlgebraDual.{u, u} B // r ∈ quotientDualClosedHull J}) :
      (quotientPullbackRepresentation J (τof r).1).UnitaryEquivalent (πof r).1 :=
    Classical.choose_spec (quotientFactor_irreducible J (πof r) (hkill r))
  have hright (r : {r : AlgebraDual.{u, u} B // r ∈ quotientDualClosedHull J}) :
      F (g r) = r := by
    apply Subtype.ext
    change quotientDualPullback J (Quotient.mk _ (τof r)) = r.1
    rw [quotientDualPullback_mk]
    have hA : Quotient.mk (irreducibleRepresentationSetoid B)
          (⟨quotientPullbackRepresentation J (τof r).1,
            quotientPullback_irreducible J (τof r)⟩ :
              IrreducibleHilbertRepresentation.{u, u} B) =
        Quotient.mk (irreducibleRepresentationSetoid B) (πof r) := by
      apply Quotient.sound
      exact hfactor r
    have hB : Quotient.mk (irreducibleRepresentationSetoid B) (πof r) = r.1 := by
      change Quotient.mk (irreducibleRepresentationSetoid B) (Quotient.out r.1) = r.1
      exact Quotient.out_eq r.1
    exact hA.trans hB
  have hleft (p : AlgebraDual.{u, u} (ClosedStarIdeal.CStarQuotient J)) :
      g (F p) = p := by
    change Quotient.mk _ (τof (F p)) = p
    have hOut := quotientDualPullback_out_unitaryEquivalent J p
    have hboth := HilbertRepresentation.unitaryEquivalent_trans
      (hfactor (F p)) hOut
    have hsource := quotientPullback_reflect_unitaryEquivalent J hboth
    calc
      Quotient.mk _ (τof (F p)) = Quotient.mk _ (Quotient.out p) :=
        Quotient.sound hsource
      _ = p := Quotient.out_eq p
  let e : Equiv (AlgebraDual.{u, u} (ClosedStarIdeal.CStarQuotient J))
      {r : AlgebraDual.{u, u} B // r ∈ quotientDualClosedHull J} :=
    ⟨F, g, hleft, hright⟩
  have hFcont : Continuous F := by
    have hcont : Continuous f := by
      rw [continuous_generateFrom_iff]
      rintro U ⟨b, rfl⟩
      rw [quotientDualPullback_preimage_kernelOpen J b]
      exact TopologicalSpace.isOpen_generateFrom_of_mem
        ⟨ClosedStarIdeal.quotientMap J b, rfl⟩
    exact hcont.subtype_mk hfHull
  have hgcont : Continuous g := by
    rw [continuous_generateFrom_iff]
    rintro U ⟨q, rfl⟩
    obtain ⟨b, hb⟩ := ClosedStarIdeal.quotientMap_surjective J q
    rw [← hb]
    have hpre : f ⁻¹' kernelOpen b =
        kernelOpen (ClosedStarIdeal.quotientMap J b) :=
      quotientDualPullback_preimage_kernelOpen J b
    have hEq : g ⁻¹' kernelOpen (ClosedStarIdeal.quotientMap J b) =
        Subtype.val ⁻¹' kernelOpen b := by
      ext r
      have hr : f (g r) = r.1 := congrArg Subtype.val (hright r)
      rw [← hpre]
      simp only [Set.mem_preimage]
      rw [hr]
    rw [hEq]
    have hbOpen : IsOpen (kernelOpen (A := B) b) :=
      TopologicalSpace.isOpen_generateFrom_of_mem
        (show kernelOpen (A := B) b ∈ Set.range (kernelOpen (A := B)) from ⟨b, rfl⟩)
    exact hbOpen.preimage continuous_subtype_val
  exact Homeomorph.mk e hFcont hgcont

/-- For [a complex C-star algebra A](hyp:A), [a positive local section s](hyp:s),
[a closed ideal J of its local section subalgebra](hyp:J), and [a homeomorphism e from the
quotient dual onto the indicated weight derivative](hyp:e), the
[section quotient identification condition](goal) requires [each quotient representation's
dimension to equal the positive-element weight at its image under e](step:1) and
[every irreducible quotient representation to correspond by hereditary restriction to the
original-algebra representation selected by e](step:2). -/
def IsSectionQuotientIdentification (A : Type u) [NonUnitalCStarAlgebra A]
    {t : AlgebraDual.{u, u} A} (s : PositiveLocalSection A t)
    (J : ClosedStarIdeal (localSectionSubalgebra A s))
    (e : AlgebraDual.{u, u} (ClosedStarIdeal.CStarQuotient J) ≃ₜ
      {x : s.U // x ∈ weightDerivative s.weight (pointOrder s.weight ⟨t, s.data.2.2.1⟩)}) : Prop :=
  (∀ q : AlgebraDual.{u, u} (ClosedStarIdeal.CStarQuotient J),
    algebraDimension (ClosedStarIdeal.CStarQuotient J) q =
      positiveElementWeight A s.algebra_domain s.element s.data.1.2.2 (e q).1.1) ∧
  ∀ π : IrreducibleHilbertRepresentation.{u, u} (ClosedStarIdeal.CStarQuotient J),
    HereditaryRestrictionCorresponds A (localSectionSubalgebra A s)
      (Quotient.out (e (Quotient.mk _ π)).1.1).1 (quotientPullbackRepresentation J π.1)

open scoped CStarAlgebra in
/-- J. M. G. Fell (1961), The structure of algebras of operator fields, Theorem 3.2,
printed p. 249 (published-scan PDF p. 17);
handle cite:fell-1961-theorem-3-2, DOI 10.1007/BF02545788. The host establishes the quotient
dual identification and its local homogeneity. On an open set W of constant positive finite
representation dimension n, the supported ideal is locally a trivial matrix algebra.
No positive lift, dimension/weight identity, or rank estimate is borrowed. This is the paper's
cited local corollary of the global bundle statement, not a verbatim restatement of Theorem 3.2;
the exact leaf is `lem:fell-homogeneous-local-form` at processed.tex:435. -/
-- @node: lem:fell-homogeneous-local-form
theorem fellHomogeneousLocalFormStatement :
  ∀ (A : Type u) [NonUnitalCStarAlgebra A], IsSeparableTypeIAlgebra A →
    ∀ (t : AlgebraDual.{u, u} A) (s : PositiveLocalSection A t)
      (J : ClosedStarIdeal (localSectionSubalgebra A s)) -- @realizes J(closed ideal of B)
      (n : ℕ), 0 < n → -- @realizes n(positive finite homogeneous representation dimension)
    ∀ (q : AlgebraDual.{u, u} (ClosedStarIdeal.CStarQuotient J))
      (W : Set (AlgebraDual.{u, u} (ClosedStarIdeal.CStarQuotient J))),
    IsOpen W → q ∈ W →
    (∀ r ∈ W, algebraDimension (ClosedStarIdeal.CStarQuotient J) r = (n : ℕ∞)) →
    ∃ (V : Set (AlgebraDual.{u, u} (ClosedStarIdeal.CStarQuotient J)))
      (K : ClosedStarIdeal (ClosedStarIdeal.CStarQuotient J)), -- @realizes K(closed ideal of B/J)
      IsOpen V ∧ q ∈ V ∧ V ⊆ W ∧ -- @realizes V(open neighborhood within the homogeneous set)
      V = {r | ¬ (K.ideal : Set _) ⊆ algebraKernel r} ∧ -- @realizes K(ideal supported on V)
      Nonempty (idealAsSubalgebra K ≃⋆ₐ[ℂ] C₀(V, CStarMatrix (Fin n) (Fin n) ℂ)) := by
  intro A _ hA t s J n hn q W hW hq hdim
  have : TopologicalSpace.SeparableSpace A := hA.1
  have : SecondCountableTopology A := UniformSpace.secondCountable_of_separable A
  have h1 : TopologicalSpace.SeparableSpace (ClosedStarIdeal.CStarQuotient J) :=
    (ClosedStarIdeal.quotientMap_surjective J).denseRange.separableSpace
      (map_continuous (ClosedStarIdeal.quotientMap J))
  exact exists_locallyTrivial_ideal h1 hn hW hq hdim


end Papers.PedersenFellMooreRanks
