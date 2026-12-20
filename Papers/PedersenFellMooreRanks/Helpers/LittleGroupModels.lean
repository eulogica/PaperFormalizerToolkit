module
public import Papers.PedersenFellMooreRanks.Helpers.FiniteIndexFrobenius

/-!
# The finite little-group induction model

The actual covariant lp carrier is identified with algebraic coinduction from B semidirect H.
The character twist, inverse carrier maps, finite index, and translation action are proved locally.
-/

@[expose] public section
namespace Papers.PedersenFellMooreRanks
open Set
universe u
variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F) (x : SemidirectCharacters B F φ) (H : Subgroup F)
  (σ : GroupUnitaryRepresentation H)

/-- For [an abelian group B](hyp:B), [a finite group F](hyp:F),
[a continuous action of F on B](hyp:φ), and [a subgroup H of F](hyp:H),
the [preimage subgroup](goal) consists of semidirect-product elements whose F component lies in H. -/
def littleGroupPreimage : Subgroup (SemidirectGroup B F φ) :=
  H.comap (SemidirectProduct.rightHom (φ := φ.1))

/-- If [H is contained in the stabilizer of the character x](hyp:hH), then for
[any element h of H](hyp:h) and any element z of B,
[applying h to z leaves the value of x unchanged](goal). -/
lemma littleGroupCharacter_invariant
    (hH : H ≤ semidirectStabilizer B F φ x) (h : H) (z : B) :
    x (φ.1 h.1 z) = x z := by
  have hfix : h.1⁻¹ • x = x := hH (H.inv_mem h.2)
  have heval := congrArg (fun y : SemidirectCharacters B F φ ↦ y z) hfix
  change (dualAction B F φ h.1⁻¹ x) z = x z at heval
  have hs := Classical.choose_spec (dualAction_exists B F φ) h.1⁻¹ x z
  have hs' : (dualAction B F φ h.1⁻¹ x) z = x (φ.1 h.1 z) := by
    exact hs.trans (congrArg (fun f : F ↦ x (φ.1 f z)) (inv_inv h.1))
  exact hs'.symm.trans heval

/-- For [an abelian group B](hyp:B), [a finite group F](hyp:F),
[a continuous action of F on B](hyp:φ), [a character x of B](hyp:x),
[a subgroup H of F](hyp:H), and [a unitary representation σ of H](hyp:σ),
with [H fixing x](hyp:hH), the [extended representation on B semidirect H](goal)
acts by multiplying the action of σ by the scalar value of x on the B component. -/
noncomputable def littleGroupAlgebraicExtension
    (hH : H ≤ semidirectStabilizer B F φ x) :
    Representation ℂ (littleGroupPreimage B F φ H) σ.H where
  toFun g := (x g.1.left : ℂ) • (σ.op ⟨g.1.right, g.2⟩).toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro ξ
    change (x (1 : B) : ℂ) • σ.op 1 ξ = ξ
    have hc : (x (1 : B) : ℂ) = 1 := congrArg (fun z : Circle ↦ (z : ℂ))
      (map_one (show PontryaginDual B from x))
    rw [hc, one_smul, σ.map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro ξ
    have hχ : (x (g.1.left * φ.1 g.1.right h.1.left) : ℂ) =
        (x g.1.left : ℂ) * (x h.1.left : ℂ) := by
      let χ : PontryaginDual B := x
      change (χ (g.1.left * φ.1 g.1.right h.1.left) : ℂ) = _
      rw [map_mul]
      exact congrArg (fun z : Circle ↦ (z : ℂ))
        (congrArg (fun z : Circle ↦ χ g.1.left * z)
          (littleGroupCharacter_invariant B F φ x H hH ⟨g.1.right, g.2⟩ h.1.left))
    change (x (g.1.left * φ.1 g.1.right h.1.left) : ℂ) •
      σ.op (⟨g.1.right, g.2⟩ * ⟨h.1.right, h.2⟩) ξ =
      (x g.1.left : ℂ) • σ.op ⟨g.1.right, g.2⟩
        ((x h.1.left : ℂ) • σ.op ⟨h.1.right, h.2⟩ ξ)
    rw [hχ, σ.map_mul]
    change ((x g.1.left : ℂ) * (x h.1.left : ℂ)) •
      σ.op ⟨g.1.right, g.2⟩ (σ.op ⟨h.1.right, h.2⟩ ξ) = _
    rw [map_smul, mul_smul]



/-- For [an abelian group B](hyp:B), [a finite group F](hyp:F),
[a continuous action of F on B](hyp:φ), [a character x of B](hyp:x),
[a subgroup H of F](hyp:H), and [a unitary representation σ of H](hyp:σ),
with [H fixing x](hyp:hH), the [linear map from covariant functions to algebraic
coinduction](goal) evaluates a function at the inverse F component and multiplies it
by x evaluated at the B component. -/
noncomputable def littleGroupToAlgebraicCoind
    (hH : H ≤ semidirectStabilizer B F φ x) :
    inducedCovariantSpace F H σ →ₗ[ℂ]
      Representation.coindV (littleGroupPreimage B F φ H).subtype
        (littleGroupAlgebraicExtension B F φ x H σ hH) where
  toFun ξ := ⟨fun g ↦ (x g.left : ℂ) • ξ.1 g.right⁻¹, by
    intro p g
    have hχ : (x (p.1.left * φ.1 p.1.right g.left) : ℂ) =
        (x p.1.left : ℂ) * (x g.left : ℂ) := by
      let χ : PontryaginDual B := x
      change (χ (p.1.left * φ.1 p.1.right g.left) : ℂ) = _
      rw [map_mul]
      exact congrArg (fun z : Circle ↦ (z : ℂ))
        (congrArg (fun z : Circle ↦ χ p.1.left * z)
          (littleGroupCharacter_invariant B F φ x H hH ⟨p.1.right, p.2⟩ g.left))
    have hξ := (mem_inducedCovariantSpace_iff F H σ ξ.1).mp ξ.2 g.right⁻¹
      (⟨p.1.right⁻¹, H.inv_mem p.2⟩ : H)
    have hξ' : ξ.1 (g.right⁻¹ * p.1.right⁻¹) =
        σ.op ⟨p.1.right, p.2⟩ (ξ.1 g.right⁻¹) := by
      have hi : ((⟨p.1.right⁻¹, H.inv_mem p.2⟩ : H)⁻¹) = ⟨p.1.right, p.2⟩ :=
        Subtype.ext (inv_inv p.1.right)
      exact hξ.trans (congrArg (fun h : H ↦ σ.op h (ξ.1 g.right⁻¹)) hi)
    change (x (p.1.left * φ.1 p.1.right g.left) : ℂ) •
      ξ.1 ((p.1.right * g.right)⁻¹) =
      (x p.1.left : ℂ) • σ.op ⟨p.1.right, p.2⟩ ((x g.left : ℂ) • ξ.1 g.right⁻¹)
    rw [mul_inv_rev, hξ', hχ, map_smul, mul_smul]⟩
  map_add' ξ η := by
    apply Subtype.ext
    funext g
    exact smul_add _ _ _
  map_smul' c ξ := by
    apply Subtype.ext
    funext g
    exact smul_comm _ _ _

/-- For [an abelian group B](hyp:B), [a finite group F](hyp:F),
[a continuous action of F on B](hyp:φ), [a character x of B](hyp:x),
[a subgroup H of F](hyp:H), and [a unitary representation σ of H](hyp:σ),
with [H fixing x](hyp:hH), the [linear map from algebraic coinduction to covariant
functions](goal) evaluates a coinduced function at the embedded inverse of each element of F. -/
noncomputable def algebraicCoindToLittleGroup
    (hH : H ≤ semidirectStabilizer B F φ x) :
    Representation.coindV (littleGroupPreimage B F φ H).subtype
        (littleGroupAlgebraicExtension B F φ x H σ hH) →ₗ[ℂ]
      inducedCovariantSpace F H σ where
  toFun v := ⟨⟨fun a ↦ v.1 (SemidirectProduct.inr a⁻¹), Memℓp.all _⟩,
    (mem_inducedCovariantSpace_iff F H σ _).mpr (by
      intro a h
      let p : littleGroupPreimage B F φ H :=
        ⟨SemidirectProduct.inr h.1⁻¹, H.inv_mem h.2⟩
      have hv := v.2 p (SemidirectProduct.inr a⁻¹)
      change v.1 (SemidirectProduct.inr h.1⁻¹ * SemidirectProduct.inr a⁻¹) =
        (x (1 : B) : ℂ) • σ.op h⁻¹ (v.1 (SemidirectProduct.inr a⁻¹)) at hv
      have hc : (x (1 : B) : ℂ) = 1 := congrArg (fun z : Circle ↦ (z : ℂ))
        (map_one (show PontryaginDual B from x))
      change v.1 (SemidirectProduct.inr (a * h.1)⁻¹) = _
      rw [mul_inv_rev, map_mul]
      exact hv.trans (by rw [hc, one_smul]))⟩
  map_add' v w := by
    apply Subtype.ext
    apply lp.ext
    funext a
    rfl
  map_smul' c v := by
    apply Subtype.ext
    apply lp.ext
    funext a
    rfl




/-- For [an abelian group B](hyp:B), [a finite group F](hyp:F),
[a continuous action of F on B](hyp:φ), [a character x of B](hyp:x),
[a subgroup H of F](hyp:H), and [a unitary representation σ of H](hyp:σ),
with [H fixing x](hyp:hH), the [linear equivalence between the covariant induction
space and algebraic coinduction](goal) uses character-weighted evaluation and its inverse. -/
noncomputable def littleGroupCoindLinearEquiv
    (hH : H ≤ semidirectStabilizer B F φ x) :
    inducedCovariantSpace F H σ ≃ₗ[ℂ]
      Representation.coindV (littleGroupPreimage B F φ H).subtype
        (littleGroupAlgebraicExtension B F φ x H σ hH) :=
  LinearEquiv.ofLinearMap (littleGroupToAlgebraicCoind B F φ x H σ hH)
    (algebraicCoindToLittleGroup B F φ x H σ hH)
    (by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      funext g
      have hv := v.2
        (⟨SemidirectProduct.inl g.left,
          show (SemidirectProduct.inl g.left : SemidirectGroup B F φ).right ∈ H from H.one_mem⟩ :
          littleGroupPreimage B F φ H)
        (SemidirectProduct.inr g.right)
      change v.1 (SemidirectProduct.inl g.left * SemidirectProduct.inr g.right) =
        (x g.left : ℂ) • σ.op 1 (v.1 (SemidirectProduct.inr g.right)) at hv
      have hg : (SemidirectProduct.inl g.left : SemidirectGroup B F φ) *
          SemidirectProduct.inr g.right = g := SemidirectProduct.inl_left_mul_inr_right g
      have hOne : σ.op 1 (v.1 (SemidirectProduct.inr g.right)) =
          v.1 (SemidirectProduct.inr g.right) := by rw [σ.map_one]; rfl
      have hv' := (congrArg v.1 hg).symm.trans
        (hv.trans (congrArg (fun z : σ.H ↦ (x g.left : ℂ) • z) hOne))
      change (x g.left : ℂ) • v.1 (SemidirectProduct.inr g.right⁻¹⁻¹) = v.1 g
      exact (congrArg (fun a : F ↦ (x g.left : ℂ) • v.1 (SemidirectProduct.inr a))
        (inv_inv g.right)).trans hv'.symm)
    (by
      apply LinearMap.ext
      intro ξ
      apply Subtype.ext
      apply lp.ext
      funext a
      have hc : (x (1 : B) : ℂ) = 1 := congrArg (fun z : Circle ↦ (z : ℂ))
        (map_one (show PontryaginDual B from x))
      change (x (1 : B) : ℂ) • ξ.1 a⁻¹⁻¹ = ξ.1 a
      rw [hc, one_smul, inv_inv])




/-- [The preimage of H in the semidirect product has finite index](goal). -/
lemma littleGroupPreimage_finiteIndex : (littleGroupPreimage B F φ H).FiniteIndex := by
  let q : SemidirectGroup B F φ →* F := SemidirectProduct.rightHom (φ := φ.1)
  let : q.ker.FiniteIndex := inferInstance
  apply Subgroup.finiteIndex_of_le (H := q.ker)
  intro g hg
  change q g ∈ H
  have hg' : q g = 1 := hg
  rw [hg']
  exact H.one_mem

/-- For [an abelian group B](hyp:B), [a finite group F](hyp:F),
[a continuous action of F on B](hyp:φ), [a character x of B](hyp:x),
[a subgroup H of F](hyp:H), and [a unitary representation σ of H](hyp:σ),
with [H fixing x](hyp:hH), the [representation equivalence from little-group induction
to algebraic coinduction](goal) identifies their vector spaces and intertwines the group actions. -/
noncomputable def littleGroupCoindEquiv
    (hH : H ≤ semidirectStabilizer B F φ x) :
    (unitaryToCont (littleGroupInduction B F φ x H σ hH)).toRepresentation.Equiv
      (Representation.coind (littleGroupPreimage B F φ H).subtype
        (littleGroupAlgebraicExtension B F φ x H σ hH)) where
  __ := littleGroupCoindLinearEquiv B F φ x H σ hH
  isIntertwining' g := by
    apply LinearMap.ext
    intro ξ
    apply Subtype.ext
    funext q
    have hR := (Classical.choose_spec (littleGroupAction_exists B F φ x H σ hH)).2.2
      g ξ q.right⁻¹
    change (x q.left : ℂ) •
      ((Classical.choose (littleGroupAction_exists B F φ x H σ hH) g ξ).1 q.right⁻¹) =
      (x (q.left * φ.1 q.right g.left) : ℂ) • ξ.1 (q.right * g.right)⁻¹
    calc
      _ = (x q.left : ℂ) •
          ((x (φ.1 q.right⁻¹⁻¹ g.left) : ℂ) • ξ.1 (g.right⁻¹ * q.right⁻¹)) :=
        congrArg (fun z : σ.H ↦ (x q.left : ℂ) • z) hR
      _ = (x q.left : ℂ) •
          ((x (φ.1 q.right g.left) : ℂ) • ξ.1 (g.right⁻¹ * q.right⁻¹)) :=
        congrArg (fun a : F ↦ (x q.left : ℂ) •
          ((x (φ.1 a g.left) : ℂ) • ξ.1 (g.right⁻¹ * q.right⁻¹))) (inv_inv q.right)
      _ = _ := by
        have hχ : (x (q.left * φ.1 q.right g.left) : ℂ) =
            (x q.left : ℂ) * (x (φ.1 q.right g.left) : ℂ) :=
          congrArg (fun z : Circle ↦ (z : ℂ))
            (map_mul (show PontryaginDual B from x) q.left (φ.1 q.right g.left))
        rw [hχ, mul_smul, mul_inv_rev]




end Papers.PedersenFellMooreRanks


