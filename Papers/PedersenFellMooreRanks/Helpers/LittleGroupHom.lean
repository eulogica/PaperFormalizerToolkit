module
public import Papers.PedersenFellMooreRanks.Helpers.LittleGroupModels
public import Papers.PedersenFellMooreRanks.Helpers.UnitaryIntertwiners

/-!
# The little-group intertwiner equivalence

Character separation forces off-stabilizer coordinates to vanish. Identity evaluation and
zero-extension reconstruction are inverse. Finite-index Frobenius reciprocity and the exact
induction model then identify the actual algebraic intertwining spaces.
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


private lemma character_separates_off_stabilizer (a : F)
    (ha : a ∉ semidirectStabilizer B F φ x) :
    ∃ b : B, x (φ.1 a b) ≠ x b := by
  by_contra hnone
  have hall : ∀ b : B, x (φ.1 a b) = x b := by
    simpa only [not_exists, not_not] using hnone
  have hfix : a⁻¹ ∈ semidirectStabilizer B F φ x := by
    change a⁻¹ • x = x
    change dualAction B F φ a⁻¹ x = x
    apply PontryaginDual.ext
    intro b
    exact (Classical.choose_spec (dualAction_exists B F φ) a⁻¹ x b).trans
      ((congrArg (fun f : F ↦ x (φ.1 f b)) (inv_inv a)).trans (hall b))
  have hinv := (semidirectStabilizer B F φ x).inv_mem hfix
  exact ha ((inv_inv a) ▸ hinv)

/-- For [an abelian topological group](hyp:B), [a finite group](hyp:F), [a continuous
action](hyp:φ), [a character](hyp:x), [a subgroup of the finite group](hyp:H), and
[a unitary representation of that subgroup](hyp:σ), assuming [the subgroup fixes the
character](hyp:hH), [the algebraically coinduced representation](goal) extends the subgroup
representation by the character and coinduces it to the semidirect product. -/
noncomputable def littleGroupAlgebraicCoind
    (hH : H ≤ semidirectStabilizer B F φ x) :=
  Representation.coind (littleGroupPreimage B F φ H).subtype
    (littleGroupAlgebraicExtension B F φ x H σ hH)

/-- If [the subgroup fixes the character](hyp:hH), then for [a unitary stabilizer
representation](hyp:ρ), [an intertwiner from the character-extended subgroup representation
to the restricted coinduced stabilizer representation](hyp:T), [a vector in the source
space](hyp:ξ), and [a finite-group element](hyp:a) [outside the stabilizer](hyp:ha),
[the image function vanishes at that element embedded in the semidirect product](goal). -/
lemma littleGroupRestrictedIntertwiner_vanishes
    (hH : H ≤ semidirectStabilizer B F φ x)
    (ρ : GroupUnitaryRepresentation (semidirectStabilizer B F φ x))
    (T : (littleGroupAlgebraicExtension B F φ x H σ hH).IntertwiningMap
      ((littleGroupAlgebraicCoind B F φ x (semidirectStabilizer B F φ x) ρ le_rfl).comp
        (littleGroupPreimage B F φ H).subtype))
    (ξ : σ.H) (a : F) (ha : a ∉ semidirectStabilizer B F φ x) :
    (T ξ).1 (SemidirectProduct.inr a) = 0 := by
  let K := semidirectStabilizer B F φ x
  let χ : PontryaginDual B := x
  obtain ⟨b, hb⟩ := character_separates_off_stabilizer B F φ x a ha
  have hcne : (χ (φ.1 a b) : ℂ) ≠ (χ b : ℂ) := by
    intro heq
    exact hb (Subtype.ext heq)
  let p : littleGroupPreimage B F φ H :=
    ⟨SemidirectProduct.inl b, H.one_mem⟩
  have ht := congrArg
    (fun v : Representation.coindV (littleGroupPreimage B F φ K).subtype
      (littleGroupAlgebraicExtension B F φ x K ρ le_rfl) ↦ v.1 (SemidirectProduct.inr a))
    (LinearMap.congr_fun (T.isIntertwining' p) ξ)
  change (T ((χ b : ℂ) • σ.op 1 ξ)).1 (SemidirectProduct.inr a) =
    (T ξ).1 (SemidirectProduct.inr a * SemidirectProduct.inl b) at ht
  have hσ : (χ b : ℂ) • σ.op 1 ξ = (χ b : ℂ) • ξ := by rw [σ.map_one]; rfl
  have ht' : (χ b : ℂ) • (T ξ).1 (SemidirectProduct.inr a) =
      (T ξ).1 (SemidirectProduct.inr a * SemidirectProduct.inl b) := by
    calc
      _ = (T ((χ b : ℂ) • ξ)).1 (SemidirectProduct.inr a) :=
        (congrArg (fun v ↦ v.1 (SemidirectProduct.inr a)) (T.map_smul (χ b : ℂ) ξ)).symm
      _ = _ := (congrArg (fun y : σ.H ↦ (T y).1 (SemidirectProduct.inr a)) hσ).symm.trans ht
  let p' : littleGroupPreimage B F φ K :=
    ⟨SemidirectProduct.inl (φ.1 a b), K.one_mem⟩
  have hv := (T ξ).2 p' (SemidirectProduct.inr a)
  change (T ξ).1 (SemidirectProduct.inl (φ.1 a b) * SemidirectProduct.inr a) =
    (χ (φ.1 a b) : ℂ) • ρ.op 1 ((T ξ).1 (SemidirectProduct.inr a)) at hv
  have hρ : ρ.op 1 ((T ξ).1 (SemidirectProduct.inr a)) =
      (T ξ).1 (SemidirectProduct.inr a) := by rw [ρ.map_one]; rfl
  have hprod : (SemidirectProduct.inr a : SemidirectGroup B F φ) * SemidirectProduct.inl b =
      SemidirectProduct.inl (φ.1 a b) * SemidirectProduct.inr a := by
    ext <;> simp
  have heq : (χ b : ℂ) • (T ξ).1 (SemidirectProduct.inr a) =
      (χ (φ.1 a b) : ℂ) • (T ξ).1 (SemidirectProduct.inr a) :=
    ht'.trans ((congrArg (T ξ).1 hprod).trans
      (hv.trans (congrArg (fun z : ρ.H ↦ (χ (φ.1 a b) : ℂ) • z) hρ)))
  have hz : ((χ b : ℂ) - (χ (φ.1 a b) : ℂ)) • (T ξ).1 (SemidirectProduct.inr a) = 0 := by
    rw [sub_smul, heq, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hcne.symm)



/-- For [an abelian topological group](hyp:B), [a finite group](hyp:F), [a continuous
action](hyp:φ), [a character](hyp:x), [a subgroup](hyp:H), [its unitary
representation](hyp:σ), [containment of the subgroup in the character stabilizer](hyp:hH),
and [a unitary stabilizer representation](hyp:ρ), [the restricted intertwiner space](goal)
consists of linear maps intertwining the character-extended subgroup representation with
the coinduced stabilizer representation restricted to the subgroup's preimage. -/
abbrev littleGroupRestrictedHom (hH : H ≤ semidirectStabilizer B F φ x)
    (ρ : GroupUnitaryRepresentation (semidirectStabilizer B F φ x)) :=
  (littleGroupAlgebraicExtension B F φ x H σ hH).IntertwiningMap
    ((littleGroupAlgebraicCoind B F φ x (semidirectStabilizer B F φ x) ρ le_rfl).comp
      (littleGroupPreimage B F φ H).subtype)

/-- For [an abelian topological group](hyp:B), [a finite group](hyp:F), [a continuous
action](hyp:φ), [a character](hyp:x), [a subgroup](hyp:H), [a unitary representation of
that subgroup](hyp:σ), [its containment in the character stabilizer](hyp:hH), and
[a unitary stabilizer representation](hyp:ρ), [the stabilizer intertwiner space](goal)
consists of complex linear maps commuting with the subgroup actions on the two spaces. -/
abbrev littleGroupStabilizerHom (hH : H ≤ semidirectStabilizer B F φ x)
    (ρ : GroupUnitaryRepresentation (semidirectStabilizer B F φ x)) :=
  (unitaryToCont σ).toRepresentation.IntertwiningMap
    ((unitaryToCont ρ).toRepresentation.comp (Subgroup.inclusion hH))

/-- For [an abelian topological group](hyp:B), [a finite group](hyp:F), [a continuous
action](hyp:φ), [a character](hyp:x), [a subgroup](hyp:H), [its unitary
representation](hyp:σ), [containment in the character stabilizer](hyp:hH), and [a unitary
stabilizer representation](hyp:ρ), [identity evaluation is a complex linear map from
restricted coinduced intertwiners to subgroup intertwiners](goal), obtained by evaluating
each image function at the identity of the semidirect product. -/
noncomputable def littleGroupRestrictedHomEval
    (hH : H ≤ semidirectStabilizer B F φ x)
    (ρ : GroupUnitaryRepresentation (semidirectStabilizer B F φ x)) :
    littleGroupRestrictedHom B F φ x H σ hH ρ →ₗ[ℂ]
      littleGroupStabilizerHom B F φ x H σ hH ρ where
  toFun T := {
    toLinearMap := {
      toFun ξ := (T ξ).1 (1 : SemidirectGroup B F φ)
      map_add' ξ η := congrArg (fun v ↦ v.1 (1 : SemidirectGroup B F φ)) (T.map_add ξ η)
      map_smul' c ξ := congrArg (fun v ↦ v.1 (1 : SemidirectGroup B F φ)) (T.map_smul c ξ) }
    isIntertwining' h := by
      apply LinearMap.ext
      intro ξ
      let K := semidirectStabilizer B F φ x
      let p : littleGroupPreimage B F φ H := ⟨(SemidirectProduct.inr h.1 : SemidirectGroup B F φ), h.2⟩
      let p' : littleGroupPreimage B F φ K := ⟨(SemidirectProduct.inr h.1 : SemidirectGroup B F φ), hH h.2⟩
      let hK : K := Subgroup.inclusion hH h
      have hc : (x (1 : B) : ℂ) = 1 := congrArg (fun z : Circle ↦ (z : ℂ))
        (map_one (show PontryaginDual B from x))
      have hσ : (x (1 : B) : ℂ) • σ.op h ξ = σ.op h ξ := by rw [hc, one_smul]
      have ht := congrArg
        (fun v : Representation.coindV (littleGroupPreimage B F φ K).subtype
          (littleGroupAlgebraicExtension B F φ x K ρ le_rfl) ↦ v.1 (1 : SemidirectGroup B F φ))
        (LinearMap.congr_fun (T.isIntertwining' p) ξ)
      change (T ((x (1 : B) : ℂ) • σ.op h ξ)).1 1 =
        (T ξ).1 (@Mul.mul (SemidirectGroup B F φ) inferInstance 1 (SemidirectProduct.inr h.1)) at ht
      have hv := (T ξ).2 p' (1 : SemidirectGroup B F φ)
      change (T ξ).1 (@Mul.mul (SemidirectGroup B F φ) inferInstance (SemidirectProduct.inr h.1) 1) =
        (x (1 : B) : ℂ) • ρ.op hK ((T ξ).1 1) at hv
      have hρ : (x (1 : B) : ℂ) • ρ.op hK ((T ξ).1 1) =
          ρ.op hK ((T ξ).1 1) := by rw [hc, one_smul]
      change (T (σ.op h ξ)).1 1 = ρ.op hK ((T ξ).1 1)
      exact ((congrArg (fun z : σ.H ↦ (T z).1 (1 : SemidirectGroup B F φ)) hσ).symm.trans ht).trans
        ((congrArg (T ξ).1 (one_mul ((SemidirectProduct.inr h.1 : SemidirectGroup B F φ)))).trans
          ((congrArg (T ξ).1 (mul_one ((SemidirectProduct.inr h.1 : SemidirectGroup B F φ)))).symm.trans (hv.trans hρ))) }
  map_add' T S := by ext ξ; rfl
  map_smul' c T := by ext ξ; rfl





/-- For [an abelian topological group](hyp:B), [a finite group](hyp:F), [a continuous
action](hyp:φ), [a character](hyp:x), [a subgroup](hyp:H), [its unitary
representation](hyp:σ), [containment in the character stabilizer](hyp:hH), [a unitary
stabilizer representation](hyp:ρ), [a subgroup intertwiner](hyp:S), [a source vector](hyp:ξ),
and [a semidirect-product element](hyp:g), [the lifted function value](goal) is
[the intertwiner's image acted on by the finite-group component and scaled by the character
of the abelian component when the finite-group component stabilizes the character](step:1),
and [zero otherwise](step:2). -/
noncomputable def littleGroupHomLiftValue
    (hH : H ≤ semidirectStabilizer B F φ x)
    (ρ : GroupUnitaryRepresentation (semidirectStabilizer B F φ x))
    (S : littleGroupStabilizerHom B F φ x H σ hH ρ) (ξ : σ.H)
    (g : SemidirectGroup B F φ) : ρ.H := by
  classical
  exact if hg : g.right ∈ semidirectStabilizer B F φ x then
    (x g.left : ℂ) • ρ.op ⟨g.right, hg⟩ (S ξ)
  else 0

/-- Assuming [the subgroup fixes the character](hyp:hH), take [a unitary stabilizer
representation](hyp:ρ), [a subgroup intertwiner](hyp:S), [a source vector](hyp:ξ),
[an element of the stabilizer's preimage in the semidirect product](hyp:p), and
[any semidirect-product element](hyp:g). Then [left multiplication of the argument by the
preimage element changes the lifted value by its character-extended stabilizer action](goal). -/
lemma littleGroupHomLiftValue_covariant
    (hH : H ≤ semidirectStabilizer B F φ x)
    (ρ : GroupUnitaryRepresentation (semidirectStabilizer B F φ x))
    (S : littleGroupStabilizerHom B F φ x H σ hH ρ) (ξ : σ.H)
    (p : littleGroupPreimage B F φ (semidirectStabilizer B F φ x))
    (g : SemidirectGroup B F φ) :
    littleGroupHomLiftValue B F φ x H σ hH ρ S ξ (p.1 * g) =
      littleGroupAlgebraicExtension B F φ x (semidirectStabilizer B F φ x) ρ le_rfl p
        (littleGroupHomLiftValue B F φ x H σ hH ρ S ξ g) := by
  classical
  let K := semidirectStabilizer B F φ x
  by_cases hg : g.right ∈ K
  · change g.right ∈ semidirectStabilizer B F φ x at hg
    have hpg : (p.1 * g).right ∈ semidirectStabilizer B F φ x := K.mul_mem p.2 hg
    simp only [littleGroupHomLiftValue, dif_pos hg, dif_pos hpg]
    have hχ : (x (p.1.left * φ.1 p.1.right g.left) : ℂ) =
        (x p.1.left : ℂ) * (x g.left : ℂ) := by
      let χ : PontryaginDual B := x
      change (χ (p.1.left * φ.1 p.1.right g.left) : ℂ) = _
      rw [map_mul]
      exact congrArg (fun z : Circle ↦ (z : ℂ))
        (congrArg (fun z : Circle ↦ χ p.1.left * z)
          (littleGroupCharacter_invariant B F φ x K le_rfl ⟨p.1.right, p.2⟩ g.left))
    change (x (p.1.left * φ.1 p.1.right g.left) : ℂ) •
      ρ.op (⟨p.1.right, p.2⟩ * ⟨g.right, hg⟩) (S ξ) =
      (x p.1.left : ℂ) • ρ.op ⟨p.1.right, p.2⟩
        ((x g.left : ℂ) • ρ.op ⟨g.right, hg⟩ (S ξ))
    rw [hχ, ρ.map_mul]
    change ((x p.1.left : ℂ) * (x g.left : ℂ)) •
      ρ.op ⟨p.1.right, p.2⟩ (ρ.op ⟨g.right, hg⟩ (S ξ)) = _
    rw [map_smul, mul_smul]
  · change g.right ∉ semidirectStabilizer B F φ x at hg
    have hpg : (p.1 * g).right ∉ semidirectStabilizer B F φ x :=
      fun hpg ↦ hg ((K.mul_mem_cancel_left p.2).mp hpg)
    simp only [littleGroupHomLiftValue, dif_neg hg, dif_neg hpg, map_zero]





/-- For [an abelian topological group](hyp:B), [a finite group](hyp:F), [a continuous
action](hyp:φ), [a character](hyp:x), [a subgroup](hyp:H), [its unitary
representation](hyp:σ), [containment in the character stabilizer](hyp:hH), [a unitary
stabilizer representation](hyp:ρ), and [a subgroup intertwiner](hyp:S), [the linear
lifting map](goal) sends each source vector to the covariant function obtained by applying
the intertwiner, extending by the character and stabilizer action, and setting all values
outside the stabilizer's preimage to zero. -/
noncomputable def littleGroupHomLiftLinear
    (hH : H ≤ semidirectStabilizer B F φ x)
    (ρ : GroupUnitaryRepresentation (semidirectStabilizer B F φ x))
    (S : littleGroupStabilizerHom B F φ x H σ hH ρ) :
    σ.H →ₗ[ℂ] Representation.coindV (littleGroupPreimage B F φ
      (semidirectStabilizer B F φ x)).subtype
      (littleGroupAlgebraicExtension B F φ x (semidirectStabilizer B F φ x) ρ le_rfl) where
  toFun ξ := ⟨littleGroupHomLiftValue B F φ x H σ hH ρ S ξ,
    littleGroupHomLiftValue_covariant B F φ x H σ hH ρ S ξ⟩
  map_add' ξ η := by
    apply Subtype.ext
    funext g
    change littleGroupHomLiftValue B F φ x H σ hH ρ S (ξ+η) g =
      littleGroupHomLiftValue B F φ x H σ hH ρ S ξ g +
        littleGroupHomLiftValue B F φ x H σ hH ρ S η g
    by_cases hg : g.right ∈ semidirectStabilizer B F φ x
    · simp only [littleGroupHomLiftValue, dif_pos hg, map_add, smul_add]
    · simp only [littleGroupHomLiftValue, dif_neg hg, zero_add]
  map_smul' c ξ := by
    apply Subtype.ext
    funext g
    change littleGroupHomLiftValue B F φ x H σ hH ρ S (c • ξ) g =
      c • littleGroupHomLiftValue B F φ x H σ hH ρ S ξ g
    by_cases hg : g.right ∈ semidirectStabilizer B F φ x
    · simp only [littleGroupHomLiftValue, dif_pos hg, map_smul]
      exact smul_comm _ _ _
    · simp only [littleGroupHomLiftValue, dif_neg hg, smul_zero]

/-- For [an abelian topological group](hyp:B), [a finite group](hyp:F), [a continuous
action](hyp:φ), [a character](hyp:x), [a subgroup](hyp:H), [its unitary
representation](hyp:σ), [containment in the character stabilizer](hyp:hH), and [a unitary
stabilizer representation](hyp:ρ), [the linear lifting operator on intertwiners](goal)
extends each subgroup intertwiner to a restricted coinduced intertwiner by the character
and stabilizer action, with zero values outside the stabilizer's preimage. -/
noncomputable def littleGroupRestrictedHomLift
    (hH : H ≤ semidirectStabilizer B F φ x)
    (ρ : GroupUnitaryRepresentation (semidirectStabilizer B F φ x)) :
    littleGroupStabilizerHom B F φ x H σ hH ρ →ₗ[ℂ]
      littleGroupRestrictedHom B F φ x H σ hH ρ where
  toFun S := {
    __ := littleGroupHomLiftLinear B F φ x H σ hH ρ S
    isIntertwining' p := by
      apply LinearMap.ext
      intro ξ
      apply Subtype.ext
      funext g
      change littleGroupHomLiftValue B F φ x H σ hH ρ S
        (littleGroupAlgebraicExtension B F φ x H σ hH p ξ) g =
        littleGroupHomLiftValue B F φ x H σ hH ρ S ξ (g * p.1)
      let K := semidirectStabilizer B F φ x
      by_cases hg : g.right ∈ semidirectStabilizer B F φ x
      · have hgp : (g * p.1).right ∈ semidirectStabilizer B F φ x :=
          K.mul_mem hg (hH p.2)
        simp only [littleGroupHomLiftValue, dif_pos hg, dif_pos hgp]
        have hs := LinearMap.congr_fun (S.isIntertwining' (⟨p.1.right, p.2⟩ : H)) ξ
        change S (σ.op ⟨p.1.right, p.2⟩ ξ) = ρ.op ⟨p.1.right, hH p.2⟩ (S ξ) at hs
        have hχ : (x (g.left * φ.1 g.right p.1.left) : ℂ) =
            (x g.left : ℂ) * (x p.1.left : ℂ) := by
          let χ : PontryaginDual B := x
          change (χ (g.left * φ.1 g.right p.1.left) : ℂ) = _
          rw [map_mul]
          exact congrArg (fun z : Circle ↦ (z : ℂ))
            (congrArg (fun z : Circle ↦ χ g.left * z)
              (littleGroupCharacter_invariant B F φ x K le_rfl ⟨g.right, hg⟩ p.1.left))
        change (x g.left : ℂ) • ρ.op ⟨g.right, hg⟩
          (S ((x p.1.left : ℂ) • σ.op ⟨p.1.right, p.2⟩ ξ)) =
          (x (g.left * φ.1 g.right p.1.left) : ℂ) •
            ρ.op (⟨g.right, hg⟩ * ⟨p.1.right, hH p.2⟩) (S ξ)
        rw [map_smul, hs, hχ, ρ.map_mul]
        change (x g.left : ℂ) • ρ.op ⟨g.right, hg⟩
          ((x p.1.left : ℂ) • ρ.op ⟨p.1.right, hH p.2⟩ (S ξ)) =
          ((x g.left : ℂ) * (x p.1.left : ℂ)) •
            ρ.op ⟨g.right, hg⟩ (ρ.op ⟨p.1.right, hH p.2⟩ (S ξ))
        rw [map_smul, mul_smul]
      · have hgp : (g * p.1).right ∉ semidirectStabilizer B F φ x :=
          fun hgp ↦ hg ((K.mul_mem_cancel_right (hH p.2)).mp hgp)
        simp only [littleGroupHomLiftValue, dif_neg hg, dif_neg hgp] }
  map_add' S T := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro ξ
    apply Subtype.ext
    funext g
    by_cases hg : g.right ∈ semidirectStabilizer B F φ x
    · simp [littleGroupHomLiftLinear, littleGroupHomLiftValue, hg, map_add, smul_add]
    · simp [littleGroupHomLiftLinear, littleGroupHomLiftValue, hg]
  map_smul' c S := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro ξ
    apply Subtype.ext
    funext g
    change littleGroupHomLiftValue B F φ x H σ hH ρ (c • S) ξ g =
      c • littleGroupHomLiftValue B F φ x H σ hH ρ S ξ g
    by_cases hg : g.right ∈ semidirectStabilizer B F φ x
    · simp only [littleGroupHomLiftValue, dif_pos hg]
      change (x g.left : ℂ) • ρ.op ⟨g.right, hg⟩ (c • S ξ) =
        c • ((x g.left : ℂ) • ρ.op ⟨g.right, hg⟩ (S ξ))
      rw [map_smul]
      exact smul_comm _ _ _
    · simp only [littleGroupHomLiftValue, dif_neg hg, smul_zero]




/-- Assuming [the subgroup fixes the character](hyp:hH), for [a unitary stabilizer
representation](hyp:ρ) and [a subgroup intertwiner](hyp:S), [lifting the intertwiner and
then evaluating its image functions at the identity returns the original intertwiner](goal). -/
lemma littleGroupRestrictedHomEval_lift
    (hH : H ≤ semidirectStabilizer B F φ x)
    (ρ : GroupUnitaryRepresentation (semidirectStabilizer B F φ x))
    (S : littleGroupStabilizerHom B F φ x H σ hH ρ) :
    littleGroupRestrictedHomEval B F φ x H σ hH ρ
      (littleGroupRestrictedHomLift B F φ x H σ hH ρ S) = S := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro ξ
  change littleGroupHomLiftValue B F φ x H σ hH ρ S ξ (1 : SemidirectGroup B F φ) = S ξ
  have hone : (1 : SemidirectGroup B F φ).right ∈ semidirectStabilizer B F φ x :=
    (semidirectStabilizer B F φ x).one_mem
  simp only [littleGroupHomLiftValue, dif_pos hone]
  change (x (1 : B) : ℂ) • ρ.op 1 (S ξ) = S ξ
  have hc : (x (1 : B) : ℂ) = 1 := congrArg (fun z : Circle ↦ (z : ℂ))
    (map_one (show PontryaginDual B from x))
  rw [hc, one_smul, ρ.map_one]
  rfl

/-- Assuming [the subgroup fixes the character](hyp:hH), for [a unitary stabilizer
representation](hyp:ρ) and [a restricted coinduced intertwiner](hyp:T), [evaluating its
image functions at the identity and then lifting reconstructs the original intertwiner](goal). -/
lemma littleGroupRestrictedHomLift_eval
    (hH : H ≤ semidirectStabilizer B F φ x)
    (ρ : GroupUnitaryRepresentation (semidirectStabilizer B F φ x))
    (T : littleGroupRestrictedHom B F φ x H σ hH ρ) :
    littleGroupRestrictedHomLift B F φ x H σ hH ρ
      (littleGroupRestrictedHomEval B F φ x H σ hH ρ T) = T := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro ξ
  apply Subtype.ext
  funext g
  change littleGroupHomLiftValue B F φ x H σ hH ρ
    (littleGroupRestrictedHomEval B F φ x H σ hH ρ T) ξ g = (T ξ).1 g
  let K := semidirectStabilizer B F φ x
  by_cases hg : g.right ∈ semidirectStabilizer B F φ x
  · simp only [littleGroupHomLiftValue, dif_pos hg]
    change (x g.left : ℂ) • ρ.op ⟨g.right, hg⟩ ((T ξ).1 1) = (T ξ).1 g
    have hv := (T ξ).2 (⟨g, hg⟩ : littleGroupPreimage B F φ K)
      (1 : SemidirectGroup B F φ)
    change (T ξ).1 (@Mul.mul (SemidirectGroup B F φ) inferInstance g 1) =
      (x g.left : ℂ) • ρ.op ⟨g.right, hg⟩ ((T ξ).1 1) at hv
    exact ((congrArg (T ξ).1 (mul_one g)).symm.trans hv).symm
  · simp only [littleGroupHomLiftValue, dif_neg hg]
    have hoff := littleGroupRestrictedIntertwiner_vanishes B F φ x H σ hH ρ T ξ g.right hg
    let p : littleGroupPreimage B F φ K := ⟨SemidirectProduct.inl g.left, K.one_mem⟩
    have hv := (T ξ).2 p (SemidirectProduct.inr g.right)
    change (T ξ).1 (SemidirectProduct.inl g.left * SemidirectProduct.inr g.right) =
      (x g.left : ℂ) • ρ.op 1 ((T ξ).1 (SemidirectProduct.inr g.right)) at hv
    have hprod : (SemidirectProduct.inl g.left : SemidirectGroup B F φ) *
        SemidirectProduct.inr g.right = g := SemidirectProduct.inl_left_mul_inr_right g
    have hz : (T ξ).1 g = 0 :=
      (congrArg (T ξ).1 hprod).symm.trans (hv.trans
        ((congrArg (fun z : ρ.H ↦ (x g.left : ℂ) • ρ.op 1 z) hoff).trans
          (by simp only [map_zero, smul_zero])))
    exact hz.symm

/-- For [an abelian topological group](hyp:B), [a finite group](hyp:F), [a continuous
action](hyp:φ), [a character](hyp:x), [a subgroup](hyp:H), [its unitary
representation](hyp:σ), [containment in the character stabilizer](hyp:hH), and [a unitary
stabilizer representation](hyp:ρ), [identity evaluation and zero-extension lifting give
an inverse pair of complex linear maps between restricted coinduced intertwiners and
subgroup intertwiners](goal). -/
noncomputable def littleGroupRestrictedHomEquiv
    (hH : H ≤ semidirectStabilizer B F φ x)
    (ρ : GroupUnitaryRepresentation (semidirectStabilizer B F φ x)) :
    littleGroupRestrictedHom B F φ x H σ hH ρ ≃ₗ[ℂ]
      littleGroupStabilizerHom B F φ x H σ hH ρ :=
  LinearEquiv.ofLinearMap (littleGroupRestrictedHomEval B F φ x H σ hH ρ)
    (littleGroupRestrictedHomLift B F φ x H σ hH ρ)
    (by
      apply LinearMap.ext
      intro S
      exact littleGroupRestrictedHomEval_lift B F φ x H σ hH ρ S)
    (by
      apply LinearMap.ext
      intro T
      exact littleGroupRestrictedHomLift_eval B F φ x H σ hH ρ T)



/-- For [an abelian topological group](hyp:B), [a finite group](hyp:F), [a continuous
action](hyp:φ), [a character](hyp:x), [a subgroup](hyp:H), [its unitary
representation](hyp:σ), [containment in the character stabilizer](hyp:hH), and [a unitary
stabilizer representation](hyp:ρ), [the algebraic reciprocity equivalence](goal) identifies
intertwiners between the two coinduced representations with subgroup intertwiners between
the original representations, using [the finite index of the subgroup's preimage](step:1). -/
noncomputable def littleGroupAlgebraicHomEquiv
    (hH : H ≤ semidirectStabilizer B F φ x)
    (ρ : GroupUnitaryRepresentation (semidirectStabilizer B F φ x)) :
    (littleGroupAlgebraicCoind B F φ x H σ hH).IntertwiningMap
      (littleGroupAlgebraicCoind B F φ x (semidirectStabilizer B F φ x) ρ le_rfl) ≃ₗ[ℂ]
        littleGroupStabilizerHom B F φ x H σ hH ρ := by
  let : (littleGroupPreimage B F φ H).FiniteIndex := littleGroupPreimage_finiteIndex B F φ H
  exact (algebraicFiniteIndexCoindHomEquiv (littleGroupPreimage B F φ H)
    (littleGroupAlgebraicExtension B F φ x H σ hH)
    (littleGroupAlgebraicCoind B F φ x (semidirectStabilizer B F φ x) ρ le_rfl)).trans
      (littleGroupRestrictedHomEquiv B F φ x H σ hH ρ)



/-- For [an abelian topological group](hyp:B), [a finite group](hyp:F), [a continuous
action](hyp:φ), [a character](hyp:x), [a subgroup](hyp:H), [its unitary
representation](hyp:σ), [containment in the character stabilizer](hyp:hH), and [a unitary
stabilizer representation](hyp:ρ), [the complex linear intertwiner equivalence](goal)
identifies algebraic intertwiners between the corresponding unitary induced representations
with subgroup intertwiners from the original subgroup representation to the stabilizer
representation restricted to that subgroup. -/
noncomputable def littleGroupUnitaryAlgebraicHomEquiv
    (hH : H ≤ semidirectStabilizer B F φ x)
    (ρ : GroupUnitaryRepresentation (semidirectStabilizer B F φ x)) :
    (unitaryToCont (littleGroupInduction B F φ x H σ hH)).toRepresentation.IntertwiningMap
      (unitaryToCont (littleGroupInduction B F φ x (semidirectStabilizer B F φ x) ρ le_rfl)).toRepresentation
        ≃ₗ[ℂ] littleGroupStabilizerHom B F φ x H σ hH ρ :=
  (representationHomCongr (littleGroupCoindEquiv B F φ x H σ hH)
    (littleGroupCoindEquiv B F φ x (semidirectStabilizer B F φ x) ρ le_rfl)).trans
      (littleGroupAlgebraicHomEquiv B F φ x H σ hH ρ)





end Papers.PedersenFellMooreRanks


