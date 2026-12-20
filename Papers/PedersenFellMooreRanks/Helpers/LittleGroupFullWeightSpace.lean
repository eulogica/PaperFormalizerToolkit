module
public import Papers.PedersenFellMooreRanks.Helpers.LittleGroupExhaustion
public import Papers.PedersenFellMooreRanks.Helpers.InductionEigenvectors

/-!
# The entire character weight space is an irreducible stabilizer module

In the full-stabilizer induced model, the eigencondition forces all coordinates outside the
stabilizer to vanish, and covariance determines the remaining coordinates from the value at
one. Evaluation at one is an equivariant linear equivalence from the entire weight space to
the inducing representation. The actual unitary exhaustion transports this complete space,
not merely one irreducible constituent, to the weight space of an arbitrary irreducible.

The finite-dimensional theorem uses standard foundations only. The unrestricted semidirect
wrapper derives finite dimension from the existing Moore finite-extension source leaf.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Papers.PedersenFellMooreRanks
universe u
variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F) (x : SemidirectCharacters B F φ)

/-- For [a unitary representation of the character stabilizer](hyp:σ) and
[a vector in its induced representation](hyp:ξ), if [the vector has weight given by the
character](hyp:hξ) and [an element of the finite group](hyp:a) [does not stabilize that
character](hyp:ha), then [the vector's coordinate at that element is zero](goal). -/
lemma littleGroupFullWeightSpace_supported
    (σ : GroupUnitaryRepresentation (semidirectStabilizer B F φ x))
    (ξ : (littleGroupInduction B F φ x (semidirectStabilizer B F φ x) σ le_rfl).H)
    (hξ : ξ ∈ semidirectCharacterWeightSpace B F φ
      (littleGroupInduction B F φ x (semidirectStabilizer B F φ x) σ le_rfl) x)
    (a : F) (ha : a ∉ semidirectStabilizer B F φ x) : ξ.1 a = 0 := by
  by_contra hn
  apply ha
  change dualAction B F φ a x = x
  ext b
  have h := congrArg (fun η : inducedCovariantSpace F (semidirectStabilizer B F φ x) σ ↦
    η.1 a) (hξ b)
  have hR := (Classical.choose_spec (littleGroupAction_exists B F φ x
    (semidirectStabilizer B F φ x) σ le_rfl)).2.2 (SemidirectProduct.inl b) ξ a
  change (Classical.choose (littleGroupAction_exists B F φ x
    (semidirectStabilizer B F φ x) σ le_rfl) (SemidirectProduct.inl b) ξ).1 a =
      (x b : ℂ) • ξ.1 a at h
  rw [hR] at h
  change (x (φ.1 a⁻¹ b) : ℂ) • ξ.1 ((1 : F)⁻¹ * a) = (x b : ℂ) • ξ.1 a at h
  simp only [inv_one, one_mul] at h
  change ((dualAction B F φ a x) b : ℂ) = (x b : ℂ)
  have hx : (dualAction B F φ a x) b = x (φ.1 a⁻¹ b) :=
    Classical.choose_spec (dualAction_exists B F φ) a x b
  exact (congrArg (fun z : Circle ↦ (z : ℂ)) hx).trans (smul_left_injective ℂ hn h)

omit [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B]
  [SecondCountableTopology B] [DiscreteTopology F] [Finite F] in
-- keep: Preserve the verified public semidirectCharacterWeightSpace_isClosed interface in LittleGroupFullWeightSpace from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- For [a unitary representation of the semidirect product](hyp:π),
[the subspace of vectors with the specified character weight is closed](goal). -/
lemma semidirectCharacterWeightSpace_isClosed
    (π : GroupUnitaryRepresentation (SemidirectGroup B F φ)) :
    IsClosed (semidirectCharacterWeightSpace B F φ π x : Set π.H) := by
  have hset : (semidirectCharacterWeightSpace B F φ π x : Set π.H) =
      ⋂ b : B, {v | π.op (SemidirectProduct.inl b) v = (x b : ℂ) • v} := by
    ext v
    simp [semidirectCharacterWeightSpace]
  rw [hset]
  exact isClosed_iInter fun b ↦ isClosed_eq (π.op (SemidirectProduct.inl b)).continuous
    (continuous_const.smul continuous_id)

/-- For [a unitary stabilizer representation](hyp:σ), [a covariant function](hyp:ξ), and
[a finite-group element](hyp:a) [belonging to the stabilizer](hyp:ha), [the function's value
there is the inverse stabilizer action applied to its value at the identity](goal). -/
lemma littleGroupFullWeightSpace_covariance
    (σ : GroupUnitaryRepresentation (semidirectStabilizer B F φ x))
    (ξ : inducedCovariantSpace F (semidirectStabilizer B F φ x) σ)
    (a : F) (ha : a ∈ semidirectStabilizer B F φ x) :
    ξ.1 a = σ.op (⟨a, ha⟩ : semidirectStabilizer B F φ x)⁻¹ (ξ.1 1) := by
  simpa only [one_mul] using
    (mem_inducedCovariantSpace_iff F _ σ ξ.1).mp ξ.2 1 ⟨a, ha⟩

/-- For [a unitary stabilizer representation](hyp:σ) and [a vector in its space](hyp:v),
[the associated function supported on the stabilizer has the specified character weight
in the induced representation](goal). -/
lemma littleGroupCosetVector_mem_fullWeightSpace
    (σ : GroupUnitaryRepresentation (semidirectStabilizer B F φ x)) (v : σ.H) :
    littleGroupCosetVector F (semidirectStabilizer B F φ x) σ v ∈
      semidirectCharacterWeightSpace B F φ
        (littleGroupInduction B F φ x (semidirectStabilizer B F φ x) σ le_rfl) x := by
  intro b
  apply Subtype.ext
  apply lp.ext
  funext a
  have hR := (Classical.choose_spec (littleGroupAction_exists B F φ x
    (semidirectStabilizer B F φ x) σ le_rfl)).2.2 (SemidirectProduct.inl b)
    (littleGroupCosetVector F (semidirectStabilizer B F φ x) σ v) a
  change (Classical.choose (littleGroupAction_exists B F φ x
    (semidirectStabilizer B F φ x) σ le_rfl) (SemidirectProduct.inl b) _).1 a =
      (x b : ℂ) • (littleGroupCosetVector F (semidirectStabilizer B F φ x) σ v).1 a
  rw [hR]
  change (x (φ.1 a⁻¹ b) : ℂ) •
      (littleGroupCosetVector F (semidirectStabilizer B F φ x) σ v).1 ((1 : F)⁻¹*a) = _
  simp only [inv_one, one_mul]
  by_cases ha : a ∈ semidirectStabilizer B F φ x
  · exact congrArg (fun z : Circle ↦ (z : ℂ) •
      (littleGroupCosetVector F (semidirectStabilizer B F φ x) σ v).1 a)
      (semidirectCharacter_stabilizer_eval B F φ x a ha b)
  · rw [littleGroupCosetVector_apply, dif_neg ha, smul_zero, smul_zero]

/-- For [an abelian topological group](hyp:B), [a finite group](hyp:F), [its continuous
action on the abelian group](hyp:φ), [a character](hyp:x), and [a unitary representation
of its stabilizer](hyp:σ), [evaluation at the identity is a complex linear equivalence
from the entire character weight space of the induced representation to the inducing
space](goal). -/
noncomputable def littleGroupFullWeightSpace_evalEquiv
    (σ : GroupUnitaryRepresentation (semidirectStabilizer B F φ x)) :
    semidirectCharacterWeightSpace B F φ
      (littleGroupInduction B F φ x (semidirectStabilizer B F φ x) σ le_rfl) x ≃ₗ[ℂ] σ.H where
  toFun ξ := ξ.1.1 1
  invFun v := ⟨littleGroupCosetVector F (semidirectStabilizer B F φ x) σ v,
    littleGroupCosetVector_mem_fullWeightSpace B F φ x σ v⟩
  left_inv ξ := by
    apply Subtype.ext
    apply Subtype.ext
    apply lp.ext
    funext a
    rw [littleGroupCosetVector_apply]
    split_ifs with ha
    · exact (littleGroupFullWeightSpace_covariance B F φ x σ ξ.1 a ha).symm
    · exact (littleGroupFullWeightSpace_supported B F φ x σ ξ.1 ξ.2 a ha).symm
  right_inv v := littleGroupCosetVector_at_one F (semidirectStabilizer B F φ x) σ v
  map_add' ξ η := by
    change (ξ.1.1 + η.1.1) 1 = _
    simp
  map_smul' c ξ := by
    change (c • ξ.1.1) 1 = _
    simp

/-- For [an abelian topological group](hyp:B), [a finite group](hyp:F), [a continuous
action](hyp:φ), [a character](hyp:x), and [a finite-dimensional unitary semidirect-product
representation](hyp:π), [the full weight representation](goal) is obtained by
[restricting the action to the finite group](step:1), [retaining finite dimensionality
of its space](step:2), and then letting the character stabilizer act on the entire
character weight space. -/
noncomputable def semidirectFullWeightRepresentation
    (π : GroupUnitaryRepresentation (SemidirectGroup B F φ)) [FiniteDimensional ℂ π.H] :
    GroupUnitaryRepresentation (semidirectStabilizer B F φ x) := by
  let πF := restrictUnitary π SemidirectProduct.inr continuous_of_discreteTopology
  let : FiniteDimensional ℂ πF.H := inferInstanceAs (FiniteDimensional ℂ π.H)
  exact invariantSubspaceRepresentation πF
    (semidirectStabilizer B F φ x) (semidirectCharacterWeightSpace B F φ π x)
    (fun h ξ hξ ↦ semidirectCharacterWeightSpace_invariant B F φ π x
      (semidirectStabilizer B F φ x) le_rfl h ξ hξ)

-- keep: Preserve the verified public semidirectFullWeightRepresentation_op_coe interface in LittleGroupFullWeightSpace from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- For [a finite-dimensional unitary semidirect-product representation](hyp:π),
[a stabilizer element](hyp:h), and [a vector in the full weight representation](hyp:ξ),
[the stabilizer action, viewed in the original space, equals the original representation's
action by that element embedded in the semidirect product](goal). -/
lemma semidirectFullWeightRepresentation_op_coe
    (π : GroupUnitaryRepresentation (SemidirectGroup B F φ)) [FiniteDimensional ℂ π.H]
    (h : semidirectStabilizer B F φ x) (ξ : (semidirectFullWeightRepresentation B F φ x π).H) :
    ((semidirectFullWeightRepresentation B F φ x π).op h ξ).1 =
      π.op (SemidirectProduct.inr h.1) ξ.1 := rfl

/-- For [a unitary stabilizer representation](hyp:σ), [a stabilizer element](hyp:h), and
[a covariant function in the induced space](hyp:ξ), [acting by the embedded stabilizer
element and then evaluating at the identity gives the stabilizer action on the original
value at the identity](goal). -/
lemma littleGroupFullWeightSpace_at_one_action
    (σ : GroupUnitaryRepresentation (semidirectStabilizer B F φ x))
    (h : semidirectStabilizer B F φ x)
    (ξ : inducedCovariantSpace F (semidirectStabilizer B F φ x) σ) :
    ((littleGroupInduction B F φ x (semidirectStabilizer B F φ x) σ le_rfl).op
      (SemidirectProduct.inr h.1) ξ).1 1 = σ.op h (ξ.1 1) := by
  have hR := (Classical.choose_spec (littleGroupAction_exists B F φ x
    (semidirectStabilizer B F φ x) σ le_rfl)).2.2 (SemidirectProduct.inr h.1) ξ 1
  change (Classical.choose (littleGroupAction_exists B F φ x
    (semidirectStabilizer B F φ x) σ le_rfl) (SemidirectProduct.inr h.1) ξ).1 1 = _
  rw [hR]
  change (x (φ.1 (1 : F)⁻¹ (1 : B)) : ℂ) • ξ.1 (h.1⁻¹ * 1) = _
  simp only [inv_one, map_one, Circle.coe_one, one_smul, mul_one]
  have he : (⟨h.1⁻¹, (semidirectStabilizer B F φ x).inv_mem h.2⟩ :
      semidirectStabilizer B F φ x)⁻¹ = h := by ext; simp
  simpa only [he] using
    littleGroupFullWeightSpace_covariance B F φ x σ ξ h.1⁻¹
      ((semidirectStabilizer B F φ x).inv_mem h.2)

/-- For an abelian topological group, a finite group, a continuous
action, a character, and [a finite-dimensional unitary stabilizer
representation](hyp:σ), [the corresponding induced representation has a finite-dimensional
complex vector space](goal). -/
local instance littleGroupFullWeightSpace_inducedFD
    (σ : GroupUnitaryRepresentation (semidirectStabilizer B F φ x))
    [FiniteDimensional ℂ σ.H] :
    FiniteDimensional ℂ
      (littleGroupInduction B F φ x (semidirectStabilizer B F φ x) σ le_rfl).H :=
  inducedCovariantSpace_finiteDimensional F (semidirectStabilizer B F φ x) σ

/-- For [a finite-dimensional unitary stabilizer representation](hyp:σ), [a stabilizer
element](hyp:h), and [a vector in the induced representation's full weight space](hyp:ξ),
[evaluation at the identity commutes with the stabilizer action](goal). -/
lemma littleGroupFullWeightSpace_evalEquiv_intertwines
    (σ : GroupUnitaryRepresentation (semidirectStabilizer B F φ x))
    [FiniteDimensional ℂ σ.H]
    (h : semidirectStabilizer B F φ x)
    (ξ : (semidirectFullWeightRepresentation B F φ x
      (littleGroupInduction B F φ x (semidirectStabilizer B F φ x) σ le_rfl)).H) :
    littleGroupFullWeightSpace_evalEquiv B F φ x σ
      ((semidirectFullWeightRepresentation B F φ x
        (littleGroupInduction B F φ x (semidirectStabilizer B F φ x) σ le_rfl)).op h ξ) =
      σ.op h (littleGroupFullWeightSpace_evalEquiv B F φ x σ ξ) := by
  exact littleGroupFullWeightSpace_at_one_action B F φ x σ h ξ.1

/-- For [a unitary group representation](hyp:π), if [its underlying algebraic
representation is irreducible](hyp:h), then [it is irreducible as a unitary
representation](goal). -/
lemma unitary_irreducible_of_algebraic_fullWeight
    {J : Type u} [Group J] [TopologicalSpace J] (π : GroupUnitaryRepresentation J)
    (h : π.toAlgebraicRepresentation.IsIrreducible) : π.IsIrreducible := by
  refine ⟨h.nontrivial, ?_⟩
  intro W _ hW
  let V : Subrepresentation π.toAlgebraicRepresentation :=
    { toSubmodule := W, apply_mem_toSubmodule := hW }
  rcases h.eq_bot_or_eq_top V with hbot | htop
  · exact Or.inl (congrArg Subrepresentation.toSubmodule hbot)
  · exact Or.inr (congrArg Subrepresentation.toSubmodule htop)

/-- For [a finite-dimensional irreducible unitary stabilizer representation](hyp:σ),
[the stabilizer representation on the entire character weight space of its induced
representation is irreducible](goal). -/
lemma littleGroupFullWeightRepresentation_irreducible
    (σ : GroupIrreducibleRepresentation (semidirectStabilizer B F φ x))
    [FiniteDimensional ℂ σ.1.H] :
    (semidirectFullWeightRepresentation B F φ x
      (littleGroupInduction B F φ x (semidirectStabilizer B F φ x) σ.1 le_rfl)).IsIrreducible := by
  let ρ := semidirectFullWeightRepresentation B F φ x
    (littleGroupInduction B F φ x (semidirectStabilizer B F φ x) σ.1 le_rfl)
  let e : ρ.H ≃ₗ[ℂ] σ.1.H := littleGroupFullWeightSpace_evalEquiv B F φ x σ.1
  have he (h : semidirectStabilizer B F φ x) (v : σ.1.H) :
      e.symm (σ.1.op h v) = ρ.op h (e.symm v) := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (littleGroupFullWeightSpace_evalEquiv_intertwines B F φ x σ.1 h
      (e.symm v)).trans (congrArg (σ.1.op h) (e.apply_symm_apply v)) |>.symm
  exact unitary_irreducible_of_algebraic_fullWeight ρ
    (Representation.isIrreducible_of_linearEquiv e.symm he
      (toAlgebraicRepresentation_isIrreducible σ.1 σ.2))

/-- For [an abelian topological group](hyp:B), [a finite group](hyp:F), [a continuous
action](hyp:φ), [a character](hyp:x), [two unitary semidirect-product
representations](hyp:π,ρ), and [a complex linear isometry between their spaces](hyp:U)
[commuting with every group action](hyp:hU), [restriction of the isometry gives a linear
equivalence between their entire character weight spaces](goal). -/
noncomputable def fullWeightSpaceEquiv_of_unitary
    (π ρ : GroupUnitaryRepresentation (SemidirectGroup B F φ))
    (U : π.H ≃ₗᵢ[ℂ] ρ.H) (hU : ∀ g v, U (π.op g v) = ρ.op g (U v)) :
    semidirectCharacterWeightSpace B F φ π x ≃ₗ[ℂ]
      semidirectCharacterWeightSpace B F φ ρ x where
  toFun v := ⟨U v.1, fun b ↦ (hU (SemidirectProduct.inl b) v.1).symm.trans
    ((congrArg U (v.2 b)).trans (map_smul U (x b : ℂ) v.1))⟩
  invFun v := ⟨U.symm v.1, fun b ↦ by
    apply U.injective
    rw [hU, U.apply_symm_apply, map_smul, U.apply_symm_apply]
    exact v.2 b⟩
  left_inv v := by apply Subtype.ext; exact U.symm_apply_apply v.1
  right_inv v := by apply Subtype.ext; exact U.apply_symm_apply v.1
  map_add' v w := by apply Subtype.ext; exact map_add U v.1 w.1
  map_smul' c v := by apply Subtype.ext; exact map_smul U c v.1

/-- For [two finite-dimensional unitary semidirect-product representations](hyp:π,ρ),
[a complex linear isometry between their spaces](hyp:U) [commuting with every group
action](hyp:hU), [a stabilizer element](hyp:h), and [a vector in the first full weight
space](hyp:v), [the induced equivalence of weight spaces commutes with that stabilizer
element's action](goal). -/
lemma fullWeightSpaceEquiv_of_unitary_intertwines
    (π ρ : GroupUnitaryRepresentation (SemidirectGroup B F φ))
    [FiniteDimensional ℂ π.H] [FiniteDimensional ℂ ρ.H]
    (U : π.H ≃ₗᵢ[ℂ] ρ.H) (hU : ∀ g v, U (π.op g v) = ρ.op g (U v))
    (h : semidirectStabilizer B F φ x)
    (v : (semidirectFullWeightRepresentation B F φ x π).H) :
    fullWeightSpaceEquiv_of_unitary B F φ x π ρ U hU
      ((semidirectFullWeightRepresentation B F φ x π).op h v) =
      (semidirectFullWeightRepresentation B F φ x ρ).op h
        (fullWeightSpaceEquiv_of_unitary B F φ x π ρ U hU v) := by
  apply Subtype.ext
  exact hU (SemidirectProduct.inr h.1) v.1

/-- For [a finite-dimensional irreducible unitary semidirect-product representation](hyp:π),
if [the character occurs in its restriction to the abelian subgroup](hyp:hx), then
[the stabilizer action on the entire character weight space is irreducible](goal). -/
lemma semidirectFullWeightSpace_irreducible_of_finiteDimensional
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    [FiniteDimensional ℂ π.1.H] (hx : liesOver B F φ π x) :
    (semidirectFullWeightRepresentation B F φ x π.1).IsIrreducible := by
  obtain ⟨σ, U, hU⟩ :=
    littleGroup_exhaustion_of_liesOver_of_finiteDimensional B F φ π x hx
  let : FiniteDimensional ℂ σ.1.H := finiteGroupUnitary_finiteDimensional σ.1 σ.2
  let α := semidirectFullWeightRepresentation B F φ x
    (littleGroupInduction B F φ x (semidirectStabilizer B F φ x) σ.1 le_rfl)
  let β := semidirectFullWeightRepresentation B F φ x π.1
  let : FiniteDimensional ℂ α.H :=
    inferInstanceAs (FiniteDimensional ℂ
      (semidirectCharacterWeightSpace B F φ
        (littleGroupInduction B F φ x (semidirectStabilizer B F φ x) σ.1 le_rfl) x))
  let e : α.H ≃ₗ[ℂ] β.H := fullWeightSpaceEquiv_of_unitary B F φ x _ _ U hU
  have he (h : semidirectStabilizer B F φ x) (v : α.H) :
      e (α.op h v) = β.op h (e v) :=
    fullWeightSpaceEquiv_of_unitary_intertwines B F φ x _ _ U hU h v
  exact unitary_irreducible_of_algebraic_fullWeight β
    (Representation.isIrreducible_of_linearEquiv e he
      (toAlgebraicRepresentation_isIrreducible α
        (littleGroupFullWeightRepresentation_irreducible B F φ x σ)))

/-- For [an abelian topological group](hyp:B), [a finite group](hyp:F), [a continuous
action](hyp:φ), [a character](hyp:x), and [an irreducible unitary semidirect-product
representation](hyp:π), [the full weight representation of the stabilizer](goal) uses
[the finite dimensionality supplied by the Moore property](step:1) to restrict the action
to the entire character weight space. -/
noncomputable def semidirectIrreducibleFullWeightRepresentation
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ)) :
    GroupUnitaryRepresentation (semidirectStabilizer B F φ x) := by
  let : FiniteDimensional ℂ π.1.H := semidirectGroup_moore B F φ π
  exact semidirectFullWeightRepresentation B F φ x π.1

-- keep: Preserve the verified public semidirectFullWeightSpace_irreducible interface in LittleGroupFullWeightSpace from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- For [an irreducible unitary semidirect-product representation](hyp:π), if [the character
occurs in its restriction to the abelian subgroup](hyp:hx), then [the stabilizer's
representation on the entire character weight space is irreducible](goal). -/
lemma semidirectFullWeightSpace_irreducible
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    (hx : liesOver B F φ π x) :
    (semidirectIrreducibleFullWeightRepresentation B F φ x π).IsIrreducible := by
  let : FiniteDimensional ℂ π.1.H := semidirectGroup_moore B F φ π
  exact semidirectFullWeightSpace_irreducible_of_finiteDimensional B F φ x π hx

-- keep: Preserve the verified public semidirectIrreducibleFullWeightRepresentation_carrier interface in LittleGroupFullWeightSpace from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- For [an irreducible unitary semidirect-product representation](hyp:π), [the vector
space of its full weight representation is exactly its entire character weight space](goal). -/
lemma semidirectIrreducibleFullWeightRepresentation_carrier
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ)) :
    (semidirectIrreducibleFullWeightRepresentation B F φ x π).H =
      semidirectCharacterWeightSpace B F φ π.1 x := rfl

-- keep: Preserve the verified public semidirectIrreducibleFullWeightRepresentation_op_coe interface in LittleGroupFullWeightSpace from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- For [an irreducible unitary semidirect-product representation](hyp:π), [a stabilizer
element](hyp:h), and [a vector in its full weight representation](hyp:ξ), [the stabilizer
action viewed in the original space is the original action by the embedded element](goal). -/
lemma semidirectIrreducibleFullWeightRepresentation_op_coe
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    (h : semidirectStabilizer B F φ x)
    (ξ : (semidirectIrreducibleFullWeightRepresentation B F φ x π).H) :
    ((semidirectIrreducibleFullWeightRepresentation B F φ x π).op h ξ).1 =
      π.1.op (SemidirectProduct.inr h.1) ξ.1 := rfl

/-- For [a finite-dimensional irreducible unitary semidirect-product representation](hyp:π),
if [the character occurs on the abelian subgroup](hyp:hx), then [inducing the stabilizer
representation on its entire character weight space recovers the original representation
up to unitary equivalence](goal). -/
lemma semidirectFullWeightSpace_induction_equivalent_of_finiteDimensional
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    [FiniteDimensional ℂ π.1.H] (hx : liesOver B F φ π x) :
    GroupRepresentationUnitaryEquivalent (SemidirectGroup B F φ)
      (littleGroupInduction B F φ x (semidirectStabilizer B F φ x)
        (semidirectFullWeightRepresentation B F φ x π.1) le_rfl) π.1 := by
  let σ : GroupIrreducibleRepresentation (semidirectStabilizer B F φ x) :=
    ⟨semidirectFullWeightRepresentation B F φ x π.1,
      semidirectFullWeightSpace_irreducible_of_finiteDimensional B F φ x π hx⟩
  let U : σ.1.H →ₗᵢ[ℂ] π.1.H :=
    (semidirectCharacterWeightSpace B F φ π.1 x).subtypeₗᵢ
  have hU (h : semidirectStabilizer B F φ x) (v : σ.1.H) :
      U (σ.1.op h v) = π.1.op (SemidirectProduct.inr h.1) (U v) := rfl
  have hχ (v : σ.1.H) (b : B) :
      π.1.op (SemidirectProduct.inl b) (U v) = (x b : ℂ) • U v := v.2 b
  obtain ⟨T, hT, hTi⟩ := exists_nonzero_littleGroup_to_representation B F φ x
    (semidirectStabilizer B F φ x) le_rfl σ π.1 U hU hχ
  let : FiniteDimensional ℂ σ.1.H := finiteGroupUnitary_finiteDimensional σ.1 σ.2
  exact groupUnitaryEquivalent_of_nonzero_intertwiner _ _
    (littleGroupInduction_irreducible B F φ x σ) π.2 T hT hTi

-- keep: Preserve the verified public semidirectFullWeightSpace_induction_equivalent interface in LittleGroupFullWeightSpace from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- For [an irreducible unitary semidirect-product representation](hyp:π), if [the character
occurs on the abelian subgroup](hyp:hx), then [inducing its full character weight
representation from the stabilizer gives a representation unitarily equivalent to the
original one](goal). -/
lemma semidirectFullWeightSpace_induction_equivalent
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    (hx : liesOver B F φ π x) :
    GroupRepresentationUnitaryEquivalent (SemidirectGroup B F φ)
      (littleGroupInduction B F φ x (semidirectStabilizer B F φ x)
        (semidirectIrreducibleFullWeightRepresentation B F φ x π) le_rfl) π.1 := by
  let : FiniteDimensional ℂ π.1.H := semidirectGroup_moore B F φ π
  exact semidirectFullWeightSpace_induction_equivalent_of_finiteDimensional B F φ x π hx

end Papers.PedersenFellMooreRanks
