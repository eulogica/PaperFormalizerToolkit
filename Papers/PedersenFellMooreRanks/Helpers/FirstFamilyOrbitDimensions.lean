module
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyFiniteDimensions
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyLinearAlgebra
public import Mathlib.FieldTheory.Finiteness
/-! # Exact first-family character stabilizers and nonzero-orbit dimensions

The prescribed inverse-adjoint action is intertwined with the actual character homeomorphism.
The finite stabilizer is exactly the mapped finite-field kernel, so its index is k^2 p^r.
Actual little-group exhaustion and the abelian stabilizer then give the source's exact
nonzero-orbit irreducible dimension formula. All carrier changes are proved explicitly.
-/
@[expose] public section
namespace Papers.PedersenFellMooreRanks
open Set
universe u

/-- For a group acting linearly on k-dimensional complex vectors, [the character associated
with the image of x under f, evaluated at t, equals the character associated with x evaluated
at the image of t under the inverse-adjoint action of the inverse of f](goal). -/
lemma complexCharacterIdentification_inverseAdjoint (k : ℕ) (F : Type u) [Group F]
    (a : F →* ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ))) (f : F) (x t : Fin k → ℂ) :
    complexCharacterIdentification k (a f x) (Multiplicative.ofAdd t) =
      complexCharacterIdentification k x
        (inverseAdjointAction k F a f⁻¹ (Multiplicative.ofAdd t)) := by
  let aP : F →* ((Fin k → ZMod 2) ≃ₗ[ZMod 2] (Fin k → ZMod 2)) := 1
  obtain ⟨bC, bP, hb⟩ := linearDualActions_exists 2 k Nat.prime_two F a aP
  have heq : bC f⁻¹ t = (inverseAdjointAction k F a f⁻¹ (Multiplicative.ofAdd t)).toAdd := by
    funext i
    exact (hb.1 f⁻¹ t i).trans
      (Classical.choose_spec (inverseAdjointAction_exists k F a) f⁻¹ t i).symm
  calc
    _ = complexCharacterIdentification k x (Multiplicative.ofAdd (bC f⁻¹ t)) := hb.2.2.2.2.1 f x t
    _ = _ := by rw [heq]; rfl

variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "FF" => FirstFamilyFiniteGroup m k h p hp hpk r hr
local notation "fa" => firstFamilyAction m k h p hp hpk r hr
local notation "ga" => firstFamilyGroupAction m k h p hp hpk r hr

/-- For [an element f of the finite first-family group](hyp:f) and [a complex vector x with k coordinates](hyp:x),
[acting by f on the character
associated with x gives the character associated with the first-family linear image of x
under f](goal). -/
lemma firstFamilyCharacterIdentification_action (f : FF) (x : Fin k → ℂ) :
    dualAction (Multiplicative (Fin k → ℂ)) FF ga f (complexCharacterIdentification k x) =
      complexCharacterIdentification k (fa f x) := by
  apply PontryaginDual.ext
  intro t
  have hd := Classical.choose_spec (dualAction_exists (Multiplicative (Fin k → ℂ)) FF ga)
    f (complexCharacterIdentification k x) t
  exact hd.trans (complexCharacterIdentification_inverseAdjoint k FF fa f x t.toAdd).symm

/-- For [a complex vector x with k coordinates](hyp:x), [the stabilizer of the character
associated with x under the dual action equals the stabilizer of x under the first-family
linear action](goal). -/
lemma firstFamilyCharacterStabilizer (x : Fin k → ℂ) :
    semidirectStabilizer (Multiplicative (Fin k → ℂ)) FF ga (complexCharacterIdentification k x) =
      MulAction.stabilizer FF x := by
  ext f
  change dualAction (Multiplicative (Fin k → ℂ)) FF ga f (complexCharacterIdentification k x) =
    complexCharacterIdentification k x ↔ fa f x = x
  rw [firstFamilyCharacterIdentification_action]
  exact (complexCharacterIdentification k).injective.eq_iff

local notation "P" => firstFamilyPrime m k h p hp hpk r hr
local notation "N" => FirstFamilyVectorGroup m k h p hp hpk r hr
local notation "stK" => firstFamilyStabilizerKernel m k h p hp hpk r hr
local notation "rc" => firstFamilyCodimension m k h p hp hpk r hr
/-- For [a nonzero complex vector x with k coordinates](hyp:x), [its stabilizer
in the first-family finite group is exactly the image of its finite-field stabilizer kernel
under the inclusion of the vector subgroup](goal). -/
lemma firstFamilyStabilizer_eq_map (x : {x : Fin k → ℂ // x ≠ 0}) :
    MulAction.stabilizer FF x.1 = (stK x).toAddSubgroup.toSubgroup.map
      (SemidirectProduct.inl : Multiplicative N →* FF) := by
  ext g
  rw [firstFamilyStabilizerKernel_eq]
  constructor
  · rintro ⟨n, hn, hg⟩
    exact ⟨Multiplicative.ofAdd n, hn, hg⟩
  · rintro ⟨n, hn, hg⟩
    exact ⟨n.toAdd, hn, hg⟩

/-- [The vector subgroup has index k²
in the first-family finite group](goal). -/
lemma firstFamilyVectorSubgroup_index :
    (SemidirectProduct.inl : Multiplicative N →* FF).range.index = k^2 := by
  have hk : 0 < k := Nat.lt_trans h.1 h.2
  let : NeZero (k^2) := ⟨(pow_pos hk 2).ne'⟩
  let q : FF →* Multiplicative (ZMod (k^2)) := SemidirectProduct.rightHom
  have hker : (SemidirectProduct.inl : Multiplicative N →* FF).range = q.ker :=
    SemidirectProduct.range_inl_eq_ker_rightHom
  have hs : Function.Surjective q := fun z ↦ ⟨SemidirectProduct.inr z, rfl⟩
  have hb : Function.Bijective q.range.subtype :=
    ⟨Subtype.val_injective, fun z ↦ ⟨⟨z, hs z⟩, rfl⟩⟩
  calc
    (SemidirectProduct.inl : Multiplicative N →* FF).range.index = q.ker.index :=
      congrArg (fun S : Subgroup FF ↦ S.index) hker
    _ = Nat.card q.range := Subgroup.index_ker q
    _ = Nat.card (Multiplicative (ZMod (k^2))) :=
      Nat.card_congr (Equiv.ofBijective q.range.subtype hb)
    _ = k^2 := by
      rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod (k^2)) ≃ ZMod (k^2))]
      exact Nat.card_zmod (k^2)

/-- For [a nonzero complex vector x with k coordinates](hyp:x), [the index of
its stabilizer kernel in the finite-field vector group equals p raised to the codimension
of that kernel](goal). -/
lemma firstFamilyStabilizerKernel_index (x : {x : Fin k → ℂ // x ≠ 0}) :
    (stK x).toAddSubgroup.toSubgroup.index = P^(rc x) := by
  classical
  let : Fintype (N ⧸ stK x) := Fintype.ofFinite _
  rw [AddSubgroup.index_toSubgroup, AddSubgroup.index_eq_card]
  change Nat.card (N ⧸ stK x) = _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod P), ZMod.card]
  rfl

/-- For [a nonzero complex vector x with k coordinates](hyp:x), [its stabilizer
has index k² times p raised to its stabilizer-kernel codimension in the first-family finite
group](goal). -/
lemma firstFamilyStabilizer_index (x : {x : Fin k → ℂ // x ≠ 0}) :
    (MulAction.stabilizer FF x.1).index = k^2 * P^(rc x) := by
  have hi := ((stK x).toAddSubgroup.toSubgroup).index_map_of_injective
    (f := (SemidirectProduct.inl : Multiplicative N →* FF)) SemidirectProduct.inl_injective
  calc
    (MulAction.stabilizer FF x.1).index =
        ((stK x).toAddSubgroup.toSubgroup.map
          (SemidirectProduct.inl : Multiplicative N →* FF)).index :=
      congrArg (fun S : Subgroup FF ↦ S.index) (firstFamilyStabilizer_eq_map m k h p hp hpk r hr x)
    _ = (stK x).toAddSubgroup.toSubgroup.index *
        (SemidirectProduct.inl : Multiplicative N →* FF).range.index := hi
    _ = k^2 * P^(rc x) := by
      rw [firstFamilyStabilizerKernel_index, firstFamilyVectorSubgroup_index, mul_comm]


/-- For [an irreducible unitary representation π of the first-family group](hyp:π) and
[a nonzero complex vector x with k coordinates](hyp:x), if [π lies over the character
associated with x](hyp:hx), then [its complex
dimension is k² times p raised to the stabilizer-kernel codimension of x](goal). -/
lemma firstFamily_irreducible_finrank_of_liesOver
    (π : GroupIrreducibleRepresentation (firstFamilyGroup m k h p hp hpk r hr))
    (x : {x : Fin k → ℂ // x ≠ 0})
    (hx : liesOver (Multiplicative (Fin k → ℂ)) FF ga π (complexCharacterIdentification k x.1)) :
    Module.finrank ℂ π.1.H = k^2 * P^(rc x) := by
  obtain ⟨ρ, U, hU⟩ := littleGroup_exhaustion_of_liesOver
    (Multiplicative (Fin k → ℂ)) FF ga π (complexCharacterIdentification k x.1) hx
  let S := semidirectStabilizer (Multiplicative (Fin k → ℂ)) FF ga
    (complexCharacterIdentification k x.1)
  have hS : S = MulAction.stabilizer FF x.1 :=
    firstFamilyCharacterStabilizer m k h p hp hpk r hr x.1
  have hcomm : ∀ a b : S, a*b=b*a := by
    intro a b
    have ha : a.1 ∈ MulAction.stabilizer FF x.1 := by rw [← hS]; exact a.2
    have hb : b.1 ∈ MulAction.stabilizer FF x.1 := by rw [← hS]; exact b.2
    apply Subtype.ext
    exact congrArg (fun c : MulAction.stabilizer FF x.1 ↦ c.1)
      ((firstFamily_stabilizer_le_vectorGroup m k h p hp hpk r hr x.1
      x.2).2 ⟨a.1, ha⟩ ⟨b.1, hb⟩)
  let : CommGroup S := { (inferInstance : Group S) with mul_comm := hcomm }
  let : FiniteDimensional ℂ ρ.1.H := finiteGroupUnitary_finiteDimensional ρ.1 ρ.2
  have hρdim : Module.finrank ℂ ρ.1.H = 1 := abelian_irreducible_finrank_eq_one ρ
  have hdim := U.toLinearEquiv.finrank_eq
  change Module.finrank ℂ (inducedCovariantSpace FF S ρ.1) = Module.finrank ℂ π.1.H at hdim
  rw [inducedCovariantSpace_finrank, hρdim, mul_one] at hdim
  exact hdim.symm.trans ((congrArg (fun T : Subgroup FF ↦ T.index) hS).trans
    (firstFamilyStabilizer_index m k h p hp hpk r hr x))

end Papers.PedersenFellMooreRanks



