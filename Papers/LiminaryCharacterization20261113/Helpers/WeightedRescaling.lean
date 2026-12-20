module

public import Papers.LiminaryCharacterization20261113.Helpers.SupportInvariants

/-! # Injective rescaling of dimension weights

The topological step of matrix amplification: an injective change of weight values
preserves relative local constancy, all derivative stages, and point orders.
-/

public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set

variable {X : Type u} [TopologicalSpace X]

-- @node: localConstancyLocus_injective_reweight
/-- If [the transformation of weight values is injective](hyp:hf), then
[applying it preserves the set of points where the weight is locally constant relative
to any chosen subset](goal). -/
lemma localConstancyLocus_injective_reweight (w : X → ℕ∞) (f : ℕ∞ → ℕ∞)
    (hf : Function.Injective f) (Y : Set X) :
    localConstancyLocus (f ∘ w) Y = localConstancyLocus w Y := by
  ext x
  constructor
  · rintro ⟨hx, hloc⟩
    exact ⟨hx, hloc.mono fun _ h ↦ hf h⟩
  · rintro ⟨hx, hloc⟩
    exact ⟨hx, hloc.mono fun _ h ↦ congrArg f h⟩

-- @node: weightDerivative_injective_reweight
/-- If [the transformation of weight values is injective](hyp:hf), then
[applying it leaves the stage-α derivative unchanged](goal). -/
lemma weightDerivative_injective_reweight (w : X → ℕ∞) (f : ℕ∞ → ℕ∞)
    (hf : Function.Injective f) (α : Ordinal.{u}) :
    weightDerivative (f ∘ w) α = weightDerivative w α := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [weightDerivative_zero, weightDerivative_zero]
  | add_one α ih =>
    rw [weightDerivative_succ, weightDerivative_succ, ih,
      localConstancyLocus_injective_reweight w f hf]
  | limit α hα ih =>
    rw [weightDerivative_limit _ _ hα, weightDerivative_limit _ _ hα]
    exact iInter_congr fun β ↦ ih β.1 β.2

-- @node: weightStratum_injective_reweight
/-- If [the transformation of weight values is injective](hyp:hf), then
[applying it leaves the stage-α stratum unchanged](goal). -/
lemma weightStratum_injective_reweight (w : X → ℕ∞) (f : ℕ∞ → ℕ∞)
    (hf : Function.Injective f) (α : Ordinal.{u}) :
    weightStratum (f ∘ w) α = weightStratum w α := by
  simp only [weightStratum, weightDerivative_injective_reweight w f hf]

-- @node: pointOrder_injective_reweight
/-- If [the transformation of weight values is injective](hyp:hf), then
[applying it preserves the order of the chosen point](goal). -/
lemma pointOrder_injective_reweight (w : X → ℕ∞) (f : ℕ∞ → ℕ∞)
    (hf : Function.Injective f) (x : X) : pointOrder (f ∘ w) x = pointOrder w x := by
  simp only [pointOrder, weightStratum_injective_reweight w f hf]

-- @node: spaceLength_injective_reweight
/-- If [the transformation of weight values is injective](hyp:hf) and
[maps zero to zero](hyp:hzero), then [applying it preserves the space's length](goal). -/
lemma spaceLength_injective_reweight (w : X → ℕ∞) (f : ℕ∞ → ℕ∞)
    (hf : Function.Injective f) (hzero : f 0 = 0) : spaceLength (f ∘ w) = spaceLength w := by
  have hs : Function.support (f ∘ w) = Function.support w := by
    ext x
    change f (w x) ≠ 0 ↔ w x ≠ 0
    constructor
    · intro hx hw
      exact hx (hw ▸ hzero)
    · intro hx hw
      exact hx (hf (hw.trans hzero.symm))
  unfold spaceLength
  rw [hs]
  congr 1
  ext α
  change weightDerivative (f ∘ (fun x : Function.support w ↦ w x.1)) α = ∅ ↔ _
  rw [weightDerivative_injective_reweight _ f hf]
  rfl

-- @node: enat_nat_mul_injective
/-- If [the natural-number multiplier d is at least one](hyp:hd), then
[multiplication by d is injective on the natural numbers extended by infinity](goal). -/
lemma enat_nat_mul_injective (d : ℕ) (hd : 1 ≤ d) :
    Function.Injective (fun n : ℕ∞ ↦ (d : ℕ∞) * n) := by
  intro x y h
  change (d : ℕ∞) * x = (d : ℕ∞) * y at h
  cases x with
  | top =>
    cases y with
    | top => rfl
    | coe y =>
      have hd0 : (d : ℕ∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
      rw [ENat.mul_top hd0, ← ENat.natCast_mul] at h
      exact False.elim ((ENat.natCast_ne_top (d * y)) h.symm)
  | coe x =>
    cases y with
    | top =>
      have hd0 : (d : ℕ∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
      rw [ENat.mul_top hd0, ← ENat.natCast_mul] at h
      exact False.elim ((ENat.natCast_ne_top (d * x)) h)
    | coe y =>
      have hnat : d * x = d * y := by exact_mod_cast h
      exact congrArg (fun n : ℕ ↦ (n : ℕ∞)) (Nat.eq_of_mul_eq_mul_left hd hnat)

-- @node: weightDerivative_nat_mul
/-- If [the natural-number multiplier d is at least one](hyp:hd), then
[multiplying every weight by d leaves the stage-α derivative unchanged](goal). -/
lemma weightDerivative_nat_mul (w : X → ℕ∞) (d : ℕ) (hd : 1 ≤ d)
    (α : Ordinal.{u}) :
    weightDerivative (fun x ↦ (d : ℕ∞) * w x) α = weightDerivative w α :=
  weightDerivative_injective_reweight w _ (enat_nat_mul_injective d hd) α

-- @node: spaceLength_nat_mul
/-- If [the natural-number multiplier d is at least one](hyp:hd), then
[multiplying every weight by d preserves the space's length](goal). -/
lemma spaceLength_nat_mul (w : X → ℕ∞) (d : ℕ) (hd : 1 ≤ d) :
    spaceLength (fun x ↦ (d : ℕ∞) * w x) = spaceLength w :=
  spaceLength_injective_reweight w _ (enat_nat_mul_injective d hd) (mul_zero _)

-- @node: spaceLength_homeomorph
/-- [Transporting a weight along a homeomorphism preserves the space's length](goal). -/
lemma spaceLength_homeomorph {Z : Type u} [TopologicalSpace Z]
    (w : X → ℕ∞) (e : Z ≃ₜ X) : spaceLength (w ∘ e) = spaceLength w :=
  spaceLength_eq_of_support_homeomorph w (w ∘ e)
    (e.subtype (fun _ ↦ Iff.rfl)) (fun _ ↦ rfl)

-- @node: weightDerivative_image_nat_mul_homeomorph
/-- If [the natural-number multiplier d is at least one](hyp:hd) and [the new weight is d
times the original weight transported along the homeomorphism](hyp:hv), then
[the homeomorphism maps the new stage-α derivative exactly onto the original stage-α
derivative](goal). -/
lemma weightDerivative_image_nat_mul_homeomorph {Z : Type u} [TopologicalSpace Z]
    (w : X → ℕ∞) (v : Z → ℕ∞) (e : Z ≃ₜ X) (d : ℕ) (hd : 1 ≤ d)
    (hv : ∀ z, v z = (d : ℕ∞) * w (e z)) (α : Ordinal.{u}) :
    e '' weightDerivative v α = weightDerivative w α := by
  have heq : v = (fun x ↦ (d : ℕ∞) * w x) ∘ e := funext hv
  rw [heq, weightDerivative_homeomorph_preimage, weightDerivative_nat_mul w d hd]
  exact Set.image_preimage_eq _ e.surjective

-- @node: spaceLength_nat_mul_homeomorph
/-- If [the natural-number multiplier d is at least one](hyp:hd) and [the new weight is d
times the original weight transported along the homeomorphism](hyp:hv), then
[the two weighted spaces have equal lengths](goal). -/
lemma spaceLength_nat_mul_homeomorph {Z : Type u} [TopologicalSpace Z]
    (w : X → ℕ∞) (v : Z → ℕ∞) (e : Z ≃ₜ X) (d : ℕ) (hd : 1 ≤ d)
    (hv : ∀ z, v z = (d : ℕ∞) * w (e z)) : spaceLength v = spaceLength w := by
  have heq : v = (fun x ↦ (d : ℕ∞) * w x) ∘ e := funext hv
  rw [heq, spaceLength_homeomorph, spaceLength_nat_mul w d hd]

-- @node: lastStratumRank_nat_mul_of_isGreatest
/-- If [the natural-number multiplier d is at least one](hyp:hd) and [the weights on the
stage-α stratum have an attained maximum equal to the natural number m](hyp:hm), then
[after multiplying all weights by d, the last-stratum rank at stage α is ω · α + d · m](goal). -/
lemma lastStratumRank_nat_mul_of_isGreatest (w : X → ℕ∞) (d : ℕ) (hd : 1 ≤ d)
    (α : Ordinal.{u}) (m : ℕ)
    (hm : IsGreatest (w '' weightStratum w α) (m : ℕ∞)) :
    lastStratumRank (fun x ↦ (d : ℕ∞) * w x) α = omegaMul α + (d * m : ℕ) := by
  have hs : weightStratum (fun x ↦ (d : ℕ∞) * w x) α = weightStratum w α :=
    weightStratum_injective_reweight w _ (enat_nat_mul_injective d hd) α
  unfold lastStratumRank
  rw [hs]
  congr 1
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro x
    have hx : w x.1 ≤ (m : ℕ∞) := hm.2 ⟨x.1, x.2, rfl⟩
    have hnat : (w x.1).toNat ≤ m := ENat.toNat_le_of_le_natCast hx
    simp only [ENat.toNat_mul, ENat.toNat_natCast]
    exact_mod_cast Nat.mul_le_mul_left d hnat
  · obtain ⟨x, hx, hxm⟩ := hm.1
    have hval : (((d : ℕ∞) * w x).toNat : Ordinal.{u}) = (d * m : ℕ) := by
      rw [hxm, ← ENat.natCast_mul, ENat.toNat_natCast]
    rw [← hval]
    exact Ordinal.le_iSup _ (⟨x, hx⟩ : weightStratum w α)

end Papers.LiminaryCharacterization20261113
