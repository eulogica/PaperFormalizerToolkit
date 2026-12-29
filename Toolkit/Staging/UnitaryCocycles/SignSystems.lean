module

public import Toolkit.Staging.UnitaryCocycles.Representation
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Algebra.Group.Shrink

/-!
# Existence of sign systems

Let a countable group G act by Borel automorphisms on a space X with a countably generated
σ-algebra. There is a countable G-invariant algebra of sets that generates the σ-algebra. The
functions from X to {1, −1} that are 1 on a set of the algebra and −1 elsewhere form a countable
sign system for the action. Every element of this group has square 1, so the group is locally
finite.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.UnitaryCocycles

open MeasureTheory

universe u w

variable {G : Type w} {X : Type u} [Group G] [mX : MeasurableSpace X] [MulAction G X]

/-- [The sign function of a set](goal): 1 on the set and −1 elsewhere. -/
noncomputable def signOf (A : Set X) (x : X) : ℤˣ :=
  haveI := Classical.dec (x ∈ A)
  if x ∈ A then 1 else -1

omit mX [MulAction G X] [Group G] in
theorem signOf_eq_one_iff (A : Set X) (x : X) : signOf A x = 1 ↔ x ∈ A := by
  unfold signOf
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]
    decide

omit mX [MulAction G X] [Group G] in
theorem setOf_signOf (A : Set X) : {x | signOf A x = 1} = A :=
  Set.ext (signOf_eq_one_iff A)

/-- [The group of the sign functions of the sets of an algebra](goal), for [an algebra of
sets](hyp:h). -/
def signGroup {𝒜 : Set (Set X)} (h : IsSetAlgebra 𝒜) : Subgroup (X → ℤˣ) where
  carrier := {n | {x | n x = 1} ∈ 𝒜}
  one_mem' := by
    have h1 : {x : X | (1 : X → ℤˣ) x = 1} = Set.univ := Set.eq_univ_of_forall fun _ ↦ rfl
    change {x : X | (1 : X → ℤˣ) x = 1} ∈ 𝒜
    rw [h1]
    exact h.univ_mem
  mul_mem' := by
    intro n m hn hm
    have h1 : {x | (n * m) x = 1} = ({x | n x = 1} ∩ {x | m x = 1}) ∪
        ({x | n x = 1}ᶜ ∩ {x | m x = 1}ᶜ) := by
      ext x
      change n x * m x = 1 ↔ (n x = 1 ∧ m x = 1) ∨ (¬ n x = 1 ∧ ¬ m x = 1)
      rcases Int.units_eq_one_or (n x) with h1 | h1 <;>
        rcases Int.units_eq_one_or (m x) with h2 | h2 <;> rw [h1, h2] <;> decide
    change {x | (n * m) x = 1} ∈ 𝒜
    rw [h1]
    exact h.union_mem (h.inter_mem hn hm) (h.inter_mem (h.compl_mem hn) (h.compl_mem hm))
  inv_mem' := by
    intro n hn
    have h1 : n⁻¹ = n := funext fun x ↦ Int.units_inv_eq_self (n x)
    rwa [h1]

omit mX in
theorem countable_signGroup {𝒜 : Set (Set X)} (h : IsSetAlgebra 𝒜) (hc : 𝒜.Countable) :
    Countable (signGroup h) := by
  have := hc.to_subtype
  refine Function.Injective.countable (f := fun n : signGroup h ↦
    (⟨{x | n.val x = 1}, n.property⟩ : 𝒜)) fun n m hnm ↦ Subtype.ext (funext fun x ↦ ?_)
  have h1 : n.val x = 1 ↔ m.val x = 1 := Set.ext_iff.mp (congrArg Subtype.val hnm) x
  rcases Int.units_eq_one_or (n.val x) with h2 | h2
  · rw [h2, h1.mp h2]
  · rcases Int.units_eq_one_or (m.val x) with h3 | h3
    · rw [h3, h1.mpr h3]
    · rw [h2, h3]

/-- [The action of a group on the sign functions of an invariant algebra of sets](goal). -/
def signAction {𝒜 : Set (Set X)} (h : IsSetAlgebra 𝒜)
    (hG : ∀ (g : G), ∀ A ∈ 𝒜, (g • ·) ⁻¹' A ∈ 𝒜) : G →* MulAut (signGroup h) where
  toFun g :=
    { toFun := fun n ↦ ⟨fun x ↦ n.val (g⁻¹ • x), hG g⁻¹ _ n.property⟩
      invFun := fun n ↦ ⟨fun x ↦ n.val (g • x), hG g _ n.property⟩
      left_inv := fun n ↦ Subtype.ext (funext fun x ↦ by
        change n.val (g⁻¹ • g • x) = n.val x
        rw [inv_smul_smul])
      right_inv := fun n ↦ Subtype.ext (funext fun x ↦ by
        change n.val (g • g⁻¹ • x) = n.val x
        rw [smul_inv_smul])
      map_mul' := fun _ _ ↦ rfl }
  map_one' := by
    ext1 n
    refine Subtype.ext (funext fun x ↦ ?_)
    change n.val ((1 : G)⁻¹ • x) = n.val x
    rw [inv_one, one_smul]
  map_mul' g h := by
    ext1 n
    refine Subtype.ext (funext fun x ↦ ?_)
    change n.val ((g * h)⁻¹ • x) = n.val (h⁻¹ • g⁻¹ • x)
    rw [mul_inv_rev, mul_smul]

/-- [The sign system of an invariant algebra of sets](goal) that generates the σ-algebra. -/
def algebraSignSystem {𝒜 : Set (Set X)} (h : IsSetAlgebra 𝒜)
    (hG : ∀ (g : G), ∀ A ∈ 𝒜, (g • ·) ⁻¹' A ∈ 𝒜) (hgen : mX = MeasurableSpace.generateFrom 𝒜) :
    SignSystem G X (signGroup h) where
  sign := (signGroup h).subtype
  act := signAction h hG
  sign_act _ _ _ := rfl
  isPiSystem n m := by
    refine ⟨⟨signOf ({x | n.val x = 1} ∩ {x | m.val x = 1}), ?_⟩, setOf_signOf _⟩
    change {x | signOf _ x = 1} ∈ 𝒜
    rw [setOf_signOf]
    exact h.inter_mem n.property m.property
  generateFrom_eq := by
    refine hgen.trans (congrArg _ (Set.ext fun A ↦ ⟨fun hA ↦ ⟨⟨signOf A, ?_⟩, setOf_signOf A⟩, ?_⟩))
    · change {x | signOf A x = 1} ∈ 𝒜
      rwa [setOf_signOf]
    · rintro ⟨n, rfl⟩
      exact n.property

/-- [The sign system transported along an isomorphism of groups](goal). -/
def SignSystem.congr {N N' : Type*} [Group N] [Group N'] (S : SignSystem G X N) (e : N' ≃* N) :
    SignSystem G X N' where
  sign := S.sign.comp e.toMonoidHom
  act := (MulAut.congr e.symm).toMonoidHom.comp S.act
  sign_act g n x := by
    change S.sign (e (e.symm (S.act g (e n)))) x = _
    rw [MulEquiv.apply_symm_apply, S.sign_act]
    rfl
  isPiSystem n m := by
    obtain ⟨k, hk⟩ := S.isPiSystem (e n) (e m)
    refine ⟨e.symm k, ?_⟩
    change {x | S.sign (e (e.symm k)) x = 1} = _
    rw [MulEquiv.apply_symm_apply]
    exact hk
  generateFrom_eq := by
    refine S.generateFrom_eq.trans (congrArg _ ?_)
    exact (e.surjective.range_comp fun n ↦ {x | S.sign n x = 1}).symm

/-- **Existence of sign systems**: [an action of a countable group by Borel automorphisms on a space
with a countably generated σ-algebra has a countable sign system in which different elements give
different functions](goal). -/
theorem exists_signSystem (G : Type w) (X : Type u) [Group G] [Countable G]
    [mX : MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] [MulAction G X]
    [MeasurableConstSMul G X] : ∃ (N : Type) (_ : Group N) (_ : Countable N)
      (S : SignSystem G X N), Function.Injective S.sign := by
  -- the translates of a countable generating family
  let 𝒞 : Set (Set X) := ⋃ g : G, (fun A ↦ (g • ·) ⁻¹' A) ''
    MeasurableSpace.countableGeneratingSet X
  have h𝒞 : 𝒞.Countable := Set.countable_iUnion fun g ↦
    MeasurableSpace.countable_countableGeneratingSet.image _
  have hG𝒞 (g : G) (A : Set X) (hA : A ∈ 𝒞) : (g • ·) ⁻¹' A ∈ 𝒞 := by
    obtain ⟨h, B, hB, rfl⟩ := Set.mem_iUnion.mp hA
    refine Set.mem_iUnion.mpr ⟨h * g, B, hB, ?_⟩
    ext x
    simp only [Set.mem_preimage, mul_smul]
  have hgen : mX = MeasurableSpace.generateFrom 𝒞 := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · conv_lhs => rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := X)]
      refine MeasurableSpace.generateFrom_mono fun A hA ↦ Set.mem_iUnion.mpr ⟨1, A, hA, ?_⟩
      ext x
      simp only [Set.mem_preimage, one_smul]
    · intro A hA
      obtain ⟨g, B, hB, rfl⟩ := Set.mem_iUnion.mp hA
      exact measurable_const_smul g (MeasurableSpace.measurableSet_countableGeneratingSet hB)
  have h1 := isSetAlgebra_generateSetAlgebra (𝒜 := 𝒞)
  have h2 (g : G) (A : Set X) (hA : A ∈ generateSetAlgebra 𝒞) :
      (g • ·) ⁻¹' A ∈ generateSetAlgebra 𝒞 := by
    induction hA with
    | base A hA => exact self_subset_generateSetAlgebra (hG𝒞 g A hA)
    | empty => exact h1.empty_mem
    | compl A _ ih => exact h1.compl_mem ih
    | union A B _ _ ih ih' => exact h1.union_mem ih ih'
  have h3 := countable_signGroup h1 (countable_generateSetAlgebra h𝒞)
  let S : SignSystem G X (signGroup h1) :=
    algebraSignSystem h1 h2 (hgen.trans generateFrom_generateSetAlgebra_eq.symm)
  let e : Shrink.{0} (signGroup h1) ≃* signGroup h1 := Shrink.mulEquiv
  exact ⟨Shrink.{0} (signGroup h1), inferInstance, e.injective.countable, S.congr e,
    (Subgroup.subtype_injective _).comp e.injective⟩

/-- [A group of sign functions](hyp:hS) is locally finite: [every finite set lies in a finite
subgroup](goal). -/
theorem SignSystem.exists_finite_subgroup {N : Type*} [Group N] (S : SignSystem G X N)
    (hS : Function.Injective S.sign) (Q : Finset N) :
    ∃ F : Subgroup N, Finite F ∧ ∀ n ∈ Q, n ∈ F := by
  let _ : CommGroup N := { ‹Group N› with
    mul_comm := fun n m ↦ hS (by rw [map_mul, map_mul, mul_comm]) }
  have h1 (n : N) : n ^ 2 = 1 := hS (by
    rw [map_pow, map_one]
    exact funext fun x ↦ Int.units_sq _)
  have h2 : Group.FG (Subgroup.closure (Q : Set N)) := inferInstance
  refine ⟨Subgroup.closure Q, CommGroup.finite_of_fg_isMulTorsion _ fun n ↦ ?_,
    fun n hn ↦ Subgroup.subset_closure hn⟩
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, Subtype.ext (h1 n)⟩

end Toolkit.Foundations.Operator.UnitaryCocycles
