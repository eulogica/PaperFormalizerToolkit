module

public import Toolkit.Staging.UnitaryCocycles.EventualEquality
public import Toolkit.Staging.MeasurableFields.Generators

/-!
# Integrals of functions invariant under flips of coordinates

The space of the sequences of zeros and ones carries the fair product measure. If an integrable
function is invariant under the flips of the first k coordinates, then its integral over each
cylinder given by the first k coordinates is 2⁻ᵏ times its integral.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.UnitaryCocycles

open MeasureTheory Filter
open Toolkit.Foundations.Operator.MeasurableFields

universe v

/-- [The fair product measure on the sequences of zeros and ones](goal). -/
noncomputable abbrev cantorMeasure : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ fairCoin

/-- [Eventual equality of sequences](goal). -/
def EventuallyEqual (x y : ℕ → Bool) : Prop := ∃ N : ℕ, ∀ n, N ≤ n → x n = y n

/-- [The nontrivial permutation of the two points](goal). -/
def boolFlip : Equiv.Perm Bool := Function.Involutive.toPerm _ Bool.involutive_not

/-- [The flip of one coordinate](goal). -/
def flipAt (i : ℕ) : flipGroup :=
  ⟨Pi.mulSingle i boolFlip, i + 1, fun _ hj ↦ Pi.mulSingle_eq_of_ne (by omega) _⟩

theorem flipAt_smul_same (i : ℕ) (x : ℕ → Bool) : (flipAt i • x) i = !(x i) := by
  change (Pi.mulSingle i boolFlip : ℕ → Equiv.Perm Bool) i (x i) = _
  rw [Pi.mulSingle_eq_same]
  rfl

theorem flipAt_smul_of_ne {i j : ℕ} (h : j ≠ i) (x : ℕ → Bool) : (flipAt i • x) j = x j := by
  change (Pi.mulSingle i boolFlip : ℕ → Equiv.Perm Bool) j (x j) = _
  rw [Pi.mulSingle_eq_of_ne h]
  rfl

variable {K : Type v} [NormedAddCommGroup K] [NormedSpace ℂ K]

theorem measurableSet_coordinate (i : ℕ) (b : Bool) : MeasurableSet {x : ℕ → Bool | x i = b} :=
  measurableSet_eq_fun (measurable_pi_apply i) measurable_const

/-- If [an integrable function F](hyp:hF) and [a set A](hyp:hA,hAi) are [invariant under the flip of
coordinate i](hyp:hFi), then [the integral of F over the part of A with given coordinate i is half
the integral over A](goal). -/
theorem setIntegral_inter_coordinate {F : (ℕ → Bool) → K} (hF : Integrable F cantorMeasure) (i : ℕ)
    {A : Set (ℕ → Bool)} (hAi : ∀ x, flipAt i • x ∈ A ↔ x ∈ A)
    (hFi : ∀ᵐ x ∂cantorMeasure, F (flipAt i • x) = F x) (b : Bool) :
    ∫ x in A ∩ {x | x i = b}, F x ∂cantorMeasure = (2⁻¹ : ℂ) • ∫ x in A, F x ∂cantorMeasure := by
  have h1 : ∫ x in A ∩ {x | x i = !b}, F x ∂cantorMeasure =
      ∫ x in A ∩ {x | x i = b}, F x ∂cantorMeasure := by
    rw [← (measurePreserving_smul (flipAt i) cantorMeasure).setIntegral_preimage_emb
      (measurableEmbedding_const_smul (flipAt i)) F (A ∩ {x | x i = b})]
    have h2 : (fun x ↦ flipAt i • x) ⁻¹' (A ∩ {x | x i = b}) = A ∩ {x | x i = !b} := by
      ext x
      change (flipAt i • x ∈ A ∧ (flipAt i • x) i = b) ↔ x ∈ A ∧ x i = !b
      rw [hAi, flipAt_smul_same, Bool.not_eq_eq_eq_not]
    rw [h2]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hFi] with x hx using hx.symm
  have h2 : A \ {x | x i = b} = A ∩ {x | x i = !b} := by
    ext x
    change (x ∈ A ∧ ¬ x i = b) ↔ x ∈ A ∧ x i = !b
    rw [Bool.eq_not]
  have h3 := integral_inter_add_sdiff (s := A) (measurableSet_coordinate i b)
    (hF.integrableOn (s := A))
  rw [h2, h1] at h3
  rw [← h3]
  module

/-- [The cylinder of the sequences that agree with a in the first k coordinates](goal). -/
def initialCylinder (a : ℕ → Bool) (k : ℕ) : Set (ℕ → Bool) := {x | ∀ i, i < k → x i = a i}

theorem initialCylinder_zero (a : ℕ → Bool) : initialCylinder a 0 = Set.univ :=
  Set.eq_univ_of_forall fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _)

theorem initialCylinder_succ (a : ℕ → Bool) (k : ℕ) :
    initialCylinder a (k + 1) = initialCylinder a k ∩ {x | x k = a k} := by
  ext x
  refine ⟨fun h ↦ ⟨fun i hi ↦ h i (hi.trans (Nat.lt_succ_self k)), h k (Nat.lt_succ_self k)⟩,
    fun h i hi ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
  · exact h.1 i h1
  · exact h.2

theorem measurableSet_initialCylinder (a : ℕ → Bool) (k : ℕ) :
    MeasurableSet (initialCylinder a k) := by
  induction k with
  | zero => rw [initialCylinder_zero]; exact .univ
  | succ k ih => rw [initialCylinder_succ]; exact ih.inter (measurableSet_coordinate k _)

theorem flipAt_smul_mem_initialCylinder (a : ℕ → Bool) (k : ℕ) (x : ℕ → Bool) :
    flipAt k • x ∈ initialCylinder a k ↔ x ∈ initialCylinder a k := by
  refine forall₂_congr fun i hi ↦ ?_
  rw [flipAt_smul_of_ne hi.ne]

/-- [The integral over a cylinder of a function that is invariant under the flips of the first k
coordinates](goal), for [an integrable function F](hyp:hF,hFi). -/
theorem setIntegral_initialCylinder {F : (ℕ → Bool) → K} (hF : Integrable F cantorMeasure) {k : ℕ}
    (hFi : ∀ i < k, ∀ᵐ x ∂cantorMeasure, F (flipAt i • x) = F x) (a : ℕ → Bool) :
    ∫ x in initialCylinder a k, F x ∂cantorMeasure =
      ((2⁻¹ : ℂ) ^ k) • ∫ x, F x ∂cantorMeasure := by
  have h1 (j : ℕ) (hj : j ≤ k) : ∫ x in initialCylinder a j, F x ∂cantorMeasure =
      ((2⁻¹ : ℂ) ^ j) • ∫ x, F x ∂cantorMeasure := by
    induction j with
    | zero => rw [initialCylinder_zero, setIntegral_univ, pow_zero, one_smul]
    | succ j ih =>
      rw [initialCylinder_succ, setIntegral_inter_coordinate hF j
        (flipAt_smul_mem_initialCylinder a j) (hFi j hj), ih (Nat.le_of_succ_le hj), smul_smul,
        ← pow_succ']
  exact h1 k le_rfl

theorem isPiSystem_initialCylinder :
    IsPiSystem (Set.range fun p : (ℕ → Bool) × ℕ ↦ initialCylinder p.1 p.2) := by
  rintro _ ⟨⟨a, k⟩, rfl⟩ _ ⟨⟨b, l⟩, rfl⟩ ⟨z, hz1, hz2⟩
  refine ⟨⟨z, max k l⟩, ?_⟩
  ext x
  constructor
  · intro h
    exact ⟨fun i hi ↦ (h i (lt_max_of_lt_left hi)).trans (hz1 i hi),
      fun i hi ↦ (h i (lt_max_of_lt_right hi)).trans (hz2 i hi)⟩
  · rintro ⟨h1, h2⟩ i hi
    rcases lt_max_iff.mp hi with h | h
    · exact (h1 i h).trans (hz1 i h).symm
    · exact (h2 i h).trans (hz2 i h).symm

theorem generateFrom_initialCylinder : (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) =
    MeasurableSpace.generateFrom (Set.range fun p : (ℕ → Bool) × ℕ ↦ initialCylinder p.1 p.2) := by
  refine le_antisymm (iSup_le fun i ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
  · rw [← measurable_iff_comap_le]
    let _ : MeasurableSpace (ℕ → Bool) := MeasurableSpace.generateFrom
      (Set.range fun p : (ℕ → Bool) × ℕ ↦ initialCylinder p.1 p.2)
    refine measurable_to_bool ?_
    let e (z : Fin (i + 1) → Bool) (j : ℕ) : Bool := if hj : j < i + 1 then z ⟨j, hj⟩ else false
    have h1 : (fun x : ℕ → Bool ↦ x i) ⁻¹' {true} =
        ⋃ z : {z : Fin (i + 1) → Bool // e z i = true}, initialCylinder (e z) (i + 1) := by
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · intro h
        have h2 : ∀ j, j < i + 1 → x j = e (fun j ↦ x j) j := fun j hj ↦ by
          simp only [e, dif_pos hj]
        exact ⟨⟨fun j ↦ x j, (h2 i (Nat.lt_succ_self i)).symm.trans h⟩, h2⟩
      · rintro ⟨z, hz⟩
        exact (hz i (Nat.lt_succ_self i)).trans z.property
    change MeasurableSet ((fun x : ℕ → Bool ↦ x i) ⁻¹' {true})
    rw [h1]
    exact MeasurableSet.iUnion fun z ↦
      MeasurableSpace.measurableSet_generateFrom ⟨⟨e z, i + 1⟩, rfl⟩
  · rintro _ ⟨⟨a, k⟩, rfl⟩
    exact measurableSet_initialCylinder a k

/-- [An integrable function F](hyp:hF) whose [integral over each cylinder is the integral of a
constant](hyp:h) [is equal to the constant almost everywhere](goal). -/
theorem ae_eq_const_of_setIntegral_initialCylinder [CompleteSpace K] {F : (ℕ → Bool) → K}
    (hF : Integrable F cantorMeasure) {c : K}
    (h : ∀ a k, ∫ x in initialCylinder a k, F x ∂cantorMeasure = ((2⁻¹ : ℂ) ^ k) • c) :
    ∀ᵐ x ∂cantorMeasure, F x = c := by
  refine hF.ae_eq_of_forall_setIntegral_eq _ (fun _ ↦ c) (integrable_const c) fun s hs _ ↦ ?_
  refine setIntegral_eq_of_generateFrom generateFrom_initialCylinder isPiSystem_initialCylinder
    ⟨⟨fun _ ↦ false, 0⟩, initialCylinder_zero _⟩ hF (integrable_const c) ?_ hs
  rintro _ ⟨⟨a, k⟩, rfl⟩
  refine (h a k).trans ?_
  have h1 := setIntegral_initialCylinder (F := fun _ ↦ c) (k := k) (integrable_const c)
    (fun _ _ ↦ .of_forall fun _ ↦ rfl) a
  have h2 : ∫ _, c ∂cantorMeasure = c := by rw [integral_const, probReal_univ, one_smul]
  rw [h2] at h1
  exact h1.symm

end Toolkit.Foundations.Operator.UnitaryCocycles
