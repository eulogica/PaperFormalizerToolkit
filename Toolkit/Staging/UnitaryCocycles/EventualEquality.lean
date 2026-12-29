module

public import Toolkit.Staging.UnitaryCocycles.Representation
public import Toolkit.Staging.UnitaryCocycles.Shift

/-!
# Eventual equality as an orbit equivalence relation

The group of the finitely supported sequences of permutations of a set with two points acts on the
sequences of points. The orbit equivalence relation of this action is eventual equality, and the
action preserves the fair product measure. The group is locally finite.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.UnitaryCocycles

open MeasureTheory

/-- [The group of the flips](goal): the sequences of permutations of a two-point set that are
eventually trivial. -/
def flipGroup : Subgroup (ℕ → Equiv.Perm Bool) where
  carrier := {g | ∃ k, ∀ i, k ≤ i → g i = 1}
  one_mem' := ⟨0, fun _ _ ↦ rfl⟩
  mul_mem' := by
    rintro g h ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨max k l, fun i hi ↦ ?_⟩
    rw [Pi.mul_apply, hk i (le_of_max_le_left hi), hl i (le_of_max_le_right hi), one_mul]
  inv_mem' := by
    rintro g ⟨k, hk⟩
    exact ⟨k, fun i hi ↦ by rw [Pi.inv_apply, hk i hi, inv_one]⟩

/-- [The finite subgroup of the flips of the first k coordinates](goal). -/
def flipStage (k : ℕ) : Subgroup flipGroup where
  carrier := {g | ∀ i, k ≤ i → g.val i = 1}
  one_mem' := fun _ _ ↦ rfl
  mul_mem' := fun {g h} hg hh i hi ↦ by
    change g.val i * h.val i = 1
    rw [hg i hi, hh i hi, one_mul]
  inv_mem' := fun {g} hg i hi ↦ by
    change (g.val i)⁻¹ = 1
    rw [hg i hi, inv_one]

theorem finite_flipStage (k : ℕ) : Finite (flipStage k) := by
  refine Finite.of_injective (fun (g : flipStage k) (i : Fin k) ↦ g.val.val i) fun g h hgh ↦ ?_
  refine Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
  by_cases hi : i < k
  · exact congrFun hgh ⟨i, hi⟩
  · rw [g.property i (not_lt.mp hi), h.property i (not_lt.mp hi)]

theorem flipStage_mono {k l : ℕ} (h : k ≤ l) : flipStage k ≤ flipStage l :=
  fun _ hg i hi ↦ hg i (h.trans hi)

theorem exists_mem_flipStage (g : flipGroup) : ∃ k, g ∈ flipStage k := g.property

instance : Countable flipGroup := by
  refine Set.countable_univ_iff.mp ?_
  have h1 : (Set.univ : Set flipGroup) = ⋃ k, (flipStage k : Set flipGroup) := by
    ext g
    simpa using exists_mem_flipStage g
  rw [h1]
  exact Set.countable_iUnion fun k ↦ Set.countable_coe_iff.mp
    (@Finite.to_countable _ (finite_flipStage k))

theorem flip_smul_apply (g : flipGroup) (x : ℕ → Bool) (i : ℕ) : (g • x) i = g.val i (x i) := rfl

instance : MeasurableConstSMul flipGroup (ℕ → Bool) :=
  ⟨fun g ↦ measurable_pi_lambda _ fun i ↦
    (measurable_of_countable (g.val i)).comp (measurable_pi_apply i)⟩

instance : SMulInvariantMeasure flipGroup (ℕ → Bool) (Measure.infinitePi fun _ : ℕ ↦ fairCoin) := by
  refine ⟨fun g s hs ↦ ?_⟩
  have h1 : MeasurePreserving (fun x : ℕ → Bool ↦ g • x) (Measure.infinitePi fun _ : ℕ ↦ fairCoin)
      (Measure.infinitePi fun _ : ℕ ↦ fairCoin) := by
    refine ⟨measurable_const_smul g, ?_⟩
    have h2 := Measure.infinitePi_map_pi (fun _ : ℕ ↦ fairCoin)
      (f := fun i ↦ (g.val i : Bool → Bool)) fun _ ↦ measurable_of_countable _
    refine h2.trans ?_
    congr 1
    funext i
    exact (measurePreserving_perm_fairCoin (g.val i)).map_eq
  exact h1.measure_preimage hs.nullMeasurableSet

/-- [The orbit equivalence relation of the flips is eventual equality](goal). -/
theorem orbitPair_flipGroup_iff (x y : ℕ → Bool) :
    OrbitPair flipGroup x y ↔ ∃ N : ℕ, ∀ n, N ≤ n → x n = y n := by
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨k, hk⟩ := g.property
    exact ⟨k, fun n hn ↦ by rw [flip_smul_apply, hk n hn, Equiv.Perm.one_apply]⟩
  · rintro ⟨N, hN⟩
    refine ⟨⟨fun i ↦ Equiv.swap (x i) (y i), N, fun i hi ↦ ?_⟩, funext fun i ↦ ?_⟩
    · change Equiv.swap (x i) (y i) = 1
      rw [hN i hi, Equiv.swap_self]
      rfl
    · exact Equiv.swap_apply_left _ _

/-- [Every finite set of flips lies in a finite subgroup](goal). -/
theorem exists_finite_subgroup_flipGroup (Q : Finset flipGroup) :
    ∃ F : Subgroup flipGroup, Finite F ∧ ∀ g ∈ Q, g ∈ F := by
  choose k hk using exists_mem_flipStage
  exact ⟨flipStage (Q.sup k), finite_flipStage _,
    fun g hg ↦ flipStage_mono (Finset.le_sup hg) (hk g)⟩

end Toolkit.Foundations.Operator.UnitaryCocycles
