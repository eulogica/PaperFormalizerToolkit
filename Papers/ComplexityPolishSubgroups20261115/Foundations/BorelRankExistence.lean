module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelHierarchy
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Actual existence of countable Borel ranks and the least fractional membership index

The nonemptiness needed by the minimum definition is proved from Borel measurability by
induction on opens, complements and countable unions. No rank-existence or classification
axiom is added. Cumulative monotonicity and the converse order/membership implication remain
separate obligations; they are not inferred merely from the existence of a minimum.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set
open scoped Ordinal Cardinal

namespace BorelHierarchy

universe u

variable (X : Type u) [TopologicalSpace X]

/-- Complementation raises any positive additive level to any strictly larger level. -/
theorem IsSigma.compl_at {α β : Ordinal.{0}} {A : Set X}
    (h : IsSigma X α A) (hα : 0 < α) (hαβ : α < β) : IsSigma X β Aᶜ := by
  have hh : IsSigma X β (⋃ _ : ℕ, Aᶜ) :=
    IsSigma.lowerUnion (fun _ ↦ α) (fun _ ↦ Aᶜ) (fun _ ↦ ⟨hα, hαβ⟩)
      (fun _ ↦ by simpa only [compl_compl] using h)
  simpa only [iUnion_const] using hh

/-- Actual membership in an additive class at some positive countable ordinal. -/
def HasCountableRank (A : Set X) : Prop :=
  ∃ α : CountableOrdinal, 0 < α.val ∧ IsSigma X α.val A

theorem hasCountableRank_of_isOpen {A : Set X} (hA : IsOpen A) :
    HasCountableRank X A :=
  ⟨CountableOrdinal.one, zero_lt_one, IsSigma.openSet hA⟩

theorem HasCountableRank.compl {A : Set X} (hA : HasCountableRank X A) :
    HasCountableRank X Aᶜ := by
  obtain ⟨α, hα, hA⟩ := hA
  refine ⟨CountableOrdinal.succ α, ?_, ?_⟩
  · change 0 < α.val + 1
    exact lt_of_le_of_lt (show 0 ≤ α.val from bot_le) (lt_add_one α.val)
  · exact IsSigma.compl_at X hA hα (lt_add_one α.val)

/-- A countable union of countably ranked sets has an actual countable rank. -/
theorem hasCountableRank_iUnion (A : ℕ → Set X)
    (hA : ∀ n, HasCountableRank X (A n)) : HasCountableRank X (⋃ n, A n) := by
  classical
  let α (n : ℕ) : CountableOrdinal := Classical.choose (hA n)
  have hα (n : ℕ) : 0 < (α n).val ∧ IsSigma X (α n).val (A n) :=
    Classical.choose_spec (hA n)
  let ρ (n : ℕ) : Ordinal.{0} := (α n).val + 1
  have hρcount (n : ℕ) : ρ n < ω₁ :=
    CountableOrdinal.add_lt_omega_one (α n).property CountableOrdinal.one.property
  have hρpos (n : ℕ) : 0 < ρ n :=
    lt_of_le_of_lt (show 0 ≤ (α n).val from bot_le) (lt_add_one (α n).val)
  let δ : CountableOrdinal :=
    ⟨⨆ n, ρ n + 1, Ordinal.iSup_lt_omega_one fun n ↦
      CountableOrdinal.add_lt_omega_one (hρcount n) CountableOrdinal.one.property⟩
  have hρδ (n : ℕ) : ρ n < δ.val := Ordinal.lt_iSup_add_one ρ n
  refine ⟨δ, (hρpos 0).trans (hρδ 0), ?_⟩
  exact IsSigma.lowerUnion ρ A (fun n ↦ ⟨hρpos n, hρδ n⟩)
    (fun n ↦ IsSigma.compl_at X (hα n).2 (hα n).1 (lt_add_one (α n).val))

variable [MeasurableSpace X] [BorelSpace X]

/-- Every Borel-measurable set has actual additive membership at a positive countable rank. -/
theorem hasCountableRank_of_measurable (A : Set X) (hA : MeasurableSet A) :
    HasCountableRank X A := by
  exact MeasurableSet.induction_on_open
    (C := fun A _ ↦ HasCountableRank X A)
    (fun U hU ↦ hasCountableRank_of_isOpen X hU)
    (fun t _ ht ↦ HasCountableRank.compl X ht)
    (fun f _ _ hf ↦ hasCountableRank_iUnion X f hf) A hA

end BorelHierarchy

namespace FractionalOrdinal

universe u

variable (X : Type u) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Every Borel set belongs to an actual cumulative class in the fractional table. -/
theorem exists_cumulative_of_measurable (A : Set X) (hA : MeasurableSet A) :
    ∃ ξ : FractionalOrdinal, Cumulative X ξ A := by
  obtain ⟨α, hα, hSigma⟩ := BorelHierarchy.hasCountableRank_of_measurable X A hA
  let σ := CountableOrdinal.succ α
  have hσ : ∃ β : Ordinal.{0}, σ.val = β + 1 := ⟨α.val, rfl⟩
  refine ⟨whole σ, (cumulative_whole_of_successor X σ hσ A).mpr ?_⟩
  apply BorelHierarchy.IsSigma.compl_at X hSigma hα
  change α.val < 1 + (α.val + 1) + 1
  have hm : α.val + 1 ≤ 1 + (α.val + 1) := le_add_self
  exact (lt_add_one α.val).trans_le (hm.trans (le_of_lt (lt_add_one _)))

/-- The actual membership set, not a postulated abstract family, has a least element. -/
theorem exists_isLeast_cumulative (A : Set X) (hA : MeasurableSet A) :
    ∃ ξ, IsLeast {η : FractionalOrdinal | Cumulative X η A} ξ :=
  exists_isLeast _ (exists_cumulative_of_measurable X A hA)

/-- The draft's least fractional Borel index. Its existence is proved above. -/
noncomputable def borelIndex (A : Set X) (hA : MeasurableSet A) : FractionalOrdinal :=
  Classical.choose (exists_isLeast_cumulative X A hA)

theorem borelIndex_isLeast (A : Set X) (hA : MeasurableSet A) :
    IsLeast {η : FractionalOrdinal | Cumulative X η A} (borelIndex X A hA) :=
  Classical.choose_spec (exists_isLeast_cumulative X A hA)

theorem cumulative_borelIndex (A : Set X) (hA : MeasurableSet A) :
    Cumulative X (borelIndex X A hA) A :=
  (borelIndex_isLeast X A hA).1

/-- The forward minimum bound; its converse additionally requires cumulative monotonicity. -/
theorem borelIndex_le_of_cumulative (A : Set X) (hA : MeasurableSet A)
    {ξ : FractionalOrdinal} (hξ : Cumulative X ξ A) : borelIndex X A hA ≤ ξ :=
  (borelIndex_isLeast X A hA).2 hξ

omit [MeasurableSpace X] [BorelSpace X] in
/-- At a least lower-half index, the new sets are Sigma but not Pi at that level. This
particular exactness fact is valid for arbitrary Borel sets, without a subgroup theorem. -/
theorem sigma_not_pi_of_isLeast_lower (σ : CountableOrdinal) (hσ) (A : Set X)
    (hleast : IsLeast {ξ | Cumulative X ξ A} (lower σ hσ)) :
    BorelHierarchy.IsSigma X (1 + σ.val + 1) A ∧
      ¬BorelHierarchy.IsPi X (1 + σ.val + 1) A := by
  have hnotPi : ¬BorelHierarchy.IsPi X (1 + σ.val + 1) A := by
    intro hPi
    have hwhole : Cumulative X (whole σ) A :=
      (cumulative_whole_of_successor X σ hσ A).mpr hPi
    exact (not_le_of_gt (whole_lt_lower σ hσ)) (hleast.2 hwhole)
  exact ⟨((cumulative_lower X σ hσ A).mp hleast.1).resolve_left hnotPi, hnotPi⟩

/-- A tag3 index is exactly the actual upper-half constructor at its actual base. -/
theorem eq_upper_of_tag_three {ξ : FractionalOrdinal} (h : tag ξ = 3) :
    ξ = upper (base ξ) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact h

/-- Exactly the excluded repeated successor upper-half indices are removed. -/
def IsDeltaIndex (ξ : FractionalOrdinal) : Prop :=
  ¬(tag ξ = 3 ∧ HasSuccessorBase ξ)

theorem borelIndex_isDeltaIndex (A : Set X) (hA : MeasurableSet A) :
    IsDeltaIndex (borelIndex X A hA) := by
  rintro ⟨htag, hsucc⟩
  have hleast := borelIndex_isLeast X A hA
  have heq := eq_upper_of_tag_three htag
  have hu : IsLeast {ξ | Cumulative X ξ A} (upper (base (borelIndex X A hA))) := by
    rw [← heq]
    exact hleast
  exact not_isLeast_upper_of_successor X _ hsucc A hu

#check BorelHierarchy.hasCountableRank_of_measurable
#check exists_cumulative_of_measurable
#check borelIndex
#check borelIndex_isLeast
#check borelIndex_isDeltaIndex
#print axioms BorelHierarchy.IsSigma.compl_at
#print axioms BorelHierarchy.hasCountableRank_iUnion
#print axioms BorelHierarchy.hasCountableRank_of_measurable
#print axioms exists_cumulative_of_measurable
#print axioms borelIndex_isLeast
#print axioms sigma_not_pi_of_isLeast_lower
#print axioms borelIndex_isDeltaIndex

end FractionalOrdinal

end Papers.ComplexityPolishSubgroups20261115
