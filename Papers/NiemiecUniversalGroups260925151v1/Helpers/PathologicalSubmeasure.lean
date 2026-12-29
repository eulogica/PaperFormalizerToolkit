module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.SubmeasurePrimitives
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.Data.Fintype.Powerset

/-! An explicit nonzero pathological submeasure on a countable Boolean algebra. -/

@[expose] public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u
open MeasureTheory
open scoped NNReal

namespace Pathological

/-- For [a natural number](hyp:m), the [finite factor](goal) consists of the subsets with one more
element than the number inside a set with twice as many elements. -/
abbrev Factor (m : ℕ) : Type := {s : Finset (Fin (2 * (m + 1))) // s.card = m + 1}

/-- The [sample space](goal) is the product of all finite factors. -/
abbrev Sample : Type u := ULift.{u} (∀ m, Factor m)

/-- The [index set of the basic events](goal) consists of a factor and a point of its ground
set. -/
abbrev Index : Type := Σ m : ℕ, Fin (2 * (m + 1))

/-- For [an index](hyp:p), the [basic event](goal) says that the subset chosen in the given
factor misses the given point. -/
def event (p : Index) : Set Sample.{u} := {x | p.2 ∉ (x.down p.1).1}

/-- The [weight](goal) of [an index](hyp:p) is the inverse of its factor number increased by
two. -/
noncomputable def weight (p : Index) : ℝ≥0 := ((p.1 : ℝ≥0) + 2)⁻¹

/-- The [cost of a set](goal) is the least total weight of a finite family of basic events that
covers [the set](hyp:E). -/
noncomputable def cost (E : Set Sample.{u}) : ℝ≥0 :=
  sInf {c | ∃ F : Finset Index, E ⊆ ⋃ p ∈ F, event p ∧ c = ∑ p ∈ F, weight p}

/-- [Every set is covered by finitely many basic events](goal). -/
lemma cost_set_nonempty (E : Set Sample.{u}) :
    {c | ∃ F : Finset Index, E ⊆ ⋃ p ∈ F, event p ∧ c = ∑ p ∈ F, weight p}.Nonempty := by
  refine ⟨_, Finset.univ.map ⟨fun i : Fin (2 * (0 + 1)) ↦ (⟨0, i⟩ : Index),
    fun i j h ↦ by simpa using h⟩, fun x _ ↦ ?_, rfl⟩
  have : ∃ i, i ∉ (x.down 0).1 := by
    by_contra hcon
    push Not at hcon
    have h1 := (x.down 0).2
    rw [Finset.eq_univ_iff_forall.mpr hcon, Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨i, hi⟩ := this
  simp only [Set.mem_iUnion]
  exact ⟨⟨0, i⟩, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩, hi⟩

/-- [The cost of a set is at most the total weight of any finite cover](goal). -/
lemma cost_le {E : Set Sample.{u}} {F : Finset Index} (h : E ⊆ ⋃ p ∈ F, event p) :
    cost E ≤ ∑ p ∈ F, weight p := csInf_le (OrderBot.bddBelow _) ⟨F, h, rfl⟩

/-- [The empty set costs nothing](goal). -/
lemma cost_empty : cost (∅ : Set Sample.{u}) = 0 :=
  le_antisymm ((cost_le (F := ∅) (by simp)).trans (by simp)) zero_le

/-- [Larger sets cost more](goal). -/
lemma cost_mono {E E' : Set Sample.{u}} (h : E ⊆ E') : cost E ≤ cost E' :=
  le_csInf (cost_set_nonempty E') (by
    rintro _ ⟨F, hF, rfl⟩
    exact cost_le (h.trans hF))

/-- [The cost of a union is at most the sum of the costs](goal). -/
lemma cost_union_le (E E' : Set Sample.{u}) : cost (E ∪ E') ≤ cost E + cost E' := by
  classical
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨F, hF, rfl⟩, h1⟩ := exists_lt_of_csInf_lt (cost_set_nonempty E)
    (lt_add_of_pos_right (cost E) (half_pos hε))
  obtain ⟨_, ⟨F', hF', rfl⟩, h2⟩ := exists_lt_of_csInf_lt (cost_set_nonempty E')
    (lt_add_of_pos_right (cost E') (half_pos hε))
  have hcov : E ∪ E' ⊆ ⋃ p ∈ F ∪ F', event p := by
    rw [Finset.set_biUnion_union]
    exact Set.union_subset_union hF hF'
  calc cost (E ∪ E') ≤ ∑ p ∈ F ∪ F', weight p := cost_le hcov
    _ ≤ ∑ p ∈ F, weight p + ∑ p ∈ F', weight p := by
        rw [← Finset.sum_union_inter]
        exact le_self_add
    _ ≤ (cost E + ε / 2) + (cost E' + ε / 2) := add_le_add h1.le h2.le
    _ = cost E + cost E' + ε := by
        rw [add_add_add_comm, add_halves]

/-- [The whole space costs at least one](goal). -/
lemma one_le_cost_univ : 1 ≤ cost (Set.univ : Set Sample.{u}) := by
  classical
  refine le_csInf (cost_set_nonempty _) ?_
  rintro _ ⟨F, hF, rfl⟩
  by_contra hlt
  rw [not_le] at hlt
  let S (m : ℕ) : Finset (Fin (2 * (m + 1))) := {i | (⟨m, i⟩ : Index) ∈ F}
  have hS (m : ℕ) : (S m).card ≤ m + 1 := by
    by_contra hcon
    have h1 : ∑ i ∈ S m, weight ⟨m, i⟩ ≤ ∑ p ∈ F, weight p := by
      refine (Finset.sum_map (S m) ⟨fun i ↦ (⟨m, i⟩ : Index),
        fun i j h ↦ by simpa using h⟩ weight).symm.le.trans ?_
      refine Finset.sum_le_sum_of_subset fun p hp ↦ ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
      exact (Finset.mem_filter.mp hi).2
    have h2 : ∑ i ∈ S m, weight ⟨m, i⟩ = (S m).card * ((m : ℝ≥0) + 2)⁻¹ := by
      simp [weight]
    have h3 : (1 : ℝ≥0) ≤ (S m).card * ((m : ℝ≥0) + 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      have : m + 2 ≤ (S m).card := by omega
      exact_mod_cast this
    exact absurd hlt (not_lt.mpr (h3.trans (h2 ▸ h1)))
  have hex (m : ℕ) : ∃ s : Factor m, S m ⊆ s.1 := by
    obtain ⟨s, h1, h2⟩ := Finset.exists_superset_card_eq (hS m)
      (by rw [Fintype.card_fin]; omega)
    exact ⟨⟨s, h2⟩, h1⟩
  choose s hs using hex
  obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ (ULift.up s : Sample.{u})))
  exact hx (hs p.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))

/-- The [atomic events](goal) prescribe the subset chosen in one factor. -/
def atoms : Set (Set Sample.{u}) :=
  Set.range fun p : Σ m, Factor m ↦ {x : Sample.{u} | x.down p.1 = p.2}

/-- The [Boolean algebra of events](goal) is generated by the atomic events. -/
def algebra : BooleanSubalgebra (Set Sample.{u}) where
  carrier := generateSetAlgebra atoms
  supClosed' := fun _ ha _ hb ↦ isSetAlgebra_generateSetAlgebra.union_mem ha hb
  infClosed' := fun _ ha _ hb ↦ isSetAlgebra_generateSetAlgebra.inter_mem ha hb
  compl_mem' := fun ha ↦ isSetAlgebra_generateSetAlgebra.compl_mem ha
  bot_mem' := isSetAlgebra_generateSetAlgebra.empty_mem

/-- [The Boolean algebra of events is countable](goal). -/
instance : Countable algebra.{u} :=
  (countable_generateSetAlgebra (Set.countable_range _)).to_subtype

/-- [Every event that depends on one factor belongs to the algebra](goal). -/
lemma mem_algebra (m : ℕ) (S : Finset (Factor m)) :
    {x : Sample.{u} | x.down m ∈ S} ∈ algebra.{u} := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (BooleanSubalgebra.bot_mem : (⊥ : Set Sample.{u}) ∈ algebra.{u})
  | insert s S _ ih =>
    have h1 : {x : Sample.{u} | x.down m = s} ∈ algebra.{u} :=
      self_subset_generateSetAlgebra ⟨⟨m, s⟩, rfl⟩
    have : {x : Sample.{u} | x.down m ∈ insert s S} =
        {x : Sample.{u} | x.down m = s} ∪ {x : Sample.{u} | x.down m ∈ S} := by
      ext x
      simp
    rw [this]
    exact BooleanSubalgebra.sup_mem h1 ih

/-- For [a finite factor](hyp:m) and [a set of its elements](hyp:S), the [event](goal) says that
the element chosen in this factor belongs to the set. -/
def fiber (m : ℕ) (S : Finset (Factor m)) : algebra.{u} := ⟨_, mem_algebra m S⟩

/-- [A finitely additive function is the sum of its values on the atoms of a factor](goal). -/
lemma sum_fiber (ν : algebra.{u} → ℝ≥0) (h0 : ν ⊥ = 0)
    (hadd : ∀ a b, Disjoint a b → ν (a ⊔ b) = ν a + ν b) (m : ℕ) (S : Finset (Factor m)) :
    ν (fiber m S) = ∑ s ∈ S, ν (fiber m {s}) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have : fiber.{u} m ∅ = ⊥ := Subtype.ext (by ext x; simp [fiber])
    simp [this, h0]
  | insert s S hs ih =>
    have h1 : fiber.{u} m (insert s S) = fiber m {s} ⊔ fiber m S :=
      Subtype.ext (by ext x; simp [fiber])
    have h2 : Disjoint (fiber.{u} m {s}) (fiber m S) := by
      rw [disjoint_iff]
      refine Subtype.ext ?_
      ext x
      simp only [fiber, BooleanSubalgebra.val_inf, BooleanSubalgebra.val_bot]
      simp only [Finset.mem_singleton, Set.inf_eq_inter, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.bot_eq_empty, Set.mem_empty_iff_false, iff_false, not_and]
      rintro h1 h2
      exact hs (h1 ▸ h2)
    rw [h1, hadd _ _ h2, ih, Finset.sum_insert hs]

/-- The [submeasure](goal) on the algebra of events is the cost of covering an event. -/
noncomputable def submeasure : BooleanSubmeasure algebra.{u} :=
  ⟨fun a ↦ cost a.1, cost_empty, fun _ _ h ↦ cost_mono h, fun a b ↦ cost_union_le a.1 b.1⟩

/-- [The covering submeasure is nonzero and pathological](goal). -/
theorem nonzeroPathological_submeasure : NonzeroPathologicalSubmeasure submeasure.{u} := by
  classical
  refine ⟨inferInstance, zero_lt_one.trans_le one_le_cost_univ, fun ν h0 hadd hle ↦ ?_⟩
  have htop : ν ⊤ = 0 := by
    have key (m : ℕ) : ν ⊤ ≤ 2 * ((m : ℝ≥0) + 2)⁻¹ := by
      let miss (i : Fin (2 * (m + 1))) : Finset (Factor m) := {s | i ∉ s.1}
      have hmiss (i) : ν (fiber m (miss i)) ≤ ((m : ℝ≥0) + 2)⁻¹ := by
        refine (hle _).trans ?_
        refine (cost_le (F := {(⟨m, i⟩ : Index)}) ?_).trans (by simp [weight])
        intro x hx
        simpa [fiber, miss, event] using hx
      have huniv : fiber.{u} m Finset.univ = ⊤ := Subtype.ext (by ext x; simp [fiber])
      have hsum : ∑ i, ν (fiber m (miss i)) = (m + 1 : ℕ) * ν ⊤ := by
        simp_rw [sum_fiber ν h0 hadd m (miss _), miss, Finset.sum_filter]
        rw [Finset.sum_comm, ← huniv, sum_fiber ν h0 hadd m Finset.univ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 2
        rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
        simp [s.2]
        omega
      have hbound : ((m + 1 : ℕ) : ℝ≥0) * ν ⊤ ≤ (m + 1 : ℕ) * (2 * ((m : ℝ≥0) + 2)⁻¹) := by
        rw [← hsum]
        calc _ ≤ ∑ _ : Fin (2 * (m + 1)), ((m : ℝ≥0) + 2)⁻¹ :=
              Finset.sum_le_sum fun i _ ↦ hmiss i
          _ = _ := by simp; ring
      exact le_of_mul_le_mul_left hbound (by positivity)
    by_contra hne
    have hε := pos_iff_ne_zero.mpr hne
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / ν ⊤)
    refine absurd (key m) (not_le.mpr ?_)
    rw [← div_eq_mul_inv, div_lt_comm₀ (by positivity) hε]
    exact hm.trans (by simp)
  intro a
  have h1 := hadd a aᶜ disjoint_compl_right
  rw [sup_compl_eq_top, htop] at h1
  exact (add_eq_zero.mp h1.symm).1

end Pathological

/-- [There is a nonzero pathological submeasure on a countable Boolean algebra](goal): the
theorem of Herer and Christensen. -/
theorem pathologicalSubmeasureExists_holds : pathologicalSubmeasureExists.{u} :=
  ⟨Pathological.algebra, inferInstance, Pathological.submeasure,
    Pathological.nonzeroPathological_submeasure⟩

end Papers.NiemiecUniversalGroups260925151v1
