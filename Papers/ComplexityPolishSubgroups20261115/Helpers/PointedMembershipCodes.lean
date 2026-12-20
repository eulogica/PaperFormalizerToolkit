module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelRelationRank
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Logic.Relation
public import Mathlib.Order.Interval.Finset.Basic

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures

open Set Topology TopologicalSpace

/-- A pointed membership code has an active subset of ℕ, a root, and a Boolean edge matrix.
It uses the product of the discrete coordinate topologies. -/
abbrev MembershipCode := ((ℕ → Bool) × ℕ) × (ℕ → ℕ → Bool)

namespace MembershipCode

def active (c : MembershipCode) (n : ℕ) : Prop := c.1.1 n = true

def root (c : MembershipCode) : ℕ := c.1.2

/-- `edge m n` codes that `m` is a member of `n`. -/
def edge (c : MembershipCode) (m n : ℕ) : Prop := c.2 m n = true

/-- The enumeration of finite membership paths. -/
def path (c : MembershipCode) : ℕ → ℕ → ℕ → Prop
  | 0, a, b => a = b
  | k + 1, a, b => ∃ m, c.path k a m ∧ c.edge m b

theorem exists_path_iff_reflTransGen (c : MembershipCode) (a b : ℕ) :
    (∃ k, c.path k a b) ↔ Relation.ReflTransGen c.edge a b := by
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing b with
    | zero =>
        change a = b at hk
        subst b
        exact .refl
    | succ k ih =>
        obtain ⟨m, hm, hmb⟩ := hk
        exact (ih m hm).tail hmb
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ he ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, _, hk, he⟩

/-- The bounded-rank rooted well-founded extensional codes, with room to extend
isomorphisms of their active domains to permutations of ℕ. -/
def valid (c : MembershipCode) (α : CountableOrdinal) : Prop :=
  c.active c.root ∧
  (∀ m n, c.edge m n → c.active m ∧ c.active n) ∧
  (∀ m n, c.active m → c.active n → (∀ k, c.edge k m ↔ c.edge k n) → m = n) ∧
  (∀ n, c.active n → relationRankBelow c.edge α.val n) ∧
  (∀ n, c.active n → Relation.ReflTransGen c.edge n c.root) ∧
  ∀ k, ∃ n, k < n ∧ ¬ c.active n

theorem polish : PolishSpace MembershipCode := by
  constructor <;> infer_instance

theorem valid.wellFounded {c : MembershipCode} {α : CountableOrdinal} (h : c.valid α) :
    WellFounded c.edge := by
  refine ⟨fun n ↦ ?_⟩
  by_cases hn : c.active n
  · exact ((relationRankBelow_iff_rank_lt c.edge α.val n).mp (h.2.2.2.1 n hn)).choose
  · exact Acc.intro n (fun m hm ↦ (hn (h.2.1 m n hm).2).elim)

theorem valid.infinite_inactive {c : MembershipCode} {α : CountableOrdinal} (h : c.valid α) :
    {n | ¬ c.active n}.Infinite :=
  Set.infinite_iff_exists_gt.mpr (fun k ↦ by
    obtain ⟨n, hlt, hn⟩ := h.2.2.2.2.2 k
    exact ⟨n, hn, hlt⟩)

private theorem measurableForall {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {P : X → ι → Prop} (h : ∀ i, MeasurableSet {x | P x i}) :
    MeasurableSet {x | ∀ i, P x i} := by
  have he : {x | ∀ i, P x i} = ⋂ i, {x | P x i} := by ext x; simp
  rw [he]
  exact MeasurableSet.iInter h

private theorem measurableExists {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {P : X → ι → Prop} (h : ∀ i, MeasurableSet {x | P x i}) :
    MeasurableSet {x | ∃ i, P x i} := by
  have he : {x | ∃ i, P x i} = ⋃ i, {x | P x i} := by ext x; simp
  rw [he]
  exact MeasurableSet.iUnion h

variable [MeasurableSpace MembershipCode] [BorelSpace MembershipCode]

theorem measurableSet_active (n : ℕ) : MeasurableSet {c : MembershipCode | c.active n} := by
  have hc : Continuous (fun c : MembershipCode ↦ c.1.1 n) :=
    (continuous_apply n).comp (continuous_fst.comp continuous_fst)
  exact (measurableSet_singleton true).preimage hc.measurable

theorem measurable_root : Measurable (root : MembershipCode → ℕ) :=
  (continuous_snd.comp continuous_fst).measurable

theorem measurableSet_edge (m n : ℕ) : MeasurableSet {c : MembershipCode | c.edge m n} := by
  have hc : Continuous (fun c : MembershipCode ↦ c.2 m n) :=
    (continuous_apply n).comp ((continuous_apply m).comp continuous_snd)
  exact (measurableSet_singleton true).preimage hc.measurable

theorem measurableSet_path (k a b : ℕ) : MeasurableSet {c : MembershipCode | c.path k a b} := by
  induction k generalizing b with
  | zero => exact MeasurableSet.const (a = b)
  | succ k ih => exact measurableExists (fun m ↦ (ih m).inter (measurableSet_edge m b))

private theorem measurableSet_atRoot {P : MembershipCode → ℕ → Prop}
    (hP : ∀ n, MeasurableSet {c | P c n}) : MeasurableSet {c | P c c.root} := by
  have he : {c | P c c.root} = ⋃ n : ℕ, {c | c.root = n ∧ P c n} := by
    ext c
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun hc ↦ ⟨c.root, rfl, hc⟩, fun ⟨n, h, hc⟩ ↦ h ▸ hc⟩
  rw [he]
  exact MeasurableSet.iUnion (fun n ↦ ((measurableSet_singleton n).preimage measurable_root).inter (hP n))

/-- At each fixed countable rank bound the valid pointed membership codes form a Borel set. -/
theorem measurableSet_valid (α : CountableOrdinal) : MeasurableSet {c : MembershipCode | c.valid α} := by
  classical
  have hRoot := measurableSet_atRoot measurableSet_active
  have hEndpoints : MeasurableSet {c : MembershipCode | ∀ m n, c.edge m n → c.active m ∧ c.active n} :=
    measurableForall fun m ↦ measurableForall fun n ↦
      (measurableSet_edge m n).imp ((measurableSet_active m).inter (measurableSet_active n))
  have hExt : MeasurableSet {c : MembershipCode | ∀ m n, c.active m → c.active n →
      (∀ k, c.edge k m ↔ c.edge k n) → m = n} :=
    measurableForall fun m ↦ measurableForall fun n ↦ (measurableSet_active m).imp
      ((measurableSet_active n).imp ((measurableForall fun k ↦
        (measurableSet_edge k m).iff (measurableSet_edge k n)).imp (MeasurableSet.const (m = n))))
  have hBound : MeasurableSet {c : MembershipCode | ∀ n, c.active n → relationRankBelow c.edge α.val n} :=
    measurableForall (fun n ↦ (measurableSet_active n).imp
      (measurableSet_relationRankBelow edge measurableSet_edge α n))
  have hPath (n : ℕ) : MeasurableSet {c : MembershipCode | Relation.ReflTransGen c.edge n c.root} := by
    simp only [← exists_path_iff_reflTransGen]
    exact measurableExists (fun k ↦ measurableSet_atRoot (measurableSet_path k n))
  have hRooted : MeasurableSet {c : MembershipCode | ∀ n, c.active n →
      Relation.ReflTransGen c.edge n c.root} :=
    measurableForall (fun n ↦ (measurableSet_active n).imp (hPath n))
  have hUnused : MeasurableSet {c : MembershipCode | ∀ k, ∃ n, k < n ∧ ¬ c.active n} :=
    measurableForall fun k ↦ measurableExists fun n ↦
      (MeasurableSet.const (k < n)).inter (measurableSet_active n).compl
  exact hRoot.inter (hEndpoints.inter (hExt.inter (hBound.inter (hRooted.inter hUnused))))

end MembershipCode
end Papers.ComplexityPolishSubgroups20261115.CountableStructures
