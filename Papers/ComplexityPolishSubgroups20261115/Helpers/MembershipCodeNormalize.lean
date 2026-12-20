module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelCollapseComparison
public import Papers.ComplexityPolishSubgroups20261115.Helpers.MembershipCodeCollapse
public import Mathlib.Data.Nat.Find
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.MembershipCode

open Set

/-- A rooted bounded-rank code may use multiple names for the same set. -/
structure RawValid (c : MembershipCode) (α : CountableOrdinal) : Prop where
  active_root : c.active c.root
  endpoints : ∀ i j, c.edge i j → c.active i ∧ c.active j
  bound : ∀ n, c.active n → relationRankBelow c.edge α.val n
  rooted : ∀ n, c.active n → Relation.ReflTransGen c.edge n c.root

theorem RawValid.wellFounded {c : MembershipCode} {α : CountableOrdinal} (h : c.RawValid α) :
    WellFounded c.edge := by
  refine ⟨fun n ↦ ?_⟩
  by_cases hn : c.active n
  · exact ((relationRankBelow_iff_rank_lt _ _ _).mp (h.bound n hn)).choose
  · exact Acc.intro n (fun j hj ↦ (hn (h.endpoints j n hj).2).elim)

theorem RawValid.rank_lt {c : MembershipCode} {α : CountableOrdinal} (h : c.RawValid α)
    {n : ℕ} (hn : c.active n) : (h.wellFounded.apply n).rank < α.val :=
  ((relationRankBelow_iff_rank_lt _ _ _).mp (h.bound n hn)).choose_spec

/-- The least natural satisfying the predicate, with zero as the default for the empty set. -/
noncomputable def leastName (P : ℕ → Prop) : ℕ := by
  classical
  exact if h : ∃ n, P n then Nat.find h else 0

private theorem leastName_eq_iff (P : ℕ → Prop) (k : ℕ) :
    leastName P = k ↔ (P k ∧ ∀ n < k, ¬P n) ∨ ((∀ n, ¬P n) ∧ k = 0) := by
  classical
  by_cases h : ∃ n, P n
  · have hn : ¬∀ n, ¬P n := fun hn ↦ by
      obtain ⟨n, hp⟩ := h
      exact hn n hp
    simp only [leastName, dif_pos h, Nat.find_eq_iff h, hn, false_and, or_false]
  · have hh : ∀ n, ¬P n := fun n hn ↦ h ⟨n, hn⟩
    simp [leastName, hh, eq_comm]

/-- The least active name whose bounded collapse agrees with the given name. -/
noncomputable def preferred (α : CountableOrdinal) (c : MembershipCode) (n : ℕ) : ℕ :=
  leastName (fun m ↦ c.active m ∧ collapseEqBelow c.edge c.edge α.val n m)

def representative (α : CountableOrdinal) (c : MembershipCode) (n : ℕ) : Prop :=
  c.active n ∧ preferred α c n = n

section Correctness

variable {c : MembershipCode} {α : CountableOrdinal} (h : c.RawValid α)

private theorem preferred_spec {n : ℕ} (hn : c.active n) :
    c.active (preferred α c n) ∧
      relationCollapse h.wellFounded n = relationCollapse h.wellFounded (preferred α c n) := by
  classical
  have hExists : ∃ m, c.active m ∧ collapseEqBelow c.edge c.edge α.val n m :=
    ⟨n, hn, (collapseEqBelow_iff h.wellFounded h.wellFounded α.val n n).mpr
      ⟨h.rank_lt hn, h.rank_lt hn, rfl⟩⟩
  have hPick : c.active (preferred α c n) ∧ collapseEqBelow c.edge c.edge α.val n (preferred α c n) := by
    rcases (leastName_eq_iff (fun m ↦ c.active m ∧ collapseEqBelow c.edge c.edge α.val n m)
      (preferred α c n)).mp rfl with ht | hf
    · exact ht.1
    · obtain ⟨m, hm⟩ := hExists
      exact (hf.1 m hm).elim
  exact ⟨hPick.1, ((collapseEqBelow_iff h.wellFounded h.wellFounded α.val _ _).mp hPick.2).2.2⟩

private theorem preferred_eq_of_collapse_eq {i j : ℕ} (hi : c.active i) (hj : c.active j)
    (he : relationCollapse h.wellFounded i = relationCollapse h.wellFounded j) :
    preferred α c i = preferred α c j := by
  unfold preferred
  apply congrArg leastName
  funext m
  apply propext
  simp only [collapseEqBelow_iff h.wellFounded h.wellFounded, h.rank_lt hi, h.rank_lt hj, he, true_and]

include h in
private theorem preferred_isRepresentative {n : ℕ} (hn : c.active n) :
    representative α c (preferred α c n) := by
  obtain ⟨hm, he⟩ := preferred_spec h hn
  exact ⟨hm, (preferred_eq_of_collapse_eq h hn hm he).symm⟩

end Correctness

/-- Representatives use even names, leaving infinitely many unused odd names. -/
def normalizedActive (α : CountableOrdinal) (c : MembershipCode) (k : ℕ) : Prop :=
  ∃ n, k = 2 * n ∧ representative α c n

def normalizedEdge (α : CountableOrdinal) (c : MembershipCode) (k l : ℕ) : Prop :=
  ∃ i j, k = 2 * i ∧ l = 2 * j ∧ representative α c i ∧ representative α c j ∧
    ∃ n, c.edge n j ∧ preferred α c n = i

/-- Replace names by the least names of their collapse-equivalence classes. -/
noncomputable def normalize (α : CountableOrdinal) (c : MembershipCode) : MembershipCode := by
  classical
  exact ((fun k ↦ decide (normalizedActive α c k), 2 * preferred α c c.root),
    fun k l ↦ decide (normalizedEdge α c k l))

theorem active_normalize_iff (α : CountableOrdinal) (c : MembershipCode) (k : ℕ) :
    (normalize α c).active k ↔ normalizedActive α c k := by
  classical
  simp [normalize, active]

theorem edge_normalize_iff (α : CountableOrdinal) (c : MembershipCode) (k l : ℕ) :
    (normalize α c).edge k l ↔ normalizedEdge α c k l := by
  classical
  simp [normalize, edge]

theorem root_normalize (α : CountableOrdinal) (c : MembershipCode) :
    (normalize α c).root = 2 * preferred α c c.root := rfl

section Correctness

variable {c : MembershipCode} {α : CountableOrdinal} (h : c.RawValid α)

private theorem collapse_preferred {n : ℕ} (hn : c.active n) :
    relationCollapse h.wellFounded (preferred α c n) = relationCollapse h.wellFounded n :=
  (preferred_spec h hn).2.symm

private theorem edge_normalized_even {i j : ℕ} (hi : representative α c i)
    (hj : representative α c j) : (normalize α c).edge (2 * i) (2 * j) ↔
       relationCollapse h.wellFounded i ∈ relationCollapse h.wellFounded j := by
  rw [edge_normalize_iff, mem_relationCollapse_iff]
  constructor
  · rintro ⟨i', j', hi', hj', _, _, n, hn, he⟩
    have hii : i = i' := by omega
    have hjj : j = j' := by omega
    have hnj : c.edge n j := hjj.symm ▸ hn
    exact ⟨n, hnj, (collapse_preferred h (h.endpoints _ _ hn).1).symm.trans
      (congrArg (relationCollapse h.wellFounded) (he.trans hii.symm))⟩
  · rintro ⟨n, hn, he⟩
    refine ⟨i, j, rfl, rfl, hi, hj, n, hn, ?_⟩
    exact (preferred_eq_of_collapse_eq h (h.endpoints _ _ hn).1 hi.1 he).trans hi.2

include h in
private theorem normalized_wellFounded : WellFounded (normalize α c).edge := by
  let f (n : ℕ) := relationCollapse h.wellFounded (n / 2)
  refine (InvImage.wf f ZFSet.mem_wf).mono ?_
  intro a b hab
  obtain ⟨i, j, rfl, rfl, hi, hj, _⟩ := (edge_normalize_iff α c a b).mp hab
  have hDiv (n : ℕ) : (2 * n) / 2 = n := by omega
  change relationCollapse h.wellFounded ((2 * i) / 2) ∈
    relationCollapse h.wellFounded ((2 * j) / 2)
  rw [hDiv i, hDiv j]
  exact (edge_normalized_even h hi hj).mp hab

private theorem normalized_collapse_even (n : ℕ) (hn : representative α c n) :
    relationCollapse (normalized_wellFounded h) (2 * n) = relationCollapse h.wellFounded n := by
  let R := (normalize α c).edge
  let wf : WellFounded R := normalized_wellFounded h
  have aux (a : ℕ) : ∀ n, a = 2 * n → representative α c n →
      relationCollapse wf a = relationCollapse h.wellFounded n := by
    refine wf.induction (C := fun a ↦ ∀ n, a = 2 * n → representative α c n →
      relationCollapse wf a = relationCollapse h.wellFounded n) a ?_
    intro a ih j haj hj
    subst a
    ext A
    rw [mem_relationCollapse_iff, mem_relationCollapse_iff]
    constructor
    · rintro ⟨b, hb, hA⟩
      obtain ⟨i, j', hbi, hjj, hi, _, _⟩ := (edge_normalize_iff α c _ _).mp hb
      have hj' : j = j' := by omega
      subst j'
      have hb' : R (2 * i) (2 * j) := hbi ▸ hb
      obtain ⟨m, hm, hmi⟩ := (mem_relationCollapse_iff h.wellFounded j _).mp
        ((edge_normalized_even h hi hj).mp hb')
      exact ⟨m, hm, hmi.trans ((ih b hb i hbi hi).symm.trans hA)⟩
    · rintro ⟨m, hm, hA⟩
      let i := preferred α c m
      have hi : representative α c i := preferred_isRepresentative h (h.endpoints _ _ hm).1
      have hmi := collapse_preferred h (h.endpoints _ _ hm).1
      have hb : R (2 * i) (2 * j) := (edge_normalized_even h hi hj).mpr
        ((mem_relationCollapse_iff h.wellFounded j _).mpr ⟨m, hm, hmi.symm⟩)
      exact ⟨2 * i, hb, (ih _ hb i rfl hi).trans (hmi.trans hA)⟩
  exact aux (2 * n) n rfl hn

include h in
private theorem transport_edge {i j : ℕ} (he : c.edge i j) :
    (normalize α c).edge (2 * preferred α c i) (2 * preferred α c j) := by
  obtain ⟨hi, hj⟩ := h.endpoints _ _ he
  apply (edge_normalized_even h (preferred_isRepresentative h hi) (preferred_isRepresentative h hj)).mpr
  rw [collapse_preferred h hi, collapse_preferred h hj]
  exact (mem_relationCollapse_iff h.wellFounded j _).mpr ⟨i, he, rfl⟩

include h in
/-- Normalization produces a valid bounded-rank code with the same designated set. -/
theorem normalize_valid : (normalize α c).valid α := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (active_normalize_iff α c _).mpr ⟨_, root_normalize α c, preferred_isRepresentative h h.active_root⟩
  · intro a b he
    obtain ⟨i, j, ha, hb, hi, hj, _⟩ := (edge_normalize_iff α c a b).mp he
    exact ⟨(active_normalize_iff α c _).mpr ⟨i, ha, hi⟩,
      (active_normalize_iff α c _).mpr ⟨j, hb, hj⟩⟩
  · intro a b ha hb he
    obtain ⟨i, rfl, hi⟩ := (active_normalize_iff α c _).mp ha
    obtain ⟨j, rfl, hj⟩ := (active_normalize_iff α c _).mp hb
    have hEq : relationCollapse (normalized_wellFounded h) (2 * i) =
        relationCollapse (normalized_wellFounded h) (2 * j) := by
      ext A
      simp only [mem_relationCollapse_iff, he]
    rw [normalized_collapse_even h i hi, normalized_collapse_even h j hj] at hEq
    have hh := preferred_eq_of_collapse_eq h hi.1 hj.1 hEq
    rw [hi.2, hj.2] at hh
    rw [hh]
  · intro a ha
    obtain ⟨i, rfl, hi⟩ := (active_normalize_iff α c _).mp ha
    apply (relationRankBelow_iff_rank_lt _ α.val _).mpr
    refine ⟨(normalized_wellFounded h).apply _, ?_⟩
    rw [← rank_relationCollapse (normalized_wellFounded h) (2 * i),
      normalized_collapse_even h i hi, rank_relationCollapse]
    exact h.rank_lt hi.1
  · intro a ha
    obtain ⟨i, rfl, hi⟩ := (active_normalize_iff α c _).mp ha
    rw [root_normalize, ← hi.2]
    exact (h.rooted i hi.1).lift (fun n ↦ 2 * preferred α c n) (fun _ _ he ↦ transport_edge h he)
  · intro k
    refine ⟨2 * k + 1, by omega, ?_⟩
    intro ha
    obtain ⟨i, hi, _⟩ := (active_normalize_iff α c _).mp ha
    omega

theorem collapse_normalize_root : collapse (normalize_valid h) (normalize α c).root =
    relationCollapse h.wellFounded c.root := by
  change relationCollapse (normalized_wellFounded h) (normalize α c).root = _
  rw [root_normalize, normalized_collapse_even h _ (preferred_isRepresentative h h.active_root)]
  exact collapse_preferred h h.active_root

end Correctness

private theorem measurable_decide_predicate {X : Type*} [MeasurableSpace X] {P : X → Prop}
    [DecidablePred P] (hP : MeasurableSet {x | P x}) : Measurable (fun x ↦ decide (P x)) := by
  apply measurable_to_countable'
  intro b
  cases b with
  | false =>
      change MeasurableSet {x | decide (P x) = false}
      rw [show {x | decide (P x) = false} = {x | P x}ᶜ by ext x; simp]
      exact hP.compl
  | true =>
      change MeasurableSet {x | decide (P x) = true}
      simpa only [decide_eq_true_eq] using hP

theorem measurableSet_preferred_eq (α : CountableOrdinal) (n k : ℕ) :
    MeasurableSet {c : MembershipCode | preferred α c n = k} := by
  simp only [preferred, leastName_eq_iff]
  let P (c : MembershipCode) (m : ℕ) := c.active m ∧ collapseEqBelow c.edge c.edge α.val n m
  have hP (m : ℕ) : MeasurableSet {c | P c m} :=
    (measurableSet_active m).inter (measurableSet_collapseEqBelow edge edge
      measurableSet_edge measurableSet_edge α n m)
  change MeasurableSet ({c | P c k ∧ ∀ m < k, ¬P c m} ∪ {c | (∀ m, ¬P c m) ∧ k = 0})
  exact ((hP k).inter (measurable_countable_forall fun m ↦
    (MeasurableSet.const (m < k)).imp (hP m).compl)).union
      ((measurable_countable_forall fun m ↦ (hP m).compl).inter (MeasurableSet.const (k = 0)))

private theorem measurable_preferred_root (α : CountableOrdinal) :
    Measurable (fun c : MembershipCode ↦ preferred α c c.root) := by
  apply measurable_to_countable'
  intro k
  have he : {c : MembershipCode | preferred α c c.root = k} =
      ⋃ n : ℕ, {c | c.root = n ∧ preferred α c n = k} := by
    ext c
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun h ↦ ⟨c.root, rfl, h⟩, fun ⟨n, hn, h⟩ ↦ hn ▸ h⟩
  change MeasurableSet {c : MembershipCode | preferred α c c.root = k}
  rw [he]
  exact MeasurableSet.iUnion fun n ↦ ((measurableSet_singleton n).preimage measurable_root).inter
    (measurableSet_preferred_eq α n k)

private theorem measurableSet_representative (α : CountableOrdinal) (n : ℕ) :
    MeasurableSet {c : MembershipCode | representative α c n} :=
  (measurableSet_active n).inter (measurableSet_preferred_eq α n n)

private theorem measurableSet_normalizedActive (α : CountableOrdinal) (k : ℕ) :
    MeasurableSet {c : MembershipCode | normalizedActive α c k} :=
  measurable_countable_exists fun n ↦ (MeasurableSet.const (k = 2 * n)).inter
    (measurableSet_representative α n)

private theorem measurableSet_normalizedEdge (α : CountableOrdinal) (k l : ℕ) :
    MeasurableSet {c : MembershipCode | normalizedEdge α c k l} :=
  measurable_countable_exists fun i ↦ measurable_countable_exists fun j ↦
    (MeasurableSet.const (k = 2 * i)).inter ((MeasurableSet.const (l = 2 * j)).inter
      ((measurableSet_representative α i).inter ((measurableSet_representative α j).inter
        (measurable_countable_exists fun n ↦ (measurableSet_edge n j).inter
          (measurableSet_preferred_eq α n i)))))

/-- The normalization is measurable for the actual countable product Borel structure. -/
theorem measurable_normalize (α : CountableOrdinal) : Measurable (normalize α) := by
  classical
  have hDomain : Measurable (fun c : MembershipCode ↦ fun k ↦ decide (normalizedActive α c k)) :=
    measurable_pi_lambda _ fun k ↦ measurable_decide_predicate (measurableSet_normalizedActive α k)
  have hRoot : Measurable (fun c : MembershipCode ↦ 2 * preferred α c c.root) :=
    (measurable_of_countable (fun n : ℕ ↦ 2 * n)).comp (measurable_preferred_root α)
  have hEdges : Measurable (fun c : MembershipCode ↦ fun k l ↦ decide (normalizedEdge α c k l)) :=
    measurable_pi_lambda _ fun k ↦ measurable_pi_lambda _ fun l ↦
      measurable_decide_predicate (measurableSet_normalizedEdge α k l)
  exact (hDomain.prodMk hRoot).prodMk hEdges

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.MembershipCode
