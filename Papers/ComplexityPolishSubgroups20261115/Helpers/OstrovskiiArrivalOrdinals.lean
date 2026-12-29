module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceCofinalConvention

/-!
# Arrival ordinals on the tree of finite sequences

Each finite sequence of natural numbers, read from its last entry back to the root, carries a type:
either it is terminal, or it has a countable ordinal `b`, and then its arrival ordinal is `b + 1`.
The arrival ordinals of the children of a node of type `b` are at most `b`, and for every `c < b`
all but finitely many of them exceed `c`.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.OstrovskiiTree

open Set Filter Order
open scoped Ordinal

/-- The arrival ordinal of a node type: zero for a terminal node and `b + 1` for the type `b`. -/
def arrival : Option CountableOrdinal → Ordinal.{0}
  | none => 0
  | some b => b.val + 1

@[simp] theorem arrival_none : arrival none = 0 := rfl

@[simp] theorem arrival_some (b : CountableOrdinal) : arrival (some b) = b.val + 1 := rfl

theorem exists_childTypes (b : CountableOrdinal) :
    ∃ g : ℕ → Option CountableOrdinal, (∀ n, arrival (g n) ≤ b.val) ∧
      ∀ c : Ordinal.{0}, c < b.val → ∀ᶠ n in atTop, c < arrival (g n) := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit b.val with h | ⟨c, hc⟩ | h
  · refine ⟨fun _ ↦ none, fun _ ↦ zero_le, fun c hc ↦ ?_⟩
    rw [h] at hc
    exact absurd hc (not_lt.mpr zero_le)
  · have hc' : c + 1 = b.val := by simpa only [succ_eq_add_one] using hc
    have hlt : c < b.val := (lt_add_one c).trans_eq hc'
    refine ⟨fun _ ↦ some ⟨c, hlt.trans b.property⟩, fun _ ↦ hc'.le, fun d hd ↦ ?_⟩
    exact Eventually.of_forall fun _ ↦ hd.trans_eq hc'.symm
  · obtain ⟨f, hf, hlt, hcof⟩ := SequenceGroups.exists_limit_sequence b h
    refine ⟨fun n ↦ some (f n), fun n ↦ ?_, fun c hc ↦ ?_⟩
    · exact (h.succ_lt (hlt n)).le
    · obtain ⟨m, hm⟩ := hcof c hc
      filter_upwards [eventually_ge_atTop m] with n hn
      have h1 : (f m).val ≤ (f n).val := hf.monotone hn
      exact (hm.trans h1).trans_lt (lt_add_one _)

/-- A fixed choice of the types of the children of a node of type `b`. -/
noncomputable def childType (b : CountableOrdinal) : ℕ → Option CountableOrdinal :=
  (exists_childTypes b).choose

theorem arrival_childType_le (b : CountableOrdinal) (n : ℕ) :
    arrival (childType b n) ≤ b.val :=
  (exists_childTypes b).choose_spec.1 n

theorem eventually_lt_arrival_childType (b : CountableOrdinal) {c : Ordinal.{0}} (hc : c < b.val) :
    ∀ᶠ n in atTop, c < arrival (childType b n) :=
  (exists_childTypes b).choose_spec.2 c hc

/-- The type of a node of the tree whose root has type `a`. The sequence `n :: u` is the `n`-th
child of `u`. The descendants of a terminal node are terminal. -/
noncomputable def nodeType (a : CountableOrdinal) : List ℕ → Option CountableOrdinal
  | [] => some a
  | n :: u => (nodeType a u).bind fun b ↦ childType b n

@[simp] theorem nodeType_nil (a : CountableOrdinal) : nodeType a [] = some a := rfl

theorem nodeType_cons_of_some {a b : CountableOrdinal} {u : List ℕ} (h : nodeType a u = some b)
    (n : ℕ) : nodeType a (n :: u) = childType b n := by
  rw [nodeType, h, Option.bind_some]

theorem nodeType_cons_of_none {a : CountableOrdinal} {u : List ℕ} (h : nodeType a u = none)
    (n : ℕ) : nodeType a (n :: u) = none := by
  rw [nodeType, h, Option.bind_none]

/-- Every node other than the root arrives no later than the type of the root. -/
theorem arrival_nodeType_cons_le (a : CountableOrdinal) (n : ℕ) (u : List ℕ) :
    arrival (nodeType a (n :: u)) ≤ a.val := by
  induction u generalizing n with
  | nil =>
    rw [nodeType_cons_of_some (nodeType_nil a)]
    exact arrival_childType_le a n
  | cons m u ih =>
    cases h : nodeType a (m :: u) with
    | none =>
      rw [nodeType_cons_of_none h]
      exact zero_le
    | some b =>
      rw [nodeType_cons_of_some h]
      have h1 := ih m
      rw [h, arrival_some] at h1
      exact (arrival_childType_le b n).trans ((lt_add_one b.val).le.trans h1)

end Papers.ComplexityPolishSubgroups20261115.OstrovskiiTree
