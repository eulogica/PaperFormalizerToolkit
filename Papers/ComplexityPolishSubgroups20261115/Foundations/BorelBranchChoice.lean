module

public import Mathlib.Data.Nat.Find
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.BorelBranchChoice

open Set

variable {X : Type*}

/-- A sequence of successive least-child choices. Lists record the most recent
choice first. Every chosen node belongs to the given tree at its parameter. -/
noncomputable def selectedPrefix (P : List ℕ → Set X) (root : ∀ x, x ∈ P [])
    (extend : ∀ x s, x ∈ P s → ∃ k, x ∈ P (k :: s)) :
    (n : ℕ) → (x : X) → {s : List ℕ // x ∈ P s}
  | 0, x => ⟨[], root x⟩
  | n + 1, x => by
    classical
    let s := selectedPrefix P root extend n x
    let h := extend x s.val s.property
    exact ⟨Nat.find h :: s.val, Nat.find_spec h⟩

theorem prefix_succ_eq_cons (P : List ℕ → Set X) (root : ∀ x, x ∈ P [])
    (extend : ∀ x s, x ∈ P s → ∃ k, x ∈ P (k :: s)) (n : ℕ) (x : X) :
    ∃ k, (selectedPrefix P root extend (n + 1) x).val = k :: (selectedPrefix P root extend n x).val := by
  classical
  let s := selectedPrefix P root extend n x
  let h := extend x s.val s.property
  exact ⟨Nat.find h, rfl⟩

variable [MeasurableSpace X]

local instance : MeasurableSpace (List ℕ) := ⊤

local instance : MeasurableSingletonClass (List ℕ) := ⟨fun _ ↦ trivial⟩

theorem measurable_prefix (P : List ℕ → Set X) (hP : ∀ s, MeasurableSet (P s))
    (root : ∀ x, x ∈ P []) (extend : ∀ x s, x ∈ P s → ∃ k, x ∈ P (k :: s)) (n : ℕ) :
    Measurable (fun x ↦ (selectedPrefix P root extend n x).val) := by
  classical
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    apply measurable_to_countable'
    intro t
    cases t with
    | nil =>
      have hEq : (fun x ↦ (selectedPrefix P root extend (n + 1) x).val) ⁻¹' {[]} = ∅ := by
        ext x
        obtain ⟨k, hk⟩ := prefix_succ_eq_cons P root extend n x
        simp [hk]
      rw [hEq]
      exact MeasurableSet.empty
    | cons k s =>
      have hEq :
          (fun x ↦ (selectedPrefix P root extend (n + 1) x).val) ⁻¹' {k :: s} =
            (((fun x ↦ (selectedPrefix P root extend n x).val) ⁻¹' {s}) ∩ P (k :: s)) ∩
              ⋂ j : Fin k, (P (j.val :: s))ᶜ := by
        ext x
        let p := selectedPrefix P root extend n x
        have hp := extend x p.val p.property
        change Nat.find hp :: p.val = k :: s ↔
          (p.val = s ∧ x ∈ P (k :: s)) ∧ x ∈ ⋂ j : Fin k, (P (j.val :: s))ᶜ
        rw [List.cons.injEq, Nat.find_eq_iff]
        simp only [mem_iInter, mem_compl_iff, Fin.forall_iff]
        constructor
        · rintro ⟨⟨hg, hMin⟩, hps⟩
          exact ⟨⟨hps, by simpa only [hps] using hg⟩, by simpa only [hps] using hMin⟩
        · rintro ⟨⟨hps, hg⟩, hMin⟩
          exact ⟨⟨by simpa only [hps] using hg, by simpa only [hps] using hMin⟩, hps⟩
      rw [hEq]
      exact ((ih (measurableSet_singleton s)).inter (hP _)).inter
        (MeasurableSet.iInter fun j ↦ (hP (j.val :: s)).compl)

end Papers.ComplexityPolishSubgroups20261115.BorelBranchChoice
