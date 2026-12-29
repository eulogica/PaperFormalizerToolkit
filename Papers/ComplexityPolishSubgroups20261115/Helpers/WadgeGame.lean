module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.ZeroDimensionalBaireRetract
public import Toolkit.Foundations.BorelDeterminacy.Proof.BorelDeterminacy
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# The Wadge game

In the Wadge game for two sets `A` and `B` of sequences the first player lists a sequence `y`, the
second one a sequence `x`, and the second player wins if `y ∈ B ↔ x ∈ A`. A winning strategy of
the second player gives a continuous map that reduces `B` to `A`, and one of the first player gives
a continuous map that reduces the complement of `A` to `B`. Borel determinacy therefore gives
Wadge's lemma for Borel sets, first in the Baire space and then in zero-dimensional Polish spaces.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology MeasureTheory GaleStewartGame Descriptive Descriptive.Tree Stream'.Discrete

/-- The move at time `n` when the opponent of `p` lists `z` and `p` answers with `S`, if `x` is
the position reached. -/
noncomputable def answer {p : Player} (S : Strategy (⊤ : tree ℕ) p) (x : List ℕ) (k : ℕ) : ℕ := by
  classical
  exact if h : IsPosition x p then (S ⟨x, trivial⟩ h).val else k

/-- The position at time `n` when the opponent of `p` lists `z` and `p` answers with `S`. -/
noncomputable def positions {p : Player} (S : Strategy (⊤ : tree ℕ) p) (z : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => positions S z n ++ [answer S (positions S z n) (z (n / 2))]

/-- The play in which the opponent of `p` lists `z` and `p` answers with `S`. -/
noncomputable def play {p : Player} (S : Strategy (⊤ : tree ℕ) p) (z : ℕ → ℕ) : Stream' ℕ :=
  fun n ↦ answer S (positions S z n) (z (n / 2))

variable {p : Player} (S : Strategy (⊤ : tree ℕ) p)

theorem length_positions (z : ℕ → ℕ) (n : ℕ) : (positions S z n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [positions, ih]

theorem take_play (z : ℕ → ℕ) (n : ℕ) : (play S z).take n = positions S z n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Stream'.take_succ', ih]; rfl

theorem play_opponent (z : ℕ → ℕ) (n : ℕ) : play S z (2 * n + p.swap.toNat) = z n := by
  have h : ¬ IsPosition (positions S z (2 * n + p.swap.toNat)) p := by
    unfold IsPosition
    rw [length_positions]
    cases p <;> simp
  have h2 : (2 * n + p.swap.toNat) / 2 = n := by cases p <;> simp
  simp only [play, answer, dif_neg h, h2]

theorem isLocallyConstant_positions (n : ℕ) : IsLocallyConstant fun z ↦ positions S z n := by
  induction n with
  | zero => exact IsLocallyConstant.const []
  | succ n ih =>
    have h : IsLocallyConstant fun z : ℕ → ℕ ↦ z (n / 2) :=
      (IsLocallyConstant.iff_continuous _).mpr (continuous_apply _)
    exact (ih.prodMk h).comp fun q ↦ q.1 ++ [answer S q.1 q.2]

theorem isLocallyConstant_play (n : ℕ) : IsLocallyConstant fun z ↦ play S z n := by
  have h : IsLocallyConstant fun z : ℕ → ℕ ↦ z (n / 2) :=
    (IsLocallyConstant.iff_continuous _).mpr (continuous_apply _)
  exact ((isLocallyConstant_positions S n).prodMk h).comp fun q ↦ answer S q.1 q.2

theorem positions_mem (z : ℕ → ℕ) (n : ℕ) : positions S z n ∈ S.pre.subtree := by
  induction n with
  | zero => exact S.pre.subtree_ne.mpr trivial
  | succ n ih =>
    by_cases h : IsPosition (positions S z n) p
    · refine (S.pre.subtree_compatible_iff ⟨_, ih⟩ h).mpr ⟨trivial, ?_⟩
      simp only [answer, dif_pos h]
      rfl
    · refine (S.pre.subtree_fair ⟨_, ih⟩ ?_).mpr trivial
      unfold IsPosition at h ⊢
      cases p <;> simp at h ⊢ <;> omega

theorem play_mem_body (z : ℕ → ℕ) : play S z ∈ body S.pre.subtree :=
  mem_body_of_take 0 _ _ fun n _ ↦ by rw [take_play]; exact positions_mem S z n

/-- The moves at the times `2 n + i` in a sequence of moves. -/
def moves (i : ℕ) (s : Stream' ℕ) : ℕ → ℕ := fun n ↦ s (2 * n + i)

theorem continuous_moves (i : ℕ) : Continuous (moves i) := by
  refine continuous_pi fun n ↦ ?_
  have h : @Continuous _ _ _ ⊥ fun s : Stream' ℕ ↦ s (2 * n + i) :=
    @continuous_apply ℕ (fun _ ↦ ℕ) (fun _ ↦ ⊥) (2 * n + i)
  rwa [← DiscreteTopology.eq_bot (α := ℕ)] at h

theorem continuous_moves_play (i : ℕ) : Continuous fun z ↦ moves i (play S z) :=
  continuous_pi fun n ↦ (isLocallyConstant_play S (2 * n + i)).continuous

/-- The Wadge game of two sets of sequences. The first player wins if exactly one of the
statements `y ∈ B` and `x ∈ A` holds for the sequences `y` and `x` that the players have listed. -/
def wadgeGame (A B : Set (ℕ → ℕ)) : Game ℕ where
  tree := ⊤
  payoff := {s | ¬ (moves 0 s.val ∈ B ↔ moves 1 s.val ∈ A)}

theorem wadgeGame_isDetermined {A B : Set (ℕ → ℕ)} (hA : MeasurableSet[borel _] A)
    (hB : MeasurableSet[borel _] B) : (wadgeGame A B).IsDetermined := by
  refine GaleStewartGame.borel_determinacy ?_ fun x ↦ ⟨⟨0, trivial⟩⟩
  let : MeasurableSpace (ℕ → ℕ) := borel _
  have : BorelSpace (ℕ → ℕ) := ⟨rfl⟩
  let : MeasurableSpace (body (wadgeGame A B).tree) := borel _
  have : BorelSpace (body (wadgeGame A B).tree) := ⟨rfl⟩
  have hm (i : ℕ) : Measurable fun s : body (wadgeGame A B).tree ↦ moves i s.val :=
    ((continuous_moves i).comp continuous_subtype_val).measurable
  exact (((hm 0) hB).iff ((hm 1) hA)).compl

/-- **Wadge's lemma** in the Baire space: for [two](hyp:hA) [Borel sets](hyp:hB) of sequences,
[either B is a continuous preimage of A or the complement of A is one of B](goal). -/
theorem wadge_baire {A B : Set (ℕ → ℕ)} (hA : MeasurableSet[borel _] A)
    (hB : MeasurableSet[borel _] B) :
    (∃ f : (ℕ → ℕ) → ℕ → ℕ, Continuous f ∧ f ⁻¹' A = B) ∨
      ∃ g : (ℕ → ℕ) → ℕ → ℕ, Continuous g ∧ g ⁻¹' B = Aᶜ := by
  obtain ⟨p, S, hS⟩ := wadgeGame_isDetermined hA hB
  have hplay (z : ℕ → ℕ) := hS (play_mem_body S z)
  cases p with
  | zero =>
    right
    refine ⟨fun z ↦ moves 0 (play S z), continuous_moves_play S 0, ?_⟩
    ext z
    obtain ⟨s, hs, hsz⟩ := hplay z
    have h1 : moves 1 (play S z) = z := funext fun n ↦ play_opponent S z n
    have h2 : ¬ (moves 0 s.val ∈ B ↔ moves 1 s.val ∈ A) := hs
    rw [show s.val = play S z from hsz, h1] at h2
    simp only [mem_preimage, mem_compl_iff]
    tauto
  | one =>
    left
    refine ⟨fun z ↦ moves 1 (play S z), continuous_moves_play S 1, ?_⟩
    ext z
    obtain ⟨s, hs, hsz⟩ := hplay z
    have h1 : moves 0 (play S z) = z := funext fun n ↦ play_opponent S z n
    have h2 : ¬ ¬ (moves 0 s.val ∈ B ↔ moves 1 s.val ∈ A) := hs
    rw [show s.val = play S z from hsz, h1] at h2
    simp only [mem_preimage]
    tauto

/-- **Wadge's lemma** for zero-dimensional Polish spaces: for [Borel](hyp:hA) sets A and
[B](hyp:hB), [either B is a continuous preimage of A or the complement of A is one of B](goal). -/
theorem wadge_lemma {X Z : Type*} [TopologicalSpace X] [PolishSpace X] [Nonempty X]
    [TopologicalSpace Z] [PolishSpace Z] [Nonempty Z] (hX : HasClopenBasis X)
    (hZ : HasClopenBasis Z) {A : Set X} {B : Set Z} (hA : MeasurableSet[borel _] A)
    (hB : MeasurableSet[borel _] B) :
    (∃ f : Z → X, Continuous f ∧ f ⁻¹' A = B) ∨ ∃ g : X → Z, Continuous g ∧ g ⁻¹' B = Aᶜ := by
  obtain ⟨s, r, hs, hr, hrs⟩ := hX.exists_baire_retract
  obtain ⟨s', r', hs', hr', hrs'⟩ := hZ.exists_baire_retract
  rcases wadge_baire (hr.borel_measurable hA) (hr'.borel_measurable hB) with
    ⟨f, hf, h⟩ | ⟨g, hg, h⟩
  · refine Or.inl ⟨r ∘ f ∘ s', hr.comp (hf.comp hs'), ?_⟩
    rw [preimage_comp, preimage_comp, h, ← preimage_comp]
    ext z; simp [hrs']
  · refine Or.inr ⟨r' ∘ g ∘ s, hr'.comp (hg.comp hs), ?_⟩
    rw [preimage_comp, preimage_comp, h, ← preimage_compl, ← preimage_comp]
    ext x; simp [hrs]

end Papers.ComplexityPolishSubgroups20261115

#print axioms Papers.ComplexityPolishSubgroups20261115.wadge_lemma
