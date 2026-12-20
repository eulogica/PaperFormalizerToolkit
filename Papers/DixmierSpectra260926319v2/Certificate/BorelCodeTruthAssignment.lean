module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeBranches
import Lean.Elab.Tactic.Omega

/-!
# Truth assignments for represented Borel sets

A second real assigns a bit to each reachable node. The assignment
satisfies the empty, generator, complement and union equations. At
the root it decides membership in the given denotation.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode

open Set

/-- The addresses obtained from the root by finitely many active steps. -/
inductive ReachableFrom (labels : Labels) (root : Address) : Address → Prop
  | root : ReachableFrom labels root root
  | step {p q : Address} : ReachableFrom labels root p → Child labels q p →
      ReachableFrom labels root q

/-- The local truth equations for a real assigning bits to the nodes. -/
structure NodeTruth (labels : Labels) (leaf : ℕ → Prop) (v : Labels) (p : Address) : Prop where
  bit : v p = 0 ∨ v p = 1
  empty : labels p = 0 → v p = 0
  basic : ∀ n, labels p = n + 3 → (v p = 1 ↔ leaf n)
  compl : labels p = 1 → (v p = 1 ↔ v (p ++ [0]) = 0)
  iUnion : labels p = 2 → (v p = 1 ↔ ∃ n, v (p ++ [n]) = 1)

/-- The truth real must satisfy the local equations at every reachable node. -/
def TruthAssignment (labels : Labels) (leaf : ℕ → Prop) (root : Address) (r : ℕ → ℕ) : Prop :=
  ∀ p, ReachableFrom labels root p → NodeTruth labels leaf (labelsOfReal r) p

private theorem bit_zero_iff_not_one {n : ℕ} (h : n = 0 ∨ n = 1) : n = 0 ↔ n ≠ 1 := by
  rcases h with h | h <;> simp [h]

private theorem DenotesAt.exists_child {X : Type*} {labels : Labels} {g : ℕ → Set X}
    {p q : Address} {S : Set X} (h : DenotesAt labels g p S) (hChild : Child labels q p) :
    ∃ T, DenotesAt labels g q T := by
  obtain ⟨n, rfl, hNode⟩ := hChild
  cases h with
  | empty hTag => simp [hTag] at hNode
  | basic k hTag => rcases hNode with hTwo | ⟨hOne, _⟩ <;> omega
  | compl hTag hD =>
      have hn : n = 0 := by simpa [hTag] using hNode
      subst n
      exact ⟨_, hD⟩
  | iUnion T _ hD => exact ⟨T n, hD n⟩

private theorem DenotesAt.exists_reachable {X : Type*} {labels : Labels} {g : ℕ → Set X}
    {root p : Address} {S : Set X} (h : DenotesAt labels g root S)
    (hp : ReachableFrom labels root p) : ∃ T, DenotesAt labels g p T := by
  induction hp with
  | root => exact ⟨S, h⟩
  | step _ hChild ih =>
      obtain ⟨T, hT⟩ := ih
      exact hT.exists_child hChild

private noncomputable def semanticBits {X : Type*} (labels : Labels) (g : ℕ → Set X)
    (x : X) : Labels := by
  classical
  exact fun p => if ∃ S, DenotesAt labels g p S ∧ x ∈ S then 1 else 0

private theorem semanticBits_bit {X : Type*} (labels : Labels) (g : ℕ → Set X) (x : X)
    (p : Address) : semanticBits labels g x p = 0 ∨ semanticBits labels g x p = 1 := by
  classical
  by_cases h : ∃ S, DenotesAt labels g p S ∧ x ∈ S <;> simp [semanticBits, h]

private theorem semanticBits_one_iff {X : Type*} {labels : Labels} {g : ℕ → Set X}
    {x : X} {p : Address} {S : Set X} (hS : DenotesAt labels g p S) :
    semanticBits labels g x p = 1 ↔ x ∈ S := by
  classical
  have hExists : (∃ T, DenotesAt labels g p T ∧ x ∈ T) ↔ x ∈ S := by
    constructor
    · rintro ⟨T, hT, hx⟩
      exact (hT.mem_iff_of_generatorAgreement (fun _ => Iff.rfl) hS).mp hx
    · intro hx
      exact ⟨S, hS, hx⟩
  by_cases hx : x ∈ S <;> simp [semanticBits, hExists, hx]

private theorem semanticBits_zero_iff {X : Type*} {labels : Labels} {g : ℕ → Set X}
    {x : X} {p : Address} {S : Set X} (hS : DenotesAt labels g p S) :
    semanticBits labels g x p = 0 ↔ x ∉ S :=
  (bit_zero_iff_not_one (semanticBits_bit labels g x p)).trans
    (not_congr (semanticBits_one_iff hS))

private theorem semanticBits_nodeTruth {X : Type*} {labels : Labels} {g : ℕ → Set X}
    (x : X) {p : Address} {S : Set X} (hS : DenotesAt labels g p S) :
    NodeTruth labels (fun n => x ∈ g n) (semanticBits labels g x) p := by
  refine ⟨semanticBits_bit labels g x p, ?_, ?_, ?_, ?_⟩
  · intro hTag
    cases hS with
    | empty _ => exact (semanticBits_zero_iff (DenotesAt.empty hTag)).mpr (Set.notMem_empty x)
    | basic n hn => omega
    | compl hOne _ => omega
    | iUnion T hTwo _ => omega
  · intro n hTag
    cases hS with
    | empty hZero => omega
    | basic k hk =>
        have he : k = n := by omega
        subst k
        exact semanticBits_one_iff (DenotesAt.basic n hTag)
    | compl hOne _ => omega
    | iUnion T hTwo _ => omega
  · intro hTag
    cases hS with
    | empty hZero => omega
    | basic k hk => omega
    | compl _ hD =>
        exact (semanticBits_one_iff (DenotesAt.compl hTag hD)).trans
          (semanticBits_zero_iff hD).symm
    | iUnion T hTwo _ => omega
  · intro hTag
    cases hS with
    | empty hZero => omega
    | basic k hk => omega
    | compl hOne _ => omega
    | iUnion T _ hD =>
        exact (semanticBits_one_iff (DenotesAt.iUnion T hTag hD)).trans
          (mem_iUnion.trans (exists_congr fun n => (semanticBits_one_iff (hD n)).symm))

private theorem semanticBits_truthAssignment {X : Type*} {labels : Labels}
    {g : ℕ → Set X} {root : Address} {S : Set X}
    (hS : DenotesAt labels g root S) (x : X) :
    TruthAssignment labels (fun n => x ∈ g n) root (serialize (semanticBits labels g x)) := by
  intro p hp
  rw [labelsOfReal_serialize]
  obtain ⟨T, hT⟩ := hS.exists_reachable hp
  exact semanticBits_nodeTruth x hT

/-- The same truth-real construction works uniformly for every labeled
tree with a denotation, for a fixed sequence of generators. -/
theorem exists_uniformTruthReal {X : Type*} (g : ℕ → Set X) :
    ∃ witness : Labels → X → ℕ → ℕ,
      ∀ (labels : Labels) (root : Address) (S : Set X),
        DenotesAt labels g root S →
        ∀ x, TruthAssignment labels (fun n => x ∈ g n) root (witness labels x) :=
  ⟨fun labels x => serialize (semanticBits labels g x),
    fun _ _ _ hS x => semanticBits_truthAssignment hS x⟩

/-- Every denotation has a truth real for the generator membership
tests at a given point. -/
theorem DenotesAt.exists_truthAssignment {X : Type*} {labels : Labels} {g : ℕ → Set X}
    {root : Address} {S : Set X} (hS : DenotesAt labels g root S) (x : X) :
    ∃ r : ℕ → ℕ, TruthAssignment labels (fun n => x ∈ g n) root r :=
  ⟨serialize (semanticBits labels g x), semanticBits_truthAssignment hS x⟩

/-- Every valid truth real agrees with membership in a denotation
at every reachable node. -/
theorem DenotesAt.truthAssignment_iff_mem {X : Type*} {labels : Labels} {g : ℕ → Set X}
    {root : Address} {r : ℕ → ℕ} {x : X}
    (hTruth : TruthAssignment labels (fun n => x ∈ g n) root r)
    {p : Address} {S : Set X} (hS : DenotesAt labels g p S)
    (hp : ReachableFrom labels root p) : labelsOfReal r p = 1 ↔ x ∈ S := by
  induction hS with
  | empty hTag =>
      rw [(hTruth _ hp).empty hTag]
      simp
  | basic n hTag =>
      exact (hTruth _ hp).basic n hTag
  | compl hTag _ ih =>
      have hReach := ReachableFrom.step hp ⟨0, rfl, Or.inr ⟨hTag, rfl⟩⟩
      exact ((hTruth _ hp).compl hTag).trans
        ((bit_zero_iff_not_one (hTruth _ hReach).bit).trans (not_congr (ih hReach)))
  | iUnion T hTag _ ih =>
      exact ((hTruth _ hp).iUnion hTag).trans
        ((exists_congr fun n => ih n (ReachableFrom.step hp ⟨n, rfl, Or.inl hTag⟩)).trans
          mem_iUnion.symm)

/-- Membership in a represented set has a real witness with root bit one. -/
theorem Represents.mem_iff_exists_truthAssignment {X : Type*} {g : ℕ → Set X}
    {r : ℕ → ℕ} {S : Set X} (hS : Represents g r S) (x : X) :
    x ∈ S ↔ ∃ v : ℕ → ℕ,
      TruthAssignment (labelsOfReal r) (fun n => x ∈ g n) [] v ∧ labelsOfReal v [] = 1 := by
  constructor
  · intro hx
    obtain ⟨v, hv⟩ := hS.2.exists_truthAssignment x
    exact ⟨v, hv, (hS.2.truthAssignment_iff_mem hv .root).mpr hx⟩
  · rintro ⟨v, hv, hOne⟩
    exact (hS.2.truthAssignment_iff_mem hv .root).mp hOne

/-- Nonmembership in a represented set has a real witness with root bit zero. -/
theorem Represents.not_mem_iff_exists_truthAssignment {X : Type*} {g : ℕ → Set X}
    {r : ℕ → ℕ} {S : Set X} (hS : Represents g r S) (x : X) :
    x ∉ S ↔ ∃ v : ℕ → ℕ,
      TruthAssignment (labelsOfReal r) (fun n => x ∈ g n) [] v ∧ labelsOfReal v [] = 0 := by
  have hZero (v : ℕ → ℕ)
      (hv : TruthAssignment (labelsOfReal r) (fun n => x ∈ g n) [] v) :
      labelsOfReal v [] = 0 ↔ x ∉ S :=
    (bit_zero_iff_not_one (hv [] .root).bit).trans
      (not_congr (hS.2.truthAssignment_iff_mem hv .root))
  constructor
  · intro hx
    obtain ⟨v, hv⟩ := hS.2.exists_truthAssignment x
    exact ⟨v, hv, (hZero v hv).mpr hx⟩
  · rintro ⟨v, hv, hBit⟩
    exact (hZero v hv).mp hBit

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode
