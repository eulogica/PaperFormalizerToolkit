module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeQuotientProjective
public import Mathlib.Order.WellFounded
public import Mathlib.SetTheory.ZFC.Basic
public import Mathlib.Topology.MetricSpace.PiNat

/-!
# Trees of counterexamples to a coded quotient witness

A closed section of a continuous presentation of the analytic failure set
gives a prefix tree for each fixed proposal. An ambient branch through
the tree is equivalent to failure. A membership-decreasing map already
defined on this tree rules out all such branches.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open MeasureTheory Set

universe u

local notation "Baire" => (ℕ → ℕ)

/-- The first `n` entries of a Baire real. -/
def realPrefix (b : Baire) (n : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin n => b i.val)

@[simp] theorem realPrefix_length (b : Baire) (n : ℕ) :
    (realPrefix b n).length = n := by
  simp [realPrefix]

@[simp] theorem realPrefix_getElem (b : Baire) (n i : ℕ)
    (hi : i < (realPrefix b n).length) : (realPrefix b n)[i] = b i := by
  simp [realPrefix]

theorem realPrefix_succ (b : Baire) (n : ℕ) :
    realPrefix b (n + 1) = realPrefix b n ++ [b n] := by
  simpa [realPrefix] using (List.ofFn_succ_last (f := fun i : Fin (n + 1) => b i.val))

/-- Every finite prefix of the real is a node of the tree. -/
def IsPrefixBranch (T : Set (List ℕ)) (b : Baire) : Prop :=
  ∀ n, realPrefix b n ∈ T

/-- Finite initial segments of points of a set in Baire space. -/
def closedPrefixTree (C : Set Baire) : Set (List ℕ) :=
  {s | ∃ b ∈ C, ∀ i (hi : i < s.length), b i = s[i]}

theorem take_mem_closedPrefixTree {C : Set Baire} {s : List ℕ}
    (hs : s ∈ closedPrefixTree C) (k : ℕ) :
    s.take k ∈ closedPrefixTree C := by
  obtain ⟨b, hb, hmatch⟩ := hs
  refine ⟨b, hb, ?_⟩
  intro i hi
  have hi' : i < s.length := by
    rw [List.length_take] at hi
    exact lt_of_lt_of_le hi (min_le_right _ _)
  simpa only [List.getElem_take] using hmatch i hi'

theorem isPrefixBranch_closedPrefixTree_iff {C : Set Baire} (hC : IsClosed C)
    (b : Baire) : IsPrefixBranch (closedPrefixTree C) b ↔ b ∈ C := by
  constructor
  · intro hBranch
    by_contra hNot
    have hb : b ∈ Cᶜ := hNot
    obtain ⟨v, ⟨center, n, rfl⟩, hMem, hSub⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)).exists_subset_of_mem_open
        hb hC.isOpen_compl
    obtain ⟨c, hc, hmatch⟩ := hBranch n
    have hCyl : c ∈ PiNat.cylinder center n := by
      apply PiNat.mem_cylinder_iff.mpr
      intro i hi
      have hPrefix : i < (realPrefix b n).length := by simpa only [realPrefix_length] using hi
      exact ((hmatch i hPrefix).trans (realPrefix_getElem b n i hPrefix)).trans
        (PiNat.mem_cylinder_iff.mp hMem i hi)
    exact (hSub hCyl) hc
  · intro hb n
    exact ⟨b, hb, fun i hi => (realPrefix_getElem b n i hi).symm⟩

/-- Closed sections presenting rejection of all proposals, including the
case in which there are no rejected proposals. -/
theorem exists_quotientFailureClosedSections :
    ∃ C : QuotientProposal → Set Baire, (∀ p, IsClosed (C p)) ∧
      ∀ p, p ∉ acceptedQuotientProposals ↔ (C p).Nonempty := by
  have h := analyticSet_compl_acceptedQuotientProposals
  rw [AnalyticSet] at h
  rcases h with hEmpty | ⟨f, hContinuous, hRange⟩
  · refine ⟨fun _ => ∅, fun _ => isClosed_empty, fun p => ?_⟩
    change p ∈ acceptedQuotientProposalsᶜ ↔ (∅ : Set Baire).Nonempty
    rw [hEmpty]
    simp
  · refine ⟨fun p => f ⁻¹' {p}, fun _ => isClosed_singleton.preimage hContinuous, fun p => ?_⟩
    change p ∈ acceptedQuotientProposalsᶜ ↔ (f ⁻¹' {p}).Nonempty
    rw [← hRange]
    change (∃ b, f b = p) ↔ ∃ b, f b ∈ ({p} : Set QuotientProposal)
    simp only [Set.mem_singleton_iff]

/-- A family of prefix-closed trees whose branches detect exactly the
proposals rejected by the arithmetic matrix. -/
theorem exists_quotientFailureTrees :
    ∃ T : QuotientProposal → Set (List ℕ),
      (∀ p s k, s ∈ T p → s.take k ∈ T p) ∧
      ∀ p, p ∉ acceptedQuotientProposals ↔ ∃ b, IsPrefixBranch (T p) b := by
  obtain ⟨C, hClosed, hFailure⟩ := exists_quotientFailureClosedSections
  refine ⟨fun p => closedPrefixTree (C p), fun p _ k hs => take_mem_closedPrefixTree hs k, ?_⟩
  intro p
  rw [hFailure p]
  exact exists_congr fun b => (isPrefixBranch_closedPrefixTree_iff (hClosed p) b).symm

/-- A membership-decreasing rank on tree nodes rules out any ambient
branch. The range can consist of arbitrary sets because membership
itself is well-founded. -/
theorem not_isPrefixBranch_of_mem_rank {T : Set (List ℕ)}
    (rank : T → ZFSet.{u})
    (hRank : ∀ (s : List ℕ) (i : ℕ) (hs : s ∈ T) (hs' : s ++ [i] ∈ T),
      rank ⟨s ++ [i], hs'⟩ ∈ rank ⟨s, hs⟩)
    (b : Baire) : ¬ IsPrefixBranch T b := by
  intro hBranch
  let nodes (n : ℕ) : T := ⟨realPrefix b n, hBranch n⟩
  have hNodes (n : ℕ) :
      nodes (n + 1) = ⟨realPrefix b n ++ [b n], realPrefix_succ b n ▸ hBranch (n + 1)⟩ :=
    Subtype.ext (realPrefix_succ b n)
  have hDown (n : ℕ) : rank (nodes (n + 1)) ∈ rank (nodes n) := by
    rw [hNodes n]
    exact hRank _ _ (hBranch n) _
  exact (wellFounded_iff_isEmpty_descending_chain.mp ZFSet.mem_wf).false
    ⟨fun n => rank (nodes n), hDown⟩

/-- A rank on the matched failure tree certifies acceptance of the
fixed proposal against all ambient reals. -/
theorem mem_acceptedQuotientProposals_of_mem_rank (p : QuotientProposal)
    {T : Set (List ℕ)}
    (hFailure : p ∉ acceptedQuotientProposals ↔ ∃ b, IsPrefixBranch T b)
    (rank : T → ZFSet.{u})
    (hRank : ∀ (s : List ℕ) (i : ℕ) (hs : s ∈ T) (hs' : s ++ [i] ∈ T),
      rank ⟨s ++ [i], hs'⟩ ∈ rank ⟨s, hs⟩) :
    p ∈ acceptedQuotientProposals := by
  classical
  by_contra hNot
  obtain ⟨b, hBranch⟩ := hFailure.mp hNot
  exact not_isPrefixBranch_of_mem_rank rank hRank b hBranch

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
