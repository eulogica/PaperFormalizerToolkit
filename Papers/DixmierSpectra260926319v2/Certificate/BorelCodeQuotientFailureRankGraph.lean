module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeQuotientFailureTrees
public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeTransitiveNumberGraphs

/-!
# A contained rank graph for the failure tree

A transitive carrier containing omega and a rank graph can certify an
ambient proposal. The internal graph is read at the actual finite
ordinal encoding of each list of naturals.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Papers.DixmierSpectra260926319v2.ModelTheory

universe u

variable {carrier : Set ZFSet.{u}}

/-- Read an arbitrary set-valued graph at an encoded finite path. -/
def ReadsPrefixRank (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) (graph : carrier) (s : List ℕ)
    (value : carrier) : Prop :=
  ReadsUnaryNumberGraph (setMembershipModel carrier) graph
    ((standardOmegaOfTransitive carrier hTrans hOmega).numeral (Encodable.encode s)) value

theorem readsPrefixRank_iff (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) (graph : carrier) (s : List ℕ) (value : carrier) :
    ReadsPrefixRank hTrans hOmega graph s value ↔
      ZFSet.pair (setNumeral (Encodable.encode s)) value.val ∈ graph.val := by
  let N := standardOmegaOfTransitive carrier hTrans hOmega
  constructor
  · rintro ⟨entry, hEntry, hPair⟩
    have hEq := (model_kuratowskiPair_iff hTrans (N.numeral (Encodable.encode s)) value entry).mp
      hPair
    change entry.val = ZFSet.pair (setNumeral (Encodable.encode s)) value.val at hEq
    change entry.val ∈ graph.val at hEntry
    rwa [hEq] at hEntry
  · intro h
    let entry : carrier := ⟨_, hTrans graph.property h⟩
    exact ⟨entry, h, (model_kuratowskiPair_iff hTrans (N.numeral (Encodable.encode s)) value
      entry).mpr rfl⟩

/-- Contained ranks on a matching tree suffice, even for reals outside the
carrier. Totality and decrease concern the graph reads at the tree nodes. -/
theorem mem_acceptedQuotientProposals_of_internal_rank_graph
    (p : QuotientProposal) {T : Set (List ℕ)}
    (hFailure : p ∉ acceptedQuotientProposals ↔ ∃ b, IsPrefixBranch T b)
    (hTrans : IsTransitiveCarrier carrier) (hOmega : ZFSet.omega.{u} ∈ carrier)
    (graph : carrier)
    (hTotal : ∀ s ∈ T, ∃ value, ReadsPrefixRank hTrans hOmega graph s value)
    (hDown : ∀ (s : List ℕ) (i : ℕ) (x y : carrier),
      s ∈ T → s ++ [i] ∈ T → ReadsPrefixRank hTrans hOmega graph s x →
      ReadsPrefixRank hTrans hOmega graph (s ++ [i]) y →
      (setMembershipModel carrier).mem y x) :
    p ∈ acceptedQuotientProposals := by
  classical
  have hRead (s : T) : ∃ value, ReadsPrefixRank hTrans hOmega graph s.val value :=
    hTotal s.val s.property
  let rank (s : T) : carrier := (hRead s).choose
  have hRank (s : T) : ReadsPrefixRank hTrans hOmega graph s.val (rank s) :=
    (hRead s).choose_spec
  apply mem_acceptedQuotientProposals_of_mem_rank p hFailure (fun s => (rank s).val)
  intro s i hs hs'
  exact hDown s i (rank ⟨s, hs⟩) (rank ⟨s ++ [i], hs'⟩) hs hs'
    (hRank ⟨s, hs⟩) (hRank ⟨s ++ [i], hs'⟩)

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
