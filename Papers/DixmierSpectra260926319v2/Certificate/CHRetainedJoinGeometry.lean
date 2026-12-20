module

public import Papers.DixmierSpectra260926319v2.Certificate.CHStageGeometry
public import Papers.DixmierSpectra260926319v2.Certificate.CHLimitResidual

/-!
# The retained action topology at a countable join

Under the clopen tests and orbit capture conditions, the increasing join
has the fixed cover, and its union residual has no locally closed orbit.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.CHRetainedActionTopology

open Set TopologicalSpace

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G]
  [MeasurableSpace X] [StandardBorelSpace X]

/-- Take the actual join of a countable refinement history, retaining
the common cover. The remaining residual is closed and has no locally
closed orbit. -/
theorem exists_join_with_residual
    (P : BorelQuotientPresentation X)
    (hOrbit : ∀ (g : G) (x : X), P.relation.r x (g • x))
    (stages : ℕ → CHRetainedActionTopology G X)
    (hRefines : ∀ ⦃n m⦄, n ≤ m → (stages m).Refines (stages n))
    (H : ℕ → Set (Quotient P.relation))
    (hClopen : ∀ n, ∃ m, @IsClopen X (stages m).topology (P.quotientMap ⁻¹' H n))
    (hCaptured : ∀ n x, x ∈ @locallyClosedOrbitLocus G X _ _ (stages n).topology →
      P.quotientMap x ∈ ⋃ k, H k) :
    let U := activeResidualSubMulAction P (⋃ n, H n) hOrbit
    ∃ joined : CHRetainedActionTopology G X,
      joined.topology = (⨅ n, (stages n).topology) ∧
      (∀ n, joined.Refines (stages n)) ∧
      @IsClosed X joined.topology (P.quotientMap ⁻¹' (⋃ n, H n)ᶜ) ∧
      @locallyClosedOrbitLocus G U _ _
        (TopologicalSpace.induced (Subtype.val : U → X) joined.topology) = ∅ := by
  letI : TopologicalSpace X := (stages 0).topology
  letI : PolishSpace X := (stages 0).polish
  letI : BorelSpace X := (stages 0).borel
  let t := fun n => (stages n).topology
  obtain ⟨hRefine, hPolish, hBorel, hAction, hClosed, _, _, _, _, _, hNoLocal⟩ :=
    countableJoin_residual_withoutLocallyClosedOrbits P (stages 0).cover hOrbit
      t (fun n => (stages n).polish) (fun n => (hRefines (Nat.zero_le n)).1)
      (fun _ _ h => (hRefines h).1) (fun n => (stages n).action)
      H hClopen hCaptured
  let joined : CHRetainedActionTopology G X :=
    ⟨iInf t, hPolish, hBorel, hAction, (stages 0).cover.refine hRefine⟩
  refine ⟨joined, rfl, ?_, hClosed, hNoLocal⟩
  intro n
  exact ⟨iInf_le t n, (hRefines (Nat.zero_le n)).2.symm⟩

end Papers.DixmierSpectra260926319v2.Certificate.CHRetainedActionTopology
