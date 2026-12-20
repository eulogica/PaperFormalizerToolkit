module

public import Papers.DixmierSpectra260926319v2.Certificate.PublishedResults
public import Papers.DixmierSpectra260926319v2.Certificate.SmoothHullWitness

/-!
# Smooth hulls at countable joins

Part (3) of the smooth-hull lemma uses the same closed pieces in the initial topology,
every refinement in the sequence, and the join. The cited Polishness theorem supplies
the Polish structure of the join. The locus identity follows from the open-witness criterion.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

/-- Refining both factors refines their product topology. -/
theorem productTopology_mono {X Y : Type*}
    {tX sX : TopologicalSpace X} {tY sY : TopologicalSpace Y}
    (hX : tX ≤ sX) (hY : tY ≤ sY) :
    @instTopologicalSpaceProd X Y tX tY ≤ @instTopologicalSpaceProd X Y sX sY := by
  change induced Prod.fst tX ⊓ induced Prod.snd tY ≤
    induced Prod.fst sX ⊓ induced Prod.snd sY
  exact inf_le_inf (induced_mono hX) (induced_mono hY)

/-- A refinement preserves the same sequence of closed orbit-relation pieces. -/
def ClosedOrbitCover.refine {G X : Type*} [Group G] [MulAction G X]
    {t s : TopologicalSpace X} (K : @ClosedOrbitCover G X _ _ s) (h : t ≤ s) :
    @ClosedOrbitCover G X _ _ t := by
  refine @ClosedOrbitCover.mk G X _ _ t
    (@ClosedOrbitCover.piece G X _ _ s K) ?_ (@ClosedOrbitCover.covers G X _ _ s K)
  intro n
  exact IsClosed.mono
    (t₁ := @instTopologicalSpaceProd X X t t)
    (t₂ := @instTopologicalSpaceProd X X s s)
    (@ClosedOrbitCover.closed_piece G X _ _ s K n) (productTopology_mono h h)

/-- In an increasing join, a neighborhood contains a neighborhood from one stage. -/
theorem exists_open_stage_subset {X : Type*} (t : ℕ → TopologicalSpace X)
    (hIncreasing : Antitone t) {x : X} {U : Set X}
    (hU : @IsOpen X (iInf t) U) (hx : x ∈ U) :
    ∃ (m : ℕ) (V : Set X), @IsOpen X (t m) V ∧ x ∈ V ∧ V ⊆ U := by
  have hDirected : Directed (· ≥ ·) (fun m ↦ @nhds X (t m) x) := by
    intro i j
    exact ⟨max i j, nhds_mono (hIncreasing (le_max_left i j)),
      nhds_mono (hIncreasing (le_max_right i j))⟩
  have hNhds : U ∈ @nhds X (iInf t) x := by
    letI : TopologicalSpace X := iInf t
    exact hU.mem_nhds hx
  rw [nhds_iInf] at hNhds
  obtain ⟨m, hm⟩ := (Filter.mem_iInf_of_directed hDirected U).1 hNhds
  letI : TopologicalSpace X := t m
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hm
  exact ⟨m, V, hV, hxV, hVU⟩

section Join

variable {G X : Type*} [Group G] [MulAction G X] [tG : TopologicalSpace G]

/-- A countable increasing join still refines the initial topology, is Polish, has the same
Borel structure and continuous action, and satisfies the union identity for the locally closed
orbit loci (TeX 3570–3586). -/
theorem smoothHull_countable_join (tBase : TopologicalSpace X)
    (t : ℕ → TopologicalSpace X) (hBasePolish : @PolishSpace X tBase)
    (hPolish : ∀ m, @PolishSpace X (t m)) (hRefines : ∀ m, t m ≤ tBase)
    (hIncreasing : Antitone t)
    (hAction : ∀ m, @ContinuousSMul G X _ tG (t m))
    (K : @ClosedOrbitCover G X _ _ tBase) :
    iInf t ≤ tBase ∧ @PolishSpace X (iInf t) ∧ @borel X (iInf t) = @borel X tBase ∧
      @ContinuousSMul G X _ tG (iInf t) ∧
      @locallyClosedOrbitLocus G X _ _ (iInf t) =
        ⋃ m, @locallyClosedOrbitLocus G X _ _ (t m) := by
  have hJoinPolish : @PolishSpace X (iInf t) :=
    beckerKechris1996_theorem_5_1_3_b t hPolish (fun m ↦ hIncreasing (Nat.zero_le m))
  have hJoinRefines : iInf t ≤ tBase := (iInf_le t 0).trans (hRefines 0)
  have hJoinAction : @ContinuousSMul G X _ tG (iInf t) := by
    refine @ContinuousSMul.mk G X _ tG (iInf t) ?_
    apply continuous_iInf_rng.2
    intro m
    exact continuous_le_dom (productTopology_mono le_rfl (iInf_le t m))
      (hAction m).continuous_smul
  have hWindow (s : TopologicalSpace X) (hRefine : s ≤ tBase)
      (hsPolish : @PolishSpace X s) (hsAction : @ContinuousSMul G X _ tG s) (x : X) :
      x ∈ @locallyClosedOrbitLocus G X _ _ s ↔
        ∃ (U : Set X) (n : ℕ), @IsOpen X s U ∧
          @OrbitWindow G X _ _ s (K.refine hRefine) x U n := by
    exact @isLocallyClosed_orbit_iff_exists_orbitWindow G X _ _ tG s hsAction hsPolish
      (K.refine hRefine) x
  refine ⟨hJoinRefines, hJoinPolish,
    MeasureTheory.borel_eq_borel_of_le hJoinPolish hBasePolish hJoinRefines,
    hJoinAction, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨U, n, hU, ⟨g, hg⟩, hInside⟩ :=
      (hWindow (iInf t) hJoinRefines hJoinPolish hJoinAction x).1 hx
    obtain ⟨m, V, hV, hgV, hVU⟩ := exists_open_stage_subset t hIncreasing hU hg
    refine Set.mem_iUnion.2 ⟨m, (hWindow (t m) (hRefines m) (hPolish m) (hAction m) x).2 ?_⟩
    refine ⟨V, n, hV, ⟨g, hgV⟩, fun k hk ↦ ?_⟩
    simpa only [ClosedOrbitCover.refine] using hInside k (hVU hk)
  · intro x hx
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
    obtain ⟨U, n, hU, hWitness⟩ :=
      (hWindow (t m) (hRefines m) (hPolish m) (hAction m) x).1 hm
    exact (hWindow (iInf t) hJoinRefines hJoinPolish hJoinAction x).2
      ⟨U, n, hU.mono (iInf_le t m), by
        simpa only [OrbitWindow, ClosedOrbitCover.refine] using hWitness⟩

end Join

end Papers.DixmierSpectra260926319v2.Certificate

end
