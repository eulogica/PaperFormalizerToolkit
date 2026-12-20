module

public import Papers.DixmierSpectra260926319v2.Certificate.CHActiveLimitGeometry

/-!
# Joined closure geometry on the full countable residual

The active stages select the closure coordinates. Cofinality aligns their
union of cores and their topology join with the full history, even when
some stages are idle on this side.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

universe u

variable {G X : Type u} [Group G] [MulAction G X] [TopologicalSpace G]
  [MeasurableSpace X] [StandardBorelSpace X]
  {T : ℕ → Type u} [∀ n, MeasurableSpace (T n)] [∀ n, StandardBorelSpace (T n)]

/-- The active steps needed to identify the joined residual of one side. -/
structure CHCofinalActiveSide
    (P : BorelQuotientPresentation X)
    (hOrbit : ∀ (g : G) (x : X), P.relation.r x (g • x))
    (side : ∀ n, CHQuotientSide (T := T n) P)
    (retained : ℕ → CHRetainedActionTopology G X) where
  index : ℕ → ℕ
  strictMono : StrictMono index
  cofinal : ∀ m, ∃ n, m ≤ index n
  oldCore : ℕ → Set (Quotient P.relation)
  active : ∀ n, CHActiveOrbitGeometry P hOrbit (retained (index n)) (oldCore n) (side (index n))
  old_le : ∀ n, oldCore n ⊆ (side (index n)).core
  into_next_old : ∀ n, (side (index n)).core ⊆ oldCore (n + 1)
  clopen_later : ∀ n, ∃ m,
    @IsClopen X (retained (index m)).topology (P.quotientMap ⁻¹' (side (index n)).core)

namespace CHCofinalActiveSide

/-- The full history's compatible labels describe the good orbit closures on
its full joined residual and recover its labels at every coordinate. -/
theorem exists_joinedClosure [SeparableSpace G]
    {P : BorelQuotientPresentation X}
    {hOrbit : ∀ (g : G) (x : X), P.relation.r x (g • x)}
    {side : ∀ n, CHQuotientSide (T := T n) P}
    {retained : ℕ → CHRetainedActionTopology G X}
    (active : CHCofinalActiveSide P hOrbit side retained)
    (history : CHLabelBondHistory (T := T))
    (hMonotone : Monotone (fun n => (side n).core))
    (hFactor : ∀ m n (h : m ≤ n) (q : ((side n).coreᶜ : Set (Quotient P.relation))),
      history.composite m n h ((side n).label q) =
        (side m).label ⟨q.val, fun hq => q.property (hMonotone h hq)⟩)
    (hRefines : ∀ ⦃n m⦄, n ≤ m → (retained m).Refines (retained n)) :
    let H := ⋃ n, (side n).core
    let U := activeResidualSubMulAction P H hOrbit
    ∃ joined : CHRetainedActionTopology G X,
      joined.topology = (⨅ n, (retained n).topology) ∧
      (∀ n, joined.Refines (retained n)) ∧
      @IsClosed X joined.topology (P.quotientMap ⁻¹' Hᶜ) ∧
      let tU := TopologicalSpace.induced (Subtype.val : U → X) joined.topology
      @locallyClosedOrbitLocus G U _ _ tU = ∅ ∧
      ∃ e : CompatibleLabelPath history.adjacent ≃ᵐ GoodOrbitClosure G tU,
        ∀ (C : GoodOrbitClosure G tU) (x : U),
          C.val = @closure U tU (MulAction.orbit G x) →
          ∀ n, (e.symm C).val n = (side n).label
            ⟨P.quotientMap x.val, fun h => x.property (mem_iUnion_of_mem n h)⟩ := by
  have hUnion : (⋃ n, (side (active.index n)).core) = ⋃ n, (side n).core :=
    hMonotone.iSup_comp_eq active.cofinal
  obtain ⟨joined, hTopology, hSelected, hClosed, hNoLocal, hAvoid, e, hLabels⟩ :=
    exists_CHActiveLimitClosureIdentification P hOrbit history side hMonotone hFactor
      active.index active.strictMono active.cofinal (fun n => retained (active.index n))
      active.oldCore active.active active.old_le active.into_next_old
      (fun _ _ h => hRefines (active.strictMono.monotone h)) active.clopen_later
  have hAll (n : ℕ) : joined.Refines (retained n) := by
    obtain ⟨m, hm⟩ := active.cofinal n
    exact (hSelected m).trans (hRefines hm)
  have hJoin : joined.topology = (⨅ n, (retained n).topology) := by
    apply le_antisymm
    · exact le_iInf fun n => (hAll n).1
    · rw [hTopology]
      exact le_iInf fun n => iInf_le (fun m => (retained m).topology) (active.index n)
  let Result (H : Set (Quotient P.relation)) (topology : TopologicalSpace X) : Prop :=
    let U := activeResidualSubMulAction P H hOrbit
    let tU := TopologicalSpace.induced (Subtype.val : U → X) topology
    @IsClosed X topology (U : Set X) ∧ @locallyClosedOrbitLocus G U _ _ tU = ∅ ∧
      ∃ avoid : ∀ (x : U) n, P.quotientMap x.val ∈ (side n).coreᶜ,
        ∃ equiv : CompatibleLabelPath history.adjacent ≃ᵐ GoodOrbitClosure G tU,
          ∀ (C : GoodOrbitClosure G tU) (x : U),
            C.val = @closure U tU (MulAction.orbit G x) →
              ∀ n, (equiv.symm C).val n = (side n).label ⟨P.quotientMap x.val, avoid x n⟩
  let selectedTopology : TopologicalSpace X := ⨅ n, (retained (active.index n)).topology
  have hSelectedResult : Result (⋃ n, (side (active.index n)).core) selectedTopology :=
    ⟨hClosed, hNoLocal, hAvoid, e, hLabels⟩
  have hFullAtSelectedTopology : Result (⋃ n, (side n).core) selectedTopology :=
    Eq.mp (congrArg (fun H => Result H selectedTopology) hUnion) hSelectedResult
  have hFullResult : Result (⋃ n, (side n).core) joined.topology :=
    Eq.mp (congrArg (Result (⋃ n, (side n).core)) hTopology.symm) hFullAtSelectedTopology
  obtain ⟨hClosedFull, hNoLocalFull, _, eFull, hLabelsFull⟩ := hFullResult
  refine ⟨joined, hJoin, hAll, hClosedFull, hNoLocalFull, eFull, ?_⟩
  intro C x hC n
  exact hLabelsFull C x hC n

end CHCofinalActiveSide

end Papers.DixmierSpectra260926319v2.Certificate
