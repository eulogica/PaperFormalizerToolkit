module

public import Papers.DixmierSpectra260926319v2.Certificate.CHRetainedActiveClosureHistory
public import Papers.DixmierSpectra260926319v2.Certificate.CHRetainedJoinGeometry
public import Papers.DixmierSpectra260926319v2.Certificate.CHCountableHistoryClosureIdentification

/-!
# Identifying the joined residual from a selected active history

The active stages on this side form a cofinal subsequence of the full
countable label history. Their retained topology and closure data give
the measurable identification of the joined residual. The inverse
remembers the labels at every stage of the full history.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

universe u

variable {G X : Type u} [Group G] [MulAction G X]
  [TopologicalSpace G] [SeparableSpace G]
  [mX : MeasurableSpace X] [StandardBorelSpace X]
  {T : ℕ → Type u} [∀ n, MeasurableSpace (T n)] [∀ n, StandardBorelSpace (T n)]

/-- Use the actual active geometric witnesses to identify the full label
paths with the good orbit closures of the countable limit residual. -/
theorem exists_CHActiveLimitClosureIdentification
    (P : BorelQuotientPresentation X)
    (hOrbit : ∀ (g : G) (x : X), P.relation.r x (g • x))
    (history : CHLabelBondHistory (T := T))
    (side : ∀ n, CHQuotientSide (T := T n) P)
    (hMonotone : Monotone (fun n => (side n).core))
    (hFactor : ∀ m n (h : m ≤ n)
      (q : ((side n).coreᶜ : Set (Quotient P.relation))),
      history.composite m n h ((side n).label q) =
        (side m).label ⟨q.val, fun hq => q.property (hMonotone h hq)⟩)
    (k : ℕ → ℕ) (hk : StrictMono k) (hCofinal : ∀ m, ∃ n, m ≤ k n)
    (retained : ℕ → CHRetainedActionTopology G X)
    (oldCore : ℕ → Set (Quotient P.relation))
    (geom : ∀ n, CHActiveOrbitGeometry P hOrbit (retained n) (oldCore n) (side (k n)))
    (hOldLe : ∀ n, oldCore n ⊆ (side (k n)).core)
    (hNextOld : ∀ n, (side (k n)).core ⊆ oldCore (n + 1))
    (hRefines : ∀ ⦃n m⦄, n ≤ m → (retained m).Refines (retained n))
    (hClopen : ∀ n, ∃ m,
      @IsClopen X (retained m).topology (P.quotientMap ⁻¹' (side (k n)).core)) :
    let U := activeResidualSubMulAction P (⋃ n, (side (k n)).core) hOrbit
    let t := ⨅ n, (retained n).topology
    let tU := TopologicalSpace.induced (Subtype.val : U → X) t
    ∃ joined : CHRetainedActionTopology G X,
      joined.topology = t ∧ (∀ n, joined.Refines (retained n)) ∧
      @IsClosed X t (U : Set X) ∧ @locallyClosedOrbitLocus G U _ _ tU = ∅ ∧
      ∃ hAvoid : ∀ (x : U) n, P.quotientMap x.val ∈ (side n).coreᶜ,
        ∃ e : CompatibleLabelPath history.adjacent ≃ᵐ GoodOrbitClosure G tU,
          ∀ (C : GoodOrbitClosure G tU) (x : U),
            C.val = @closure U tU (MulAction.orbit G x) →
              ∀ n, (e.symm C).val n = (side n).label ⟨P.quotientMap x.val, hAvoid x n⟩ := by
  let H (n : ℕ) := (side (k n)).core
  let U := activeResidualSubMulAction P (⋃ n, H n) hOrbit
  let t (n : ℕ) := (retained n).topology
  let tU := TopologicalSpace.induced (Subtype.val : U → X) (iInf t)
  obtain ⟨joined, hTopo, hRefine, hClosed, hNoLocal⟩ :=
    CHRetainedActionTopology.exists_join_with_residual P hOrbit retained hRefines H hClopen
      (fun n x hx => mem_iUnion_of_mem n ((geom n).locallyClosedCapture x hx))
  have hTopoEq : joined.topology = iInf t := hTopo
  have hClosedJoin : @IsClosed X (iInf t) (U : Set X) := by
    rw [← hTopoEq]
    exact hClosed
  have hResidual : @locallyClosedOrbitLocus G U _ _ tU = ∅ := by
    change @locallyClosedOrbitLocus G U _ _
      (TopologicalSpace.induced (Subtype.val : U → X) (iInf t)) = ∅
    rw [← hTopoEq]
    exact hNoLocal
  have hBorel : mX = @borel X (iInf t) := by
    rw [← hTopoEq]
    exact joined.borel.measurable_eq
  have hAvoid (x : U) (n : ℕ) : P.quotientMap x.val ∈ (side n).coreᶜ := by
    obtain ⟨m, hm⟩ := hCofinal n
    exact fun hx => x.property (mem_iUnion_of_mem m (hMonotone hm hx))
  let label (n : ℕ) (x : U) := (side n).label ⟨P.quotientMap x.val, hAvoid x n⟩
  let D (n : ℕ) := CHActiveClosureLabel P hOrbit (t n) (oldCore n)
  letI : ∀ n, StandardBorelSpace (D n) :=
    CHRetainedActiveClosureHistory.standardBorelSpace_label geom
  let d := CHRetainedActiveClosureHistory.toHistory geom hOldLe hNextOld
  let bond := CHRetainedActiveClosureHistory.conjugateBond geom (cofinalLabelPathBond history k hk)
  have hBondFactor : d.FactorsThroughNext bond :=
    CHRetainedActiveClosureHistory.factorsThroughNext_conjugateBond geom hOldLe hNextOld
      (cofinalLabelPathBond history k hk)
      (fun n q => hFactor (k n) (k (n + 1)) (hk (Nat.lt_succ_self n)).le q)
  have hComm (n : ℕ) (a : T (k (n + 1))) :
      (geom n).closureEquiv (cofinalLabelPathBond history k hk n a) =
        bond n ((geom (n + 1)).closureEquiv a) :=
    (CHRetainedActiveClosureHistory.conjugateBond_equiv_apply geom
      (cofinalLabelPathBond history k hk) n a).symm
  have hLabelFactor (n : ℕ) (x : U) : history.adjacent n (label (n + 1) x) = label n x := by
    have h := hFactor n (n + 1) (Nat.le_succ n)
      ⟨P.quotientMap x.val, hAvoid x (n + 1)⟩
    have hBond := history.composite_step n n le_rfl (label (n + 1) x)
    rw [history.composite_refl] at hBond
    exact hBond.symm.trans h
  obtain ⟨e, _, _, _, _, hInverse⟩ :=
    d.exists_countableHistoryClosureIdentification
      (fun _ _ h => (hRefines h).1) (fun n => (retained n).polish)
      (fun n => (retained n).action) (retained 0).cover hBorel hClosedJoin hResidual
      history k hk hCofinal bond hBondFactor (fun n => (geom n).closureEquiv)
      hComm label hLabelFactor (fun _ _ => rfl)
  exact ⟨joined, hTopo, hRefine, hClosedJoin, hResidual, hAvoid, e, hInverse⟩

end Papers.DixmierSpectra260926319v2.Certificate
