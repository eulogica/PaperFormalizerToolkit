module

public import Papers.DixmierSpectra260926319v2.Certificate.CHFullPathClosureIdentification
public import Papers.DixmierSpectra260926319v2.Certificate.CHCofinalLabelRestriction
public import Papers.DixmierSpectra260926319v2.Certificate.CHLabelPathRelabeling

/-!
# Identification from the full countable history

A cofinal choice of active stages reads the corresponding coordinates
of the full path. Every residual point has a full history label, so
realization of the selected active path also proves that the cofinal
restriction has the required range. The resulting equivalence recovers
the label at every original stage.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.CHActiveClosureHistory

open Set TopologicalSpace

universe u

variable {G X : Type u} [Group G] [MulAction G X]
  [tG : TopologicalSpace G] [SeparableSpace G]
  [mX : MeasurableSpace X] [StandardBorelSpace X]
  {P : BorelQuotientPresentation X}
  {hOrbit : ∀ (g : G) (x : X), P.relation.r x (g • x)}
  {t : ℕ → TopologicalSpace X} {H : ℕ → Set (Quotient P.relation)}
  [∀ n, StandardBorelSpace (CHActiveClosureLabel P hOrbit (t n) (H n))]
  (d : CHActiveClosureHistory P hOrbit t H)

local notation "U" =>
  activeResidualSubMulAction P (⋃ n, CHQuotientSide.core (CHActiveClosureHistory.side d n)) hOrbit
local notation "tU" => TopologicalSpace.induced (Subtype.val : U → X) (iInf t)

/-- TeX 4201–4240. Actual cofinal closure coordinates give a Borel
identification with the full historical path. Realization and its inverse
recover also the intervening labels. -/
theorem exists_countableHistoryClosureIdentification
    (hIncreasing : Antitone t) (hPolish : ∀ n, @PolishSpace X (t n))
    (hAction : ∀ n, @ContinuousSMul G X _ tG (t n))
    (K : @ClosedOrbitCover G X _ _ (t 0))
    (hBorel : mX = @borel X (iInf t))
    (hClosed : @IsClosed X (iInf t) (U : Set X))
    (hNoLocal : @locallyClosedOrbitLocus G U _ _ tU = ∅)
    {T : ℕ → Type u} [∀ n, MeasurableSpace (T n)] [∀ n, StandardBorelSpace (T n)]
    (history : CHLabelBondHistory (T := T)) (k : ℕ → ℕ) (hk : StrictMono k)
    (hCofinal : ∀ m, ∃ n, m ≤ k n)
    (bond : ∀ n, CHActiveClosureLabel P hOrbit (t (n + 1)) (H (n + 1)) →
      CHActiveClosureLabel P hOrbit (t n) (H n))
    (hFactor : d.FactorsThroughNext bond)
    (eCoord : ∀ n, T (k n) ≃ᵐ CHActiveClosureLabel P hOrbit (t n) (H n))
    (hComm : ∀ n (x : T (k (n + 1))),
      eCoord n (cofinalLabelPathBond history k hk n x) = bond n (eCoord (n + 1) x))
    (label : ∀ n, U → T n)
    (hLabelFactor : ∀ n x, history.adjacent n (label (n + 1) x) = label n x)
    (hSelected : ∀ n x, eCoord n (label (k n) x) =
      (d.labelPathOfResidual bond hFactor x).val n) :
    ∃ e : CompatibleLabelPath history.adjacent ≃ᵐ GoodOrbitClosure G tU,
      ∃ r : CompatibleLabelPath history.adjacent → U, Measurable r ∧
        (∀ p n, label n (r p) = p.val n) ∧
        (∀ p, (e p).val = @closure U tU (MulAction.orbit G (r p))) ∧
        ∀ (C : GoodOrbitClosure G tU) (x : U),
          C.val = @closure U tU (MulAction.orbit G x) →
            ∀ n, (e.symm C).val n = label n x := by
  letI : StandardBorelSpace (CompatibleLabelPath history.adjacent) :=
    standardBorelSpace_compatibleLabelPath history.adjacent history.measurable_adjacent
  obtain ⟨relabel, hRelabel, hRelabelBij, hRelabelApply⟩ :=
    exists_measurable_labelPathRelabeling (cofinalLabelPathBond history k hk) bond eCoord hComm
  let select := relabel ∘ cofinalCompatibleLabelRestriction history k hk
  have hSelect : Measurable select :=
    hRelabel.comp (measurable_cofinalCompatibleLabelRestriction history k hk)
  have hSelectInj : Function.Injective select :=
    hRelabelBij.injective.comp (injective_cofinalCompatibleLabelRestriction history k hk hCofinal)
  let pointPath (x : U) : CompatibleLabelPath history.adjacent := ⟨fun n => label n x, fun n =>
    hLabelFactor n x⟩
  have hPointPath (x : U) : select (pointPath x) = d.labelPathOfResidual bond hFactor x := by
    apply Subtype.ext
    funext n
    change (relabel (cofinalCompatibleLabelRestriction history k hk (pointPath x))).val n = _
    rw [hRelabelApply]
    exact hSelected n x
  have hSelectSurj : Function.Surjective select := by
    obtain ⟨chooseRep, _, hRealizes⟩ :=
      d.exists_cofinalRepresentative hIncreasing bond hFactor hPolish hAction K hBorel
    intro p
    refine ⟨pointPath (chooseRep p), (hPointPath (chooseRep p)).trans ?_⟩
    exact Subtype.ext (funext (hRealizes p).1)
  obtain ⟨e, r, hr, hrPath, hClosure, hInverse⟩ :=
    d.exists_fullPathClosureIdentification bond hFactor hIncreasing hPolish hAction K hBorel
      hClosed hNoLocal select hSelect ⟨hSelectInj, hSelectSurj⟩
  refine ⟨e, r, hr, ?_, hClosure, ?_⟩
  · intro p n
    have he : pointPath (r p) = p :=
      hSelectInj ((hPointPath (r p)).trans (hrPath p))
    exact congrArg (fun p : CompatibleLabelPath history.adjacent => p.val n) he
  · intro C x hx n
    have he : e.symm C = pointPath x :=
      hSelectInj ((hInverse C x hx).trans (hPointPath x).symm)
    exact congrArg (fun p : CompatibleLabelPath history.adjacent => p.val n) he

end Papers.DixmierSpectra260926319v2.Certificate.CHActiveClosureHistory
