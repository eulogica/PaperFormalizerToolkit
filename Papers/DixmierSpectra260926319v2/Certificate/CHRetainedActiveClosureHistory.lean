module

public import Papers.DixmierSpectra260926319v2.Certificate.CHStageGeometry
public import Papers.DixmierSpectra260926319v2.Certificate.CHStageRelabeling
public import Papers.DixmierSpectra260926319v2.Certificate.GoodOrbitClosureStandardBorel

/-!
# Closure coordinates for a retained active history

The chosen active stages may have their labels in different standard Borel
spaces. Relabel each side by its actual residual closure equivalence. The
adjacent bonds are conjugated by the same equivalences.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.CHRetainedActiveClosureHistory

open Set TopologicalSpace

universe u v

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace G]
  [MeasurableSpace X] [StandardBorelSpace X]
  {P : BorelQuotientPresentation X}
  {hSmul : ∀ (g : G) (x : X), P.relation.r x (g • x)}
  {T : ℕ → Type v} [∀ n, MeasurableSpace (T n)] [∀ n, StandardBorelSpace (T n)]
  {side : ∀ n, CHQuotientSide (T := T n) P}
  {retained : ℕ → CHRetainedActionTopology G X} {H : ℕ → Set (Quotient P.relation)}
  (geo : ∀ n, CHActiveOrbitGeometry P hSmul (retained n) (H n) (side n))

local notation "RetainedTopology" =>
  (fun n : ℕ => CHRetainedActionTopology.topology (retained n))

local notation "ClosureLabel" =>
  (fun n : ℕ => CHActiveClosureLabel P hSmul (RetainedTopology n) (H n))

include geo

/-- The closure coordinates inherit the standard Borel structure along the
active stage's measurable equivalence. -/
theorem standardBorelSpace_label (n : ℕ) : StandardBorelSpace (ClosureLabel n) := by
  let e := (geo n).closureEquiv
  obtain ⟨s, hsBorel, hsPolish⟩ := (inferInstance : StandardBorelSpace (T n)).polish
  letI : TopologicalSpace (T n) := s
  letI : BorelSpace (T n) := hsBorel
  letI : PolishSpace (T n) := hsPolish
  letI : TopologicalSpace (ClosureLabel n) := s.induced e.symm
  have hBorel : BorelSpace (ClosureLabel n) := e.symm.measurableEmbedding.borelSpace ⟨rfl⟩
  have hPolish : PolishSpace (ClosureLabel n) := e.symm.toEquiv.polishSpace_induced
  exact ⟨⟨s.induced e.symm, hBorel, hPolish⟩⟩

/-- The original adjacent bond written in the actual closure coordinates. -/
def conjugateBond (bond : ∀ n, T (n + 1) → T n) :
    ∀ n, ClosureLabel (n + 1) → ClosureLabel n :=
  fun n => (geo n).closureEquiv ∘ bond n ∘ (geo (n + 1)).closureEquiv.symm

@[simp] theorem conjugateBond_equiv_apply (bond : ∀ n, T (n + 1) → T n)
    (n : ℕ) (t : T (n + 1)) :
    conjugateBond geo bond n ((geo (n + 1)).closureEquiv t) =
      (geo n).closureEquiv (bond n t) := by
  simp only [conjugateBond, Function.comp_apply, MeasurableEquiv.symm_apply_apply]

theorem measurable_conjugateBond (bond : ∀ n, T (n + 1) → T n)
    (hBond : ∀ n, Measurable (bond n)) (n : ℕ) :
    Measurable (conjugateBond geo bond n) :=
  (geo n).closureEquiv.measurable.comp ((hBond n).comp (geo (n + 1)).closureEquiv.symm.measurable)

theorem surjective_conjugateBond (bond : ∀ n, T (n + 1) → T n)
    (hBond : ∀ n, Function.Surjective (bond n)) (n : ℕ) :
    Function.Surjective (conjugateBond geo bond n) :=
  (geo n).closureEquiv.surjective.comp ((hBond n).comp (geo (n + 1)).closureEquiv.symm.surjective)

section History

variable [hClosureBorel : ∀ n, StandardBorelSpace
    (CHActiveClosureLabel P hSmul (CHRetainedActionTopology.topology (retained n)) (H n))]
  (hOldLe : ∀ n, H n ⊆ (side n).core)
  (hNextOld : ∀ n, (side n).core ⊆ H (n + 1))

include hOldLe hNextOld

/-- Regard selected active stages as a history whose labels are the actual
closures on their old residuals. -/
noncomputable def toHistory :
    @CHActiveClosureHistory G X _ _ _ _ P hSmul RetainedTopology H hClosureBorel where
  side n := by
    letI : StandardBorelSpace (ClosureLabel n) := hClosureBorel n
    exact (side n).relabel (geo n).closureEquiv
  closed_oldResidual n := by
    letI : TopologicalSpace X := RetainedTopology n
    have hClosed : @IsClosed X (RetainedTopology n) (P.quotientMap ⁻¹' H n)ᶜ :=
      (geo n).oldCoreClopen.compl.isClosed
    simpa only [preimage_compl] using hClosed
  old_le := hOldLe
  core_into_next_old := hNextOld
  label_orbit n x hx := (geo n).labelClosure x hx

@[simp] theorem toHistory_core (n : ℕ) :
    ((toHistory geo hOldLe hNextOld).side n).core = (side n).core := rfl

@[simp] theorem toHistory_label (n : ℕ) (q : ((side n).coreᶜ : Set (Quotient P.relation))) :
    ((toHistory geo hOldLe hNextOld).side n).label q = (geo n).closureEquiv ((side n).label q) := rfl

/-- The original label factorization gives exact factorization in the closure
coordinates for the conjugated adjacent bonds. -/
theorem factorsThroughNext_conjugateBond (bond : ∀ n, T (n + 1) → T n)
    (hFactor : ∀ n (q : ((side (n + 1)).coreᶜ : Set (Quotient P.relation))),
      bond n ((side (n + 1)).label q) =
        (side n).label ⟨q.val, fun h => q.property (hOldLe (n + 1) (hNextOld n h))⟩) :
    (toHistory geo hOldLe hNextOld).FactorsThroughNext (conjugateBond geo bond) := by
  intro n q
  change conjugateBond geo bond n ((geo (n + 1)).closureEquiv ((side (n + 1)).label q)) =
    (geo n).closureEquiv
      ((side n).label ⟨q.val, fun h => q.property (hOldLe (n + 1) (hNextOld n h))⟩)
  rw [conjugateBond_equiv_apply]
  exact congrArg (fun t : T n => (geo n).closureEquiv t) (hFactor n q)

end History

end Papers.DixmierSpectra260926319v2.Certificate.CHRetainedActiveClosureHistory
