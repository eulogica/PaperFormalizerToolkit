module

public import Papers.DixmierSpectra260926319v2.Certificate.WellFoundedHistoryRecursion
public import Papers.DixmierSpectra260926319v2.Certificate.CHOrdinalLimitExtensions

/-!
# Constructing coherent CH histories by well-founded recursion

A stage packages its own label space and measurable structure. An entry
stores the incoming transitions and the source stages they refer to.
The local condition identifies these sources with the actual predecessors
and requires composition. The recursion retains any additional stage
data and verifies its prescribed local invariants.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

universe u v w

section Packaging

variable {X Y : Type u}
  [mX : MeasurableSpace X] [bX : StandardBorelSpace X]
  [mY : MeasurableSpace Y] [bY : StandardBorelSpace Y]

/-- A quotient stage together with its varying label space and dictionaries. -/
structure CHStagePackage (P : BorelQuotientPresentation X) (R : BorelQuotientPresentation Y) where
  labels : Type u
  measurableLabels : MeasurableSpace labels
  standardLabels : @StandardBorelSpace labels measurableLabels
  stage : @CHQuotientStage X Y labels mX bX mY bY measurableLabels standardLabels P R

namespace CHStagePackage

variable {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}

/-- The ordinary transition type with both label dictionaries made explicit. -/
abbrev Transition (a b : CHStagePackage P R) :=
  @CHStageExtension X Y a.labels b.labels mX bX mY bY
    a.measurableLabels a.standardLabels b.measurableLabels b.standardLabels P R a.stage b.stage

namespace Transition

/-- The identity transition with its label structures supplied by the package. -/
abbrev refl (a : CHStagePackage P R) : a.Transition a :=
  @CHStageExtension.refl X Y a.labels mX bX mY bY a.measurableLabels a.standardLabels P R a.stage

/-- Compose transitions using the measurable structures of all three packages. -/
abbrev trans (a b c : CHStagePackage P R) (ab : a.Transition b) (bc : b.Transition c) :
    a.Transition c :=
  @CHStageExtension.trans X Y a.labels b.labels c.labels mX bX mY bY
    a.measurableLabels a.standardLabels b.measurableLabels b.standardLabels
    c.measurableLabels c.standardLabels P R a.stage b.stage c.stage ab bc

/-- The identity transition at the source is a left identity for composition. -/
theorem refl_trans (a b : CHStagePackage P R) (ab : a.Transition b) :
    trans a a b (refl a) ab = ab :=
  @CHStageExtension.refl_trans X Y a.labels b.labels mX bX mY bY
    a.measurableLabels a.standardLabels b.measurableLabels b.standardLabels P R a.stage b.stage ab

/-- The identity transition at the target is a right identity for composition. -/
theorem trans_refl (a b : CHStagePackage P R) (ab : a.Transition b) :
    trans a b b ab (refl b) = ab :=
  @CHStageExtension.ext_bond X Y a.labels b.labels mX bX mY bY
    a.measurableLabels a.standardLabels b.measurableLabels b.standardLabels P R a.stage b.stage
    _ _ rfl

end Transition

end CHStagePackage

end Packaging

section Frames

variable {I : Type v} [LinearOrder I]
  {X Y : Type u} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}

/-- Candidate data at an index, including the exact sources of its incoming
transitions. The payload may store a retained topology or other data. -/
structure CHHistoryFrame (Extra : I → CHStagePackage P R → Type w) (i : I) where
  current : CHStagePackage P R
  payload : Extra i current
  source : ∀ j, j < i → CHStagePackage P R
  incoming : ∀ j (hj : j < i), (source j hj).Transition current

namespace CHHistoryFrame

variable {Extra : I → CHStagePackage P R → Type w} {i : I}

/-- Read an incoming transition using its identified source. -/
def castIncoming (f : CHHistoryFrame Extra i) (j : I) (hj : j < i)
    {a : CHStagePackage P R} (h : f.source j hj = a) : a.Transition f.current :=
  h ▸ f.incoming j hj

/-- Local coherence with the strict predecessor entries. The possible
source identifications are proofs, so their choice cannot affect the maps. -/
def CompatibleWith (past : ∀ j, j < i → CHHistoryFrame Extra j)
    (f : CHHistoryFrame Extra i) : Prop :=
  ∃ hSource : ∀ j (hj : j < i), f.source j hj = (past j hj).current,
    ∀ j k (hjk : j < k) (hk : k < i)
      (hOld : (past k hk).source j hjk = (past j (hjk.trans hk)).current),
      CHStagePackage.Transition.trans (past j (hjk.trans hk)).current (past k hk).current f.current
        ((past k hk).castIncoming j hjk hOld) (f.castIncoming k hk (hSource k hk)) =
          f.castIncoming j (hjk.trans hk) (hSource j (hjk.trans hk))

/-- Read the coherent transitions on a downward-closed domain, including an
open predecessor segment. At a strict pair the transition is exactly the
stored arrow after identifying its source. -/
theorem exists_coherentTransitions_of_frames
    {domain : Set I} (hDown : ∀ {j k : I}, j < k → k ∈ domain → j ∈ domain)
    (f : ∀ i : domain, CHHistoryFrame Extra i.val)
    (hF : ∀ i : domain,
      CompatibleWith (fun j hj => f ⟨j, hDown hj i.property⟩) (f i)) :
    ∃ transition : ∀ i j : domain, i ≤ j → (f i).current.Transition (f j).current,
      (∀ i, transition i i le_rfl = CHStagePackage.Transition.refl (f i).current) ∧
      (∀ i j (h : i < j), ∃ hSource : (f j).source i.val h = (f i).current,
        transition i j h.le = (f j).castIncoming i.val h hSource) ∧
      ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
        CHStagePackage.Transition.trans (f i).current (f j).current (f k).current
          (transition i j hij) (transition j k hjk) = transition i k (hij.trans hjk) := by
  let sourceEq (i j : domain) (hj : j < i) : (f i).source j.val hj = (f j).current :=
    Classical.choose (hF i) j.val hj
  let strictTransition (j i : domain) (hj : j < i) : (f j).current.Transition (f i).current :=
    (f i).castIncoming j.val hj (sourceEq i j hj)
  have hStrict (i j k : domain) (hij : i < j) (hjk : j < k) :
      CHStagePackage.Transition.trans (f i).current (f j).current (f k).current
        (strictTransition i j hij) (strictTransition j k hjk) =
          strictTransition i k (hij.trans hjk) :=
    Classical.choose_spec (hF k) i.val j.val hij hjk (sourceEq j i hij)
  classical
  let transition (i j : domain) (h : i ≤ j) : (f i).current.Transition (f j).current :=
    if he : i = j then
      cast (congrArg (fun k : domain => (f i).current.Transition (f k).current) he)
        (CHStagePackage.Transition.refl (f i).current)
    else strictTransition i j (lt_of_le_of_ne h he)
  have hRefl (i : domain) :
      transition i i le_rfl = CHStagePackage.Transition.refl (f i).current := by
    simp only [transition, dif_pos rfl, cast_eq]
  have hLt (i j : domain) (h : i < j) :
      transition i j h.le = strictTransition i j h := by
    simp only [transition, dif_neg h.ne]
  refine ⟨transition, hRefl, fun i j h => ⟨sourceEq j i h, hLt i j h⟩, ?_⟩
  intro i j k hij hjk
  rcases eq_or_lt_of_le hij with hEq | hLow
  · subst j
    rw [hRefl] <;> exact CHStagePackage.Transition.refl_trans (f i).current (f k).current _
  rcases eq_or_lt_of_le hjk with hEq | hHigh
  · subst k
    rw [hRefl] <;> exact CHStagePackage.Transition.trans_refl (f i).current (f j).current _
  rw [hLt i j hLow, hLt j k hHigh, hLt i k (hLow.trans hHigh)]
  exact hStrict i j k hLow hHigh

variable [WellFoundedLT I]

/-- If the stage construction extends every compatible predecessor history
and preserves the local invariants, it yields a single coherent history
with its full transition family. -/
theorem exists_coherentFrames_of_localExtensions
    [∀ i, Nonempty (CHHistoryFrame Extra i)]
    (Invariant : ∀ i, (∀ j, j < i → CHHistoryFrame Extra j) → CHHistoryFrame Extra i → Prop)
    (extend : ∀ (i : I) (past : ∀ j, j < i → CHHistoryFrame Extra j),
      (∀ (j : I) (hj : j < i),
        let prev := fun k (hk : k < j) => past k (hk.trans hj)
        CompatibleWith prev (past j hj) ∧ Invariant j prev (past j hj)) →
      ∃ f, CompatibleWith past f ∧ Invariant i past f) :
    ∃ f : ∀ i, CHHistoryFrame Extra i,
      (∀ i, Invariant i (fun j _ => f j) (f i)) ∧
      ∃ transition : ∀ i j, i ≤ j → (f i).current.Transition (f j).current,
        (∀ i, transition i i le_rfl = CHStagePackage.Transition.refl (f i).current) ∧
        ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
          CHStagePackage.Transition.trans (f i).current (f j).current (f k).current
            (transition i j hij) (transition j k hjk) = transition i k (hij.trans hjk) := by
  obtain ⟨f, hF⟩ := exists_wellFoundedHistory_of_localExtensions
    (fun i => CHHistoryFrame Extra i)
    (fun i past f => CompatibleWith past f ∧ Invariant i past f) extend
  obtain ⟨moves, hRefl, _, hComp⟩ := exists_coherentTransitions_of_frames
    (domain := (Set.univ : Set I)) (fun {j k} _ _ => Set.mem_univ j)
    (fun i => f i.val) (fun i => (hF i.val).1)
  let full (i : I) : (Set.univ : Set I) := ⟨i, Set.mem_univ i⟩
  exact ⟨f, fun i => (hF i).2, fun i j h => moves (full i) (full j) h,
    fun i => hRefl (full i), fun i j k hij hjk => hComp (full i) (full j) (full k) hij hjk⟩

end CHHistoryFrame

end Frames

end Papers.DixmierSpectra260926319v2.Certificate
