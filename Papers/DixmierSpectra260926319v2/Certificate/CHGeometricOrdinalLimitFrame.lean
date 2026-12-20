module

public import Papers.DixmierSpectra260926319v2.Certificate.CHOrdinalInitialSegments
public import Papers.DixmierSpectra260926319v2.Certificate.CHPairedLimitGeometry
public import Papers.DixmierSpectra260926319v2.Certificate.CHOrdinalAlternatingLimitSelection
public import Papers.DixmierSpectra260926319v2.Certificate.CHTransfiniteStepAssembly
import Mathlib.Tactic

/-!
# The geometric frame at a countable ordinal limit

The retained geometry records refinement and each active stage's
closure identification and clopen tests. At a limit, the alternating
phase sequence reads those exact witnesses from the given frames.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

universe u

variable {G J X Y : Type u}
  [Group G] [Group J] [MulAction G X] [MulAction J Y]
  [TopologicalSpace G] [TopologicalSpace J]
  [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}

local notation "Geometry" =>
  (fun (_ : CHOrdinalStage) (a : CHStagePackage P R) => CHStageGeometry (G := G) (J := J) a)

/-- The information retained by every stage for subsequent geometric limits. -/
structure CHOrdinalGeometryInvariant
    (hSmulLeft : ∀ (g : G) (x : X), P.relation.r x (g • x))
    (hSmulRight : ∀ (g : J) (y : Y), R.relation.r y (g • y))
    (α : CHOrdinalStage.{u}) (past : ∀ j, j < α → CHHistoryFrame Geometry j)
    (f : CHHistoryFrame Geometry α) : Prop where
  left_refines : ∀ j (hj : j < α), f.payload.left.Refines (past j hj).payload.left
  right_refines : ∀ j (hj : j < α), f.payload.right.Refines (past j hj).payload.right
  left_active : α ∈ range (pairedLeftTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u}) →
    ∀ (last : Set.Iio α), (∀ j : Set.Iio α, j ≤ last) →
      let prior := (past last.val last.property).current
      letI : MeasurableSpace prior.labels := prior.measurableLabels
      letI : StandardBorelSpace prior.labels := prior.standardLabels
      letI : MeasurableSpace f.current.labels := f.current.measurableLabels
      letI : StandardBorelSpace f.current.labels := f.current.standardLabels
      Nonempty (CHActiveOrbitGeometry P hSmulLeft f.payload.left
        prior.stage.left.core f.current.stage.left)
  left_clopen : α ∈ range (pairedLeftTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u}) →
    ∀ j (hj : j < α),
      let prior := (past j hj).current
      letI : MeasurableSpace prior.labels := prior.measurableLabels
      letI : StandardBorelSpace prior.labels := prior.standardLabels
      @IsClopen X f.payload.left.topology (P.quotientMap ⁻¹' prior.stage.left.core)
  right_active : α ∈ range (pairedRightTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u}) →
    ∀ (last : Set.Iio α), (∀ j : Set.Iio α, j ≤ last) →
      let prior := (past last.val last.property).current
      letI : MeasurableSpace prior.labels := prior.measurableLabels
      letI : StandardBorelSpace prior.labels := prior.standardLabels
      letI : MeasurableSpace f.current.labels := f.current.measurableLabels
      letI : StandardBorelSpace f.current.labels := f.current.standardLabels
      Nonempty (CHActiveOrbitGeometry R hSmulRight f.payload.right
        prior.stage.right.core f.current.stage.right)
  right_clopen : α ∈ range (pairedRightTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u}) →
    ∀ j (hj : j < α),
      let prior := (past j hj).current
      letI : MeasurableSpace prior.labels := prior.measurableLabels
      letI : StandardBorelSpace prior.labels := prior.standardLabels
      @IsClopen Y f.payload.right.topology (R.quotientMap ⁻¹' prior.stage.right.core)

/-- Attach the joint geometric limit to its actual ordinal predecessor
frames. Its two topologies are the joins over all earlier frames. -/
theorem exists_CHOrdinalLimitFrame [SeparableSpace G] [SeparableSpace J]
    (α : CHOrdinalStage.{u}) (hLimit : Order.IsSuccLimit α.val)
    (hOrbitLeft : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    (hOrbitRight : ∀ x y : Y, R.relation.r x y ↔ y ∈ MulAction.orbit J x)
    (past : ∀ j, j < α → CHHistoryFrame Geometry j)
    (hPast : ∀ j (hj : j < α), CHHistoryFrame.CompatibleWith
      (fun k hk => past k (hk.trans hj)) (past j hj)) :
    let hSmulLeft := fun (g : G) (x : X) =>
      (hOrbitLeft _ _).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)
    let hSmulRight := fun (g : J) (y : Y) =>
      (hOrbitRight _ _).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)
    (∀ j (hj : j < α),
      CHOrdinalGeometryInvariant hSmulLeft hSmulRight j
        (fun k hk => past k (hk.trans hj)) (past j hj)) →
    ∃ f : CHHistoryFrame Geometry α,
      CHHistoryFrame.CompatibleWith past f ∧
      CHOrdinalGeometryInvariant hSmulLeft hSmulRight α past f ∧
      f.payload.left.topology = (⨅ j : Set.Iio α, (past j.val j.property).payload.left.topology) ∧
      f.payload.right.topology = (⨅ j : Set.Iio α, (past j.val j.property).payload.right.topology) := by
  dsimp only
  intro hGeometry
  let hSmulLeft : ∀ (g : G) (x : X), P.relation.r x (g • x) :=
    fun g x => (hOrbitLeft x (g • x)).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)
  let hSmulRight : ∀ (g : J) (y : Y), R.relation.r y (g • y) :=
    fun g y => (hOrbitRight y (g • y)).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)
  let previous (j : Set.Iio α) := past j.val j.property
  obtain ⟨earlier, hRefl, hRead, hTrans⟩ := CHHistoryFrame.exists_coherentTransitions_of_frames
    (domain := Set.Iio α) (fun hj hk => hj.trans hk) previous (fun j => hPast j.val j.property)
  let T (j : Set.Iio α) := (previous j).current.labels
  letI mT : ∀ j, MeasurableSpace (T j) := fun j => (previous j).current.measurableLabels
  letI : ∀ j, @StandardBorelSpace (T j) (mT j) := fun j => (previous j).current.standardLabels
  let stages (j : Set.Iio α) : CHQuotientStage (T := T j) P R := (previous j).current.stage
  have leftRefines {j k : Set.Iio α} (h : j ≤ k) :
      (previous k).payload.left.Refines (previous j).payload.left := by
    rcases eq_or_lt_of_le h with heq | hlt
    · subst k
      exact (previous j).payload.left.refines_refl
    · exact (hGeometry k.val k.property).left_refines j.val hlt
  have rightRefines {j k : Set.Iio α} (h : j ≤ k) :
      (previous k).payload.right.Refines (previous j).payload.right := by
    rcases eq_or_lt_of_le h with heq | hlt
    · subst k
      exact (previous j).payload.right.refines_refl
    · exact (hGeometry k.val k.property).right_refines j.val hlt
  obtain ⟨s, hs, hLeftPhase, hRightPhase, hLeftCofinal, hRightCofinal, last, _, hLast⟩ :=
    exists_CHOrdinalAlternatingLimitSelection α hLimit
  letI mS : ∀ n : ℕ, MeasurableSpace (T (s n)) := fun n => mT (s n)
  letI : ∀ n : ℕ, @StandardBorelSpace (T (s n)) (mS n) :=
    fun n => (previous (s n)).current.standardLabels
  let even (n : ℕ) := 2 * n
  let odd (n : ℕ) := 2 * n + 1
  have hLeftIndices : StrictMono even := by
    intro m n h
    change 2 * m < 2 * n
    omega
  have hRightIndices : StrictMono odd := by
    intro m n h
    change 2 * m + 1 < 2 * n + 1
    omega
  let before (n : ℕ) : Set.Iio α :=
    ⟨(last n).val, Set.mem_Iio.mpr
      (lt_trans (Set.mem_Iio.mp (last n).property) (Set.mem_Iio.mp (s n).property))⟩
  have le_before (m n : ℕ) (h : s m < s n) : s m ≤ before n :=
    hLast n ⟨(s m).val, h⟩
  let leftData : CHCofinalActiveSide (T := fun n => T (s n)) P hSmulLeft
      (fun n => (stages (s n)).left) (fun n => (previous (s n)).payload.left) :=
    { index := even
      strictMono := hLeftIndices
      cofinal := fun n => by
        obtain ⟨m, hm⟩ := hLeftCofinal (s n)
        exact ⟨m, (hs.lt_iff_lt.mp hm).le⟩
      oldCore := fun n => (stages (before (even n))).left.core
      active := fun n => Classical.choice
        ((hGeometry (s (even n)).val (s (even n)).property).left_active
          (hLeftPhase n) (last (even n)) (hLast (even n)))
      old_le := fun n => CHStageExtension.left_le
        (earlier (before (even n)) (s (even n)) (last (even n)).property.le)
      into_next_old := fun n => CHStageExtension.left_le
        (earlier (s (even n)) (before (even (n + 1)))
          (le_before (even n) (even (n + 1)) (hs (hLeftIndices (Nat.lt_succ_self n)))))
      clopen_later := fun n =>
        ⟨n + 1, (hGeometry (s (even (n + 1))).val (s (even (n + 1))).property).left_clopen
          (hLeftPhase (n + 1)) (s (even n)).val (hs (hLeftIndices (Nat.lt_succ_self n)))⟩ }
  let rightData : CHCofinalActiveSide (T := fun n => T (s n)) R hSmulRight
      (fun n => (stages (s n)).right) (fun n => (previous (s n)).payload.right) :=
    { index := odd
      strictMono := hRightIndices
      cofinal := fun n => by
        obtain ⟨m, hm⟩ := hRightCofinal (s n)
        exact ⟨m, (hs.lt_iff_lt.mp hm).le⟩
      oldCore := fun n => (stages (before (odd n))).right.core
      active := fun n => Classical.choice
        ((hGeometry (s (odd n)).val (s (odd n)).property).right_active
          (hRightPhase n) (last (odd n)) (hLast (odd n)))
      old_le := fun n => CHStageExtension.right_le
        (earlier (before (odd n)) (s (odd n)) (last (odd n)).property.le)
      into_next_old := fun n => CHStageExtension.right_le
        (earlier (s (odd n)) (before (odd (n + 1)))
          (le_before (odd n) (odd (n + 1)) (hs (hRightIndices (Nat.lt_succ_self n)))))
      clopen_later := fun n =>
        ⟨n + 1, (hGeometry (s (odd (n + 1))).val (s (odd (n + 1))).property).right_clopen
          (hRightPhase (n + 1)) (s (odd n)).val (hs (hRightIndices (Nat.lt_succ_self n)))⟩ }
  have hCofinal (j : Set.Iio α) : ∃ n, j ≤ s n := by
    obtain ⟨n, hn⟩ := hLeftCofinal j
    exact ⟨even n, hn.le⟩
  obtain ⟨next, geo, incoming, hLeftJoin, hRightJoin, hRefines, hComp⟩ :=
    exists_CHPairedLimitGeometry stages earlier hRefl hTrans
      (fun j => (previous j).payload.left) (fun j => (previous j).payload.right)
      (by intro i j hij; exact leftRefines (j := i) (k := j) hij)
      (by intro i j hij; exact rightRefines (j := i) (k := j) hij)
      hOrbitLeft hOrbitRight s hs.monotone hCofinal leftData rightData
  let f := CHHistoryFrame.insertStage past next geo incoming
  have hNoLeft : α ∉ range (pairedLeftTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u}) := by
    rintro ⟨b, hb⟩
    exact hLimit.succ_ne ((2 : Ordinal) * b.val)
      ((pairedLeftStageIndex_eq_succ b.val).symm.trans (congrArg Subtype.val hb))
  have hNoRight : α ∉ range (pairedRightTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u}) := by
    rintro ⟨b, hb⟩
    exact hLimit.succ_ne (pairedLeftStageIndex b.val)
      ((pairedRightStageIndex_eq_succ b.val).symm.trans (congrArg Subtype.val hb))
  refine ⟨f, CHHistoryFrame.insertStage_compatible past next geo earlier hRead incoming hComp,
    ?_, hLeftJoin, hRightJoin⟩
  exact ⟨fun j hj => (hRefines ⟨j, hj⟩).1, fun j hj => (hRefines ⟨j, hj⟩).2,
    fun h => (hNoLeft h).elim, fun h => (hNoLeft h).elim,
    fun h => (hNoRight h).elim, fun h => (hNoRight h).elim⟩

end Papers.DixmierSpectra260926319v2.Certificate
