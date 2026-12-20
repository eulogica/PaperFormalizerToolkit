module

public import Papers.DixmierSpectra260926319v2.Certificate.CHCofinalActiveSide
public import Papers.DixmierSpectra260926319v2.Certificate.CHLimitFromCofinalHistory

/-!
# The two sides of a geometric limit stage

The left and right closure identifications have the same domain: the
full label paths of one cofinal sequence. Each identification uses its
own active subsequence and joined topology.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

universe u v

variable {I : Type v} [Preorder I] {G J X Y : Type u}
  [Group G] [Group J] [MulAction G X] [MulAction J Y]
  [TopologicalSpace G] [TopologicalSpace J] [SeparableSpace G] [SeparableSpace J]
  [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  {T : I → Type u} [∀ i, MeasurableSpace (T i)] [∀ i, StandardBorelSpace (T i)]

/-- Construct the joint limit core and all its incoming transitions from the
two cofinal active subsequences of the same countable history. -/
theorem exists_CHPairedLimitGeometry
    (stages : ∀ i, CHQuotientStage (T := T i) P R)
    (earlier : ∀ i j, i ≤ j → CHStageExtension (stages i) (stages j))
    (hRefl : ∀ i, earlier i i le_rfl = CHStageExtension.refl (stages i))
    (hTrans : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
      (earlier i j hij).trans (earlier j k hjk) = earlier i k (hij.trans hjk))
    (left : I → CHRetainedActionTopology G X) (right : I → CHRetainedActionTopology J Y)
    (hLeft : ∀ ⦃i j⦄, i ≤ j → (left j).Refines (left i))
    (hRight : ∀ ⦃i j⦄, i ≤ j → (right j).Refines (right i))
    (hOrbitLeft : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    (hOrbitRight : ∀ x y : Y, R.relation.r x y ↔ y ∈ MulAction.orbit J x)
    (s : ℕ → I) (hs : Monotone s) (hCofinal : ∀ i, ∃ n, i ≤ s n) :
    let hSmulLeft := fun (g : G) (x : X) =>
      (hOrbitLeft _ _).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)
    let hSmulRight := fun (g : J) (y : Y) =>
      (hOrbitRight _ _).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)
    ∀ (activeLeft : CHCofinalActiveSide P hSmulLeft (fun n => (stages (s n)).left) (left ∘ s))
      (activeRight : CHCofinalActiveSide R hSmulRight (fun n => (stages (s n)).right) (right ∘ s)),
      ∃ next : CHStagePackage P R,
        ∃ geo : CHStageGeometry (G := G) (J := J) next,
          ∃ incoming : ∀ i, (CHStagePackage.ofStage (stages i)).Transition next,
            geo.left.topology = (⨅ i, (left i).topology) ∧
            geo.right.topology = (⨅ i, (right i).topology) ∧
            (∀ i, geo.left.Refines (left i) ∧ geo.right.Refines (right i)) ∧
            ∀ i j (h : i ≤ j),
              CHStagePackage.Transition.trans (CHStagePackage.ofStage (stages i))
                (CHStagePackage.ofStage (stages j)) next (earlier i j h) (incoming j) =
                  incoming i := by
  dsimp only
  intro activeLeft activeRight
  let hSmulLeft : ∀ (g : G) (x : X), P.relation.r x (g • x) :=
    fun g x ↦ (hOrbitLeft x (g • x)).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)
  let hSmulRight : ∀ (g : J) (y : Y), R.relation.r y (g • y) :=
    fun g y ↦ (hOrbitRight y (g • y)).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)
  let bonds := cofinalStageLabelHistory stages earlier hRefl hTrans s hs
  obtain ⟨leftJoin, hLeftJoin, hLeftRefines, hLeftClosed, hLeftNoLocal, eLeft, hLeftLabels⟩ :=
    activeLeft.exists_joinedClosure bonds
      (fun _ _ h => (earlier _ _ (hs h)).left_le)
      (fun m n h q => (earlier (s m) (s n) (hs h)).left_factor q)
      (fun _ _ h => hLeft (hs h))
  obtain ⟨rightJoin, hRightJoin, hRightRefines, hRightClosed, hRightNoLocal, eRight, hRightLabels⟩ :=
    activeRight.exists_joinedClosure bonds
      (fun _ _ h => (earlier _ _ (hs h)).right_le)
      (fun m n h q => (earlier (s m) (s n) (hs h)).right_factor q)
      (fun _ _ h => hRight (hs h))
  have hRefines (i : I) : leftJoin.Refines (left i) ∧ rightJoin.Refines (right i) := by
    obtain ⟨n, hn⟩ := hCofinal i
    exact ⟨(hLeftRefines n).trans (hLeft hn), (hRightRefines n).trans (hRight hn)⟩
  have hLeftAll : leftJoin.topology = (⨅ i, (left i).topology) := by
    apply le_antisymm
    · exact le_iInf fun i => (hRefines i).1.1
    · rw [hLeftJoin]
      exact le_iInf fun n => iInf_le (fun i => (left i).topology) (s n)
  have hRightAll : rightJoin.topology = (⨅ i, (right i).topology) := by
    apply le_antisymm
    · exact le_iInf fun i => (hRefines i).2.1
    · rw [hRightJoin]
      exact le_iInf fun n => iInf_le (fun i => (right i).topology) (s n)
  letI : TopologicalSpace X := leftJoin.topology
  letI : PolishSpace X := leftJoin.polish
  letI : ContinuousSMul G X := leftJoin.action
  letI : BorelSpace X := leftJoin.borel
  letI : TopologicalSpace Y := rightJoin.topology
  letI : PolishSpace Y := rightJoin.polish
  letI : ContinuousSMul J Y := rightJoin.action
  letI : BorelSpace Y := rightJoin.borel
  obtain ⟨raw, incoming, _, hComp⟩ :=
    exists_CHLimitStage_from_cofinalHistory stages earlier hRefl hTrans s hs
      hSmulLeft hSmulRight hCofinal leftJoin.cover rightJoin.cover hOrbitLeft hOrbitRight
      hLeftClosed hRightClosed hLeftNoLocal hRightNoLocal eLeft eRight hLeftLabels hRightLabels
  let Paths := CompatibleLabelPath (T := fun n : ℕ => T (s n)) bonds.adjacent
  letI : StandardBorelSpace Paths :=
    standardBorelSpace_compatibleLabelPath (T := fun n : ℕ => T (s n))
      bonds.adjacent bonds.measurable_adjacent
  let next := CHStagePackage.ofStage (T := Paths) raw
  let geo := CHStageGeometry.ofActions next leftJoin rightJoin
  exact ⟨next, geo, incoming, hLeftAll, hRightAll, hRefines, hComp⟩

end Papers.DixmierSpectra260926319v2.Certificate
