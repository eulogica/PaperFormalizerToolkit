module

public import Papers.DixmierSpectra260926319v2.Certificate.CHLimitAdjoinCopies
public import Papers.DixmierSpectra260926319v2.Certificate.CHLimitUnionCores
public import Papers.DixmierSpectra260926319v2.Certificate.PastedCoreEventMatching
public import Papers.DixmierSpectra260926319v2.Certificate.SuccessorRangeAbsorption

/-!
# Compatibility of the assembled countable limit

The laws of both new cores are supported at the same full path. Evaluation
of an earlier event therefore uses the old law at the corresponding path
coordinate. On the union cores use the earlier matching identity, whereas
on the added copies use their equal path labels.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter MeasureTheory Set

variable {X Y D : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace D] [StandardBorelSpace D]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  {T : ℕ → Type*} [∀ n, MeasurableSpace (T n)] [∀ n, StandardBorelSpace (T n)]
  (stages : ∀ n, CHQuotientStage (T := T n) P R)

local notation "H" => (⋃ n, CHQuotientSide.core (CHQuotientStage.left (stages n)))
local notation "K" => (⋃ n, CHQuotientSide.core (CHQuotientStage.right (stages n)))

/-- TeX 4253–4278. Adjoin the matched first copies and obtain the full
compatibility interface at every earlier stage. The limit bonds are the
given projections of the common path. -/
theorem exists_CHLimitStage_of_pathData
    (earlier : ∀ m n, m ≤ n → CHStageExtension (stages m) (stages n))
    (l : CHLimitSideData (T := D) P H) (r : CHLimitSideData (T := D) R K)
    (hNonempty : Nonempty D)
    (project : ∀ n, D → T n) (hProject : ∀ n, Measurable (project n))
    (hOnto : ∀ n, Function.Surjective (project n))
    (hFactorLeft : ∀ n (q : (Hᶜ : Set (Quotient P.relation))),
      project n (l.label q) = (stages n).left.label
        ⟨q.val, fun h => q.property (mem_iUnion_of_mem n h)⟩)
    (hFactorRight : ∀ n (q : (Kᶜ : Set (Quotient R.relation))),
      project n (r.label q) = (stages n).right.label
        ⟨q.val, fun h => q.property (mem_iUnion_of_mem n h)⟩) :
    ∃ next : CHQuotientStage (T := D) P R,
      next.left.core = H ∪ range l.first.map ∧ next.right.core = K ∪ range r.first.map ∧
      ∀ n, ∃ E : CHStageExtension (stages n) next,
        E.bond = project n ∧
        (∀ (t : D) (B : Set (stages n).left.core),
          next.left.law t ((Subtype.val : next.left.core → _) ⁻¹' (stages n).left.sectionEvent B) =
            (stages n).left.law (project n t) B) ∧
        ∀ (t : D) (B : Set (stages n).right.core),
          next.right.law t ((Subtype.val : next.right.core → _) ⁻¹' (stages n).right.sectionEvent B) =
            (stages n).right.law (project n t) B := by
  obtain ⟨hH, hK, hEH, hEK, e, hExt, _, hUnionMatch⟩ :=
    exists_CHLimitUnionCores stages earlier
  let f := ClasswiseBorelPieceEquivalence.ofCommonSource l.first r.first
  let next := l.adjoinStage r hH hK hEH hEK e hNonempty
  have hPathSupport (t : D) := l.adjoinStage_ae_path r hH hK hEH hEK e hNonempty t
  refine ⟨next, rfl, rfl, ?_⟩
  intro n
  let old := stages n
  have hOldLeft : old.left.core ⊆ H := subset_iUnion (fun i => (stages i).left.core) n
  have hOldRight : old.right.core ⊆ K := subset_iUnion (fun i => (stages i).right.core) n
  have hLeft : old.left.core ⊆ next.left.core := hOldLeft.trans subset_union_left
  have hRight : old.right.core ⊆ next.right.core := hOldRight.trans subset_union_left
  have hBondLeft (q : (next.left.coreᶜ : Set (Quotient P.relation))) :
      project n (next.left.label q) = old.left.label ⟨q.val, fun h => q.property (hLeft h)⟩ :=
    hFactorLeft n ⟨q.val, fun h => q.property (Or.inl h)⟩
  have hBondRight (q : (next.right.coreᶜ : Set (Quotient R.relation))) :
      project n (next.right.label q) = old.right.label ⟨q.val, fun h => q.property (hRight h)⟩ :=
    hFactorRight n ⟨q.val, fun h => q.property (Or.inl h)⟩
  have hSupportLeft (t : D) :
      ∀ᵐ p ∂next.left.law t, ∃ hp : p.val ∈ old.left.coreᶜ,
        old.left.label ⟨p.val, hp⟩ = project n t :=
    (hPathSupport t).1.mono fun p ⟨hp, ht⟩ =>
      ⟨fun h => hp (hOldLeft h), (hFactorLeft n ⟨p.val, hp⟩).symm.trans (congrArg (project n) ht)⟩
  have hSupportRight (t : D) :
      ∀ᵐ p ∂next.right.law t, ∃ hp : p.val ∈ old.right.coreᶜ,
        old.right.label ⟨p.val, hp⟩ = project n t :=
    (hPathSupport t).2.mono fun p ⟨hp, ht⟩ =>
      ⟨fun h => hp (hOldRight h), (hFactorRight n ⟨p.val, hp⟩).symm.trans (congrArg (project n) ht)⟩
  refine ⟨{ left_le := hLeft
            right_le := hRight
            coreExtends := ?_
            bond := project n
            measurable_bond := hProject n
            surjective_bond := hOnto n
            left_factor := hBondLeft
            right_factor := hBondRight
            left_absorption := ?_
            right_absorption := ?_
            core_matching := ?_ }, rfl, ?_, ?_⟩
  · intro x
    exact (ClasswiseBorelPieceEquivalence.paste_quotientEquiv_left hH hK l.first_disjoint_old
      r.first_disjoint_old e f (Set.inclusion hOldLeft x)).trans
      (congrArg (Set.inclusion subset_union_left) (hExt n x))
  · intro B _
    exact QuotientRetraction.extend_preimage_extend_eq_of_successor old.left.law old.left.label
      next.left.law next.left.label (project n) hLeft old.left.law_properties.2.1
      next.left.law_properties.1 hBondLeft hSupportLeft B
  · intro B _
    exact QuotientRetraction.extend_preimage_extend_eq_of_successor old.right.law old.right.label
      next.right.law next.right.label (project n) hRight old.right.law_properties.2.1
      next.right.law_properties.1 hBondRight hSupportRight B
  · intro B hB
    let B' := old.coreEquiv.quotientEquiv '' B
    refine ClasswiseBorelPieceEquivalence.paste_event_image_eq hH hK l.first_disjoint_old
      r.first_disjoint_old e f (old.left.sectionEvent B) (old.right.sectionEvent B')
      (hUnionMatch n B hB) ?_
    intro p
    let q := f.quotientEquiv p
    have hp : p.val ∈ Hᶜ := fun h => Set.disjoint_left.mp l.first_disjoint_old h p.property
    have hq : q.val ∈ Kᶜ := fun h => Set.disjoint_left.mp r.first_disjoint_old h q.property
    let p₀ : (old.left.coreᶜ : Set (Quotient P.relation)) := ⟨p.val, fun h => hp (hOldLeft h)⟩
    let q₀ : (old.right.coreᶜ : Set (Quotient R.relation)) := ⟨q.val, fun h => hq (hOldRight h)⟩
    have hLabel : old.right.label q₀ = old.left.label p₀ :=
      (hFactorRight n ⟨q.val, hq⟩).symm.trans
        ((congrArg (project n) (l.label_pair_first r p hp hq)).trans (hFactorLeft n ⟨p.val, hp⟩))
    change p₀.val ∈ QuotientRetraction.extend old.left.law old.left.label B ↔
      q₀.val ∈ QuotientRetraction.extend old.right.law old.right.label B'
    rw [QuotientRetraction.mem_extend_outside old.left.law old.left.label B p₀,
      QuotientRetraction.mem_extend_outside old.right.law old.right.label B' q₀,
      hLabel, old.laws_match (old.left.label p₀) B hB]
  · intro t B
    letI := next.left.law_properties.1 t
    letI := old.left.law_properties.2.1 (project n t)
    exact QuotientRetraction.measure_preimage_extend_of_ae_oldLabel old.left.law old.left.label
      (project n t) (next.left.law t) (hSupportLeft t) B
  · intro t B
    letI := next.right.law_properties.1 t
    letI := old.right.law_properties.2.1 (project n t)
    exact QuotientRetraction.measure_preimage_extend_of_ae_oldLabel old.right.law old.right.label
      (project n t) (next.right.law t) (hSupportRight t) B

end Papers.DixmierSpectra260926319v2.Certificate
