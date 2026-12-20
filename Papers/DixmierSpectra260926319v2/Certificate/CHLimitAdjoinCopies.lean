module

public import Papers.DixmierSpectra260926319v2.Certificate.CHQuotientStage
public import Papers.DixmierSpectra260926319v2.Certificate.ClasswiseRangeEquivalence
public import Papers.DixmierSpectra260926319v2.Certificate.PastedSuccessorCoreKernels

/-!
# Adjoining the first copies to the limit union cores

Each side has a path label on the complement of its union core and two
disjoint copies of the same parameterized quotient there. Matching
the first copies extends the classwise equivalence of the union cores.
The new Bernoulli laws are carried by those copies, at the prescribed path.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory Set

local notation "P₀" => parametrizedEventualEqualityPresentation
local notation "Cantor" => (ℕ → Bool)

/-- The old union complement and its two new canonical copies over
the common path parameter. -/
structure CHLimitSideData
    {X T : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace T] [StandardBorelSpace T]
    (P : BorelQuotientPresentation X) (H : Set (Quotient P.relation)) where
  first : ClasswiseBorelEmbedding (P₀ T) P
  reservoir : ClasswiseBorelEmbedding (P₀ T) P
  first_outside : ∀ q, first.map q ∉ H
  reservoir_outside : ∀ q, reservoir.map q ∉ H
  disjoint_copies : Disjoint (range first.map) (range reservoir.map)
  label : (Hᶜ : Set (Quotient P.relation)) → T
  measurable_label : Measurable label
  first_label : ∀ q, label ⟨first.map q, first_outside q⟩ = parametrizedE0Label T q
  reservoir_label : ∀ q, label ⟨reservoir.map q, reservoir_outside q⟩ = parametrizedE0Label T q

namespace ClasswiseBorelPieceEquivalence

variable {X Y Z : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  {S : BorelQuotientPresentation Z}

theorem ofCommonSource_quotientEquiv_map
    (F : ClasswiseBorelEmbedding S P) (G : ClasswiseBorelEmbedding S R)
    (q : Quotient S.relation) :
    (ofCommonSource F G).quotientEquiv ⟨F.map q, mem_range_self q⟩ =
      ⟨G.map q, mem_range_self q⟩ := by
  change G.map_embedding.equivRange (F.map_embedding.equivRange.symm
      ⟨F.map q, mem_range_self q⟩) = _
  rw [F.map_embedding.equivRange_symm_apply_mk, G.map_embedding.equivRange_apply]

end ClasswiseBorelPieceEquivalence

namespace CHLimitSideData

variable {X Y T : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace T] [StandardBorelSpace T]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  {H : Set (Quotient P.relation)} {K : Set (Quotient R.relation)}
  (l : CHLimitSideData (T := T) P H)

theorem first_disjoint_old : Disjoint H (range l.first.map) := by
  apply Set.disjoint_left.mpr
  rintro _ h ⟨q, rfl⟩
  exact l.first_outside q h

/-- The forward representatives of the first copy carry the new law. -/
def firstSampler : T × Cantor → (P.quotientMap ⁻¹' range l.first.map : Set X) :=
  fun z => ⟨l.first.forwardLift z, ⟨(P₀ T).quotientMap z, (l.first.forwardLift_quotient z).symm⟩⟩

theorem measurable_firstSampler : Measurable l.firstSampler :=
  l.first.measurable_forwardLift.subtype_mk

theorem firstSampler_reduces (t : T) (a b : Cantor) :
    pieceQuotientMap P (range l.first.map) (l.firstSampler (t, a)) =
      pieceQuotientMap P (range l.first.map) (l.firstSampler (t, b)) ↔ beckerKechrisE0 a b := by
  calc
    _ ↔ P.quotientMap (l.first.forwardLift (t, a)) = P.quotientMap (l.first.forwardLift (t, b)) :=
      by
        constructor
        · intro h
          exact congrArg Subtype.val h
        · intro h
          apply Subtype.ext
          exact h
    _ ↔ beckerKechrisE0 a b := by
      simp only [l.first.forwardLift_quotient, l.first.map_embedding.injective.eq_iff,
        (P₀ T).quotientMap_eq_iff]
      exact ⟨And.right, fun h => ⟨rfl, h⟩⟩

/-- Adjoin the actual first copy and keep the second as the outside reservoir. -/
noncomputable def adjoin (hH : MeasurableSet H) (hEH : EssentiallyHyperfinitePiece P H) :
    CHQuotientSide (T := T) P where
  core := H ∪ range l.first.map
  measurable_core := hH.union l.first.map_embedding.measurableSet_range
  essentiallyHyperfinite_core := hEH.union
    (EssentiallyHyperfinitePiece.range_of_parametrizedE0Embedding l.first) hH
  label q := l.label ⟨q.val, fun h => q.property (Or.inl h)⟩
  measurable_label := l.measurable_label.comp measurable_subtype_coe.subtype_mk
  reservoir := l.reservoir
  reservoir_outside q h := h.elim (l.reservoir_outside q)
    (fun hF => Set.disjoint_left.mp l.disjoint_copies hF (mem_range_self q))
  reservoir_label q := l.reservoir_label q
  sampler := includeIncrementSampler P H l.firstSampler
  measurable_sampler := measurable_includeIncrementSampler P H l.firstSampler l.measurable_firstSampler
  sampler_reduces := includeIncrementSampler_reduces P H l.firstSampler l.firstSampler_reduces

variable (r : CHLimitSideData (T := T) R K)

/-- The first-copy pairing preserves the old-union-complement path label. -/
theorem label_pair_first (p : range l.first.map)
    (hp : p.val ∈ Hᶜ)
    (hq : ((ClasswiseBorelPieceEquivalence.ofCommonSource l.first r.first).quotientEquiv p).val ∈ Kᶜ) :
    r.label ⟨((ClasswiseBorelPieceEquivalence.ofCommonSource l.first r.first).quotientEquiv p).val, hq⟩ =
      l.label ⟨p.val, hp⟩ := by
  obtain ⟨q, hq₀⟩ := p.property
  let f := ClasswiseBorelPieceEquivalence.ofCommonSource l.first r.first
  have he : p = (⟨l.first.map q, mem_range_self q⟩ : range l.first.map) := Subtype.ext hq₀.symm
  have hRight : (f.quotientEquiv p).val = r.first.map q :=
    congrArg Subtype.val ((congrArg f.quotientEquiv he).trans
      (ClasswiseBorelPieceEquivalence.ofCommonSource_quotientEquiv_map l.first r.first q))
  calc
    _ = r.label ⟨r.first.map q, r.first_outside q⟩ := congrArg r.label (Subtype.ext hRight)
    _ = parametrizedE0Label T q := r.first_label q
    _ = l.label ⟨l.first.map q, l.first_outside q⟩ := (l.first_label q).symm
    _ = _ := congrArg l.label (Subtype.ext hq₀)

variable (hH : MeasurableSet H) (hK : MeasurableSet K)
  (hEH : EssentiallyHyperfinitePiece P H) (hEK : EssentiallyHyperfinitePiece R K)
  (e : ClasswiseBorelPieceEquivalence P R H K)

/-- The paired limit stage after the two first copies have been adjoined.
The right sampler is the representative lift of the left sampler under
the pasted core equivalence. -/
noncomputable def adjoinStage (hNonempty : Nonempty T) : CHQuotientStage (T := T) P R := by
  let f := ClasswiseBorelPieceEquivalence.ofCommonSource l.first r.first
  let left := l.adjoin hH hEH
  let rightBase := r.adjoin hK hEK
  let right : CHQuotientSide (T := T) R :=
    { rightBase with
      sampler := ClasswiseBorelPieceEquivalence.pasteIncrementSampler hH hK l.first_disjoint_old
        r.first_disjoint_old e f l.firstSampler
      measurable_sampler := ClasswiseBorelPieceEquivalence.measurable_pasteIncrementSampler
        hH hK l.first_disjoint_old r.first_disjoint_old e f l.firstSampler l.measurable_firstSampler
      sampler_reduces := ClasswiseBorelPieceEquivalence.pasteIncrementSampler_reduces
        hH hK l.first_disjoint_old r.first_disjoint_old e f l.firstSampler l.firstSampler_reduces }
  exact { label_nonempty := hNonempty
          left := left
          right := right
          coreEquiv := ClasswiseBorelPieceEquivalence.paste hH hK l.first_disjoint_old
            r.first_disjoint_old e f
          laws_match := fun t _ hB =>
            ClasswiseBorelPieceEquivalence.pasteIncrementSampler_coreCantorLaw_image
              hH hK l.first_disjoint_old r.first_disjoint_old e f l.firstSampler
              l.measurable_firstSampler t hB }

/-- Both new laws are concentrated on the old union complement at their
common path. Projecting this path gives support at every earlier label. -/
theorem adjoinStage_ae_path (hNonempty : Nonempty T) (t : T) :
    let next := l.adjoinStage r hH hK hEH hEK e hNonempty
    (∀ᵐ p ∂next.left.law t, ∃ hp : p.val ∈ Hᶜ, l.label ⟨p.val, hp⟩ = t) ∧
    (∀ᵐ q ∂next.right.law t, ∃ hq : q.val ∈ Kᶜ, r.label ⟨q.val, hq⟩ = t) := by
  let f := ClasswiseBorelPieceEquivalence.ofCommonSource l.first r.first
  refine ClasswiseBorelPieceEquivalence.pasteIncrementSampler_ae_oldLabel hH hK
    l.first_disjoint_old r.first_disjoint_old e f l.firstSampler l.measurable_firstSampler
    l.label l.measurable_label r.label r.measurable_label id ?_ (l.label_pair_first r) t
  intro u a
  let q := (P₀ T).quotientMap (u, a)
  have he : P.quotientMap (l.firstSampler (u, a)).val = l.first.map q :=
    l.first.forwardLift_quotient (u, a)
  refine ⟨he.symm ▸ l.first_outside q, ?_⟩
  exact (congrArg l.label (Subtype.ext he)).trans
    ((l.first_label q).trans (parametrizedE0Label_quotientMap T (u, a)))

end CHLimitSideData

end Papers.DixmierSpectra260926319v2.Certificate
