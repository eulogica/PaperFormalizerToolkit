module

public import Papers.DixmierSpectra260926319v2.Certificate.CHQuotientStage
public import Papers.DixmierSpectra260926319v2.Certificate.ReceivingResidualReservoir

/-!
# Relabeling a CH quotient stage

A measurable equivalence of the label spaces reindexes the representative
samplers and the reservoirs. It preserves the cores, the core equivalence,
and the section event of every core event.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory Set

universe u v w z

local notation "P₀" => parametrizedEventualEqualityPresentation
local notation "Cantor" => (ℕ → Bool)

namespace CHQuotientSide

variable {X : Type u} {T : Type w} {D : Type z}
  [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace T] [StandardBorelSpace T] [MeasurableSpace D] [StandardBorelSpace D]
  {P : BorelQuotientPresentation X}
  (d : CHQuotientSide (T := T) P) (e : T ≃ᵐ D)

/-- Change the labels without changing the core or the representative
sample at the corresponding old label. -/
noncomputable def relabel : CHQuotientSide (T := D) P := by
  let hChange := parametrizedEventualEquality_change_parameter
    (fun t : D => e.symm t) (fun t : T => e t)
    e.symm.measurable e.measurable e.symm_apply_apply
  let E := ClasswiseBorelEmbedding.ofClasswiseEquivalence (Classical.choose hChange)
  have hLabels (q : Quotient (P₀ D).relation) :
      parametrizedE0Label T (E.map q) = e.symm (parametrizedE0Label D q) :=
    (Classical.choose_spec hChange).1 q
  let reindex (p : D × Cantor) : T × Cantor := (e.symm p.1, p.2)
  have hReindex : Measurable reindex :=
    (e.symm.measurable.comp measurable_fst).prodMk measurable_snd
  refine
    { core := d.core
      measurable_core := d.measurable_core
      essentiallyHyperfinite_core := d.essentiallyHyperfinite_core
      label := e ∘ d.label
      measurable_label := e.measurable.comp d.measurable_label
      reservoir := d.reservoir.comp E
      reservoir_outside := fun q => d.reservoir_outside (E.map q)
      reservoir_label := ?_
      sampler := d.sampler ∘ reindex
      measurable_sampler := d.measurable_sampler.comp hReindex
      sampler_reduces := fun t a b => d.sampler_reduces (e.symm t) a b }
  intro q
  change e (d.label ⟨d.reservoir.map (E.map q), d.reservoir_outside (E.map q)⟩) =
    parametrizedE0Label D q
  rw [d.reservoir_label, hLabels, e.apply_symm_apply]

@[simp] theorem relabel_core : (d.relabel e).core = d.core := rfl

@[simp] theorem relabel_label_apply (q : (d.coreᶜ : Set (Quotient P.relation))) :
    (d.relabel e).label q = e (d.label q) := rfl

@[simp] theorem relabel_sampler_apply (t : D) (a : Cantor) :
    (d.relabel e).sampler (t, a) = d.sampler (e.symm t, a) := rfl

@[simp] theorem relabel_law (t : D) :
    (d.relabel e).law t = d.law (e.symm t) := rfl

/-- Relabeling leaves the section of every core event equal as an actual
set of quotient points. -/
@[simp] theorem relabel_sectionEvent (B : Set d.core) :
    (d.relabel e).sectionEvent B = d.sectionEvent B := by
  change (Subtype.val '' B) ∪
      (Subtype.val '' {q : (d.coreᶜ : Set (Quotient P.relation)) |
        d.law (e.symm (e (d.label q))) B = 1}) =
    (Subtype.val '' B) ∪
      (Subtype.val '' {q : (d.coreᶜ : Set (Quotient P.relation)) |
        d.law (d.label q) B = 1})
  simp only [e.symm_apply_apply]

end CHQuotientSide

namespace CHQuotientStage

variable {X : Type u} {Y : Type v} {T : Type w} {D : Type z}
  [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
  [MeasurableSpace T] [StandardBorelSpace T] [MeasurableSpace D] [StandardBorelSpace D]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  (a : CHQuotientStage (T := T) P R) (e : T ≃ᵐ D)

/-- Reindex both sides by the same measurable label equivalence. -/
noncomputable def relabel : CHQuotientStage (T := D) P R where
  label_nonempty := ⟨e (Classical.choice a.label_nonempty)⟩
  left := a.left.relabel e
  right := a.right.relabel e
  coreEquiv := a.coreEquiv
  laws_match := fun t B hB => a.laws_match (e.symm t) B hB

@[simp] theorem relabel_left : (a.relabel e).left = a.left.relabel e := rfl

@[simp] theorem relabel_right : (a.relabel e).right = a.right.relabel e := rfl

@[simp] theorem relabel_coreEquiv : (a.relabel e).coreEquiv = a.coreEquiv := rfl

end CHQuotientStage

end Papers.DixmierSpectra260926319v2.Certificate
