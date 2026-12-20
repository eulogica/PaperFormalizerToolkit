module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelQuotientRestriction
public import Papers.DixmierSpectra260926319v2.Certificate.ReceivingReservoirLabel

/-!
# The receiving label after enlarging the core

Restrict the old receiving label to the new residual. The untouched
reservoir has the same ambient Borel range after reparameterization,
and the new reservoir retains both representative lifts.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2

open Set

namespace ClasswiseBorelEmbedding

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}

/-- Regard a classwise equivalence as a classwise embedding. -/
noncomputable def ofClasswiseEquivalence
    (e : MeasurableCantorBernstein.ClasswiseBorelEquivalence P R) :
    ClasswiseBorelEmbedding P R where
  map := e.quotientEquiv
  map_embedding := e.quotientEquiv.measurableEmbedding
  forwardLift := e.forwardLift
  measurable_forwardLift := e.measurable_forwardLift
  forwardLift_quotient := e.forward_commutes
  inverseLift := e.inverseLift ∘ Subtype.val
  measurable_inverseLift := e.measurable_inverseLift.comp measurable_subtype_coe
  inverseLift_quotient := by
    intro y
    rw [Function.comp_apply, e.inverse_commutes]
    apply e.quotientEquiv.injective
    rw [MeasurableEquiv.apply_symm_apply]
    exact (MeasurableCantorBernstein.map_equivRange_symm
      e.quotientEquiv.measurableEmbedding y.property).symm

end ClasswiseBorelEmbedding

namespace Certificate

local notation "P₀" => parametrizedEventualEqualityPresentation

/-- Reparameterize a classwise Borel reservoir outside the enlarged
receiving core. The new label factors the restricted old label on the
entire residual and has a measurable section in that same reservoir. -/
theorem receivingResidualReservoir
    {Y S T : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace S] [StandardBorelSpace S] [MeasurableSpace T] [StandardBorelSpace T]
    (R : BorelQuotientPresentation Y)
    {K L : Set (Quotient R.relation)} (hKL : K ⊆ L) (hL : MeasurableSet L)
    (oldLabel : (Kᶜ : Set (Quotient R.relation)) → T) (hOldLabel : Measurable oldLabel)
    (r : S → T) (s : T → S) (hr : Measurable r) (hs : Measurable s)
    (hSection : Function.RightInverse s r)
    (W : ClasswiseBorelEmbedding (P₀ T) R)
    (hOutside : ∀ q, W.map q ∉ L)
    (hWLabel : ∀ q, oldLabel ⟨W.map q, fun h => hOutside q (hKL h)⟩ =
      parametrizedE0Label T q) :
    ∃ (W' : ClasswiseBorelEmbedding (P₀ S) R)
      (newLabel : (Lᶜ : Set (Quotient R.relation)) → S),
      range W'.map = range W.map ∧ Measurable newLabel ∧
      (∀ y : (Lᶜ : Set (Quotient R.relation)),
        r (newLabel y) = oldLabel ⟨y.val, fun hy => y.property (hKL hy)⟩) ∧
      (∀ y : (Lᶜ : Set (Quotient R.relation)), y.val ∉ range W'.map →
        newLabel y = s (oldLabel ⟨y.val, fun hy => y.property (hKL hy)⟩)) ∧
      (∃ hOutside' : ∀ q, W'.map q ∉ L,
        ∀ q, newLabel ⟨W'.map q, hOutside' q⟩ = parametrizedE0Label S q) ∧
      ∃ j : S → (Lᶜ : Set (Quotient R.relation)),
        Measurable j ∧ Function.RightInverse j newLabel ∧
          ∀ t, (j t).val ∈ range W'.map := by
  let d (y : (Lᶜ : Set (Quotient R.relation))) : (Kᶜ : Set (Quotient R.relation)) :=
    ⟨y.val, fun hy => y.property (hKL hy)⟩
  have hd : Measurable d := measurable_subtype_coe.subtype_mk
  let w (q : Quotient (P₀ T).relation) : (Lᶜ : Set (Quotient R.relation)) :=
    ⟨W.map q, hOutside q⟩
  have hw : MeasurableEmbedding w := by
    refine ⟨fun _ _ he => W.map_embedding.injective (congrArg Subtype.val he),
      W.map_embedding.measurable.subtype_mk, ?_⟩
    intro B hB
    apply (MeasurableEmbedding.subtype_coe hL.compl).measurableSet_image.mp
    rw [← image_comp]
    exact W.map_embedding.measurableSet_image.mpr hB
  obtain ⟨e, c, hc, _, _, hOn, hOff, hFactor, j, hj, hjRight, hjRange⟩ :=
    receivingReservoirLabel (oldLabel ∘ d) (hOldLabel.comp hd) r s hr hs hSection w hw hWLabel
  let W' := W.comp (ClasswiseBorelEmbedding.ofClasswiseEquivalence e)
  have hSameRange : range W'.map = range W.map := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨e.quotientEquiv q, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨e.quotientEquiv.symm q, congrArg W.map (e.quotientEquiv.apply_symm_apply q)⟩
  have hOutside' (q : Quotient (P₀ S).relation) : W'.map q ∉ L :=
    hOutside (e.quotientEquiv q)
  refine ⟨W', c, hSameRange, hc, fun y => congrFun hFactor y, ?_,
    ⟨hOutside', hOn⟩, j, hj, hjRight, ?_⟩
  · intro y hy
    apply hOff y
    rintro ⟨q, hq⟩
    apply hy
    rw [hSameRange]
    exact ⟨q, congrArg Subtype.val hq⟩
  · intro t
    rw [hSameRange]
    obtain ⟨q, hq⟩ := hjRange t
    exact ⟨q, congrArg Subtype.val hq⟩

end Certificate
end Papers.DixmierSpectra260926319v2
