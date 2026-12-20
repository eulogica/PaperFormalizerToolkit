module

public import Papers.DixmierSpectra260926319v2.Certificate.ReservoirComparison

/-!
# The receiving successor's quotient label

The unchanged reservoir is reparameterized along the refinement map.
Its new coordinate and the old label followed by the chosen section
define the new label on the receiving residual.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

local notation "P₀" => parametrizedEventualEqualityPresentation

/-- Reparameterize the untouched reservoir and extend its label to the entire
receiving residual. The new label factors the old one, and it has a measurable
right inverse landing in the unchanged reservoir. -/
theorem receivingReservoirLabel
    {Q S T : Type*} [MeasurableSpace Q] [MeasurableSpace S] [MeasurableSpace T]
    [StandardBorelSpace S] [StandardBorelSpace T]
    (oldLabel : Q → T) (hOldLabel : Measurable oldLabel)
    (r : S → T) (s : T → S) (hr : Measurable r) (hs : Measurable s)
    (hSection : Function.RightInverse s r)
    (V : Quotient (P₀ T).relation → Q) (hV : MeasurableEmbedding V)
    (hVLabel : ∀ q, oldLabel (V q) = parametrizedE0Label T q) :
    ∃ e : MeasurableCantorBernstein.ClasswiseBorelEquivalence (P₀ S) (P₀ T),
      ∃ newLabel : Q → S,
        Measurable newLabel ∧
        MeasurableEmbedding (V ∘ e.quotientEquiv) ∧
        range (V ∘ e.quotientEquiv) = range V ∧
        (∀ q, newLabel (V (e.quotientEquiv q)) = parametrizedE0Label S q) ∧
        (∀ y ∉ range V, newLabel y = s (oldLabel y)) ∧
        r ∘ newLabel = oldLabel ∧
        ∃ j : S → Q, Measurable j ∧ Function.RightInverse j newLabel ∧
          ∀ t, j t ∈ range V := by
  obtain ⟨e, hParameter, _⟩ :=
    parametrizedEventualEquality_change_parameter r s hr hs hSection
  let v : Quotient (P₀ S).relation → Q := V ∘ e.quotientEquiv
  have hv : MeasurableEmbedding v := hV.comp e.quotientEquiv.measurableEmbedding
  have hRange : range v = range V := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨e.quotientEquiv q, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨e.quotientEquiv.symm q, congrArg V (e.quotientEquiv.apply_symm_apply q)⟩
  let c : Q → S := Function.extend v (parametrizedE0Label S) (s ∘ oldLabel)
  have hc : Measurable c :=
    hv.measurable_extend (measurable_parametrizedE0Label S) (hs.comp hOldLabel)
  have hOn (q : Quotient (P₀ S).relation) : c (v q) = parametrizedE0Label S q :=
    hv.injective.extend_apply (parametrizedE0Label S) (s ∘ oldLabel) q
  have hOff (y : Q) (hy : y ∉ range V) : c y = s (oldLabel y) := by
    have hNot : y ∉ range v := hRange.symm ▸ hy
    exact Function.extend_apply' (parametrizedE0Label S) (s ∘ oldLabel) y hNot
  have hFactor : r ∘ c = oldLabel := by
    funext y
    change r (c y) = oldLabel y
    by_cases hy : y ∈ range v
    · obtain ⟨q, rfl⟩ := hy
      rw [hOn]
      exact ((hVLabel (e.quotientEquiv q)).trans (hParameter q)).symm
    · have hOutside : y ∉ range V := hRange ▸ hy
      rw [hOff y hOutside]
      exact hSection (oldLabel y)
  let j (t : S) : Q := v ((P₀ S).quotientMap (t, fun _ ↦ false))
  have hj : Measurable j := hv.measurable.comp
    ((P₀ S).measurable_quotientMap.comp (measurable_id.prodMk measurable_const))
  have hjRight : Function.RightInverse j c := by
    intro t
    change c (v ((P₀ S).quotientMap (t, fun _ ↦ false))) = t
    rw [hOn, parametrizedE0Label_quotientMap]
  have hjRange (t : S) : j t ∈ range V :=
    hRange ▸ mem_range_self ((P₀ S).quotientMap (t, fun _ ↦ false))
  exact ⟨e, c, hc, hv, hRange, hOn, hOff, hFactor, j, hj, hjRight, hjRange⟩

end Papers.DixmierSpectra260926319v2.Certificate

end
