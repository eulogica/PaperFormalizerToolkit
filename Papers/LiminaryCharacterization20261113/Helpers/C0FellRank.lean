module

public import Papers.LiminaryCharacterization20261113.Helpers.C0Spectrum
public import Papers.LiminaryCharacterization20261113.Helpers.FellLocality

/-! # Fell locality on the open components of a nonunital c₀ sum -/

public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Helpers
open scoped ENNReal

variable {ι : Type u} (D : ι → Type u) [∀ i, NonUnitalCStarAlgebra (D i)]

/-- [The element weight of a at the spectral point obtained from t in coordinate i
equals the element weight of the i-th coordinate of a at t](goal). -/
-- @node: c0SpectrumComponent_elementWeight
lemma c0SpectrumComponent_elementWeight (i : ι) (a : c0Sum D) (t : Spectrum (D i)) :
    elementWeight a (c0SpectrumComponent D i t) = elementWeight (a.1 i) t := by
  induction t using Quotient.inductionOn with
  | h π => rfl

/-- If [a defines a local section on U around t in the i-th summand](hyp:hs),
then [its extension by zero defines a local section around the corresponding point of
the direct-sum spectrum on some set V, with exactly the same section rank](goal). -/
-- @node: c0LocalSection_ambient
lemma c0LocalSection_ambient (i : ι) {t : Spectrum (D i)}
    {U : Set (Spectrum (D i))} {a : D i} (hs : LocalSection (D i) t U a) :
    ∃ V : Set (Spectrum (c0Sum D)),
      LocalSection (c0Sum D) (c0SpectrumComponent D i t) V (c0NonunitalSingle D i a) ∧
        sectionRank V (c0NonunitalSingle D i a) = sectionRank U a := by
  classical
  let g := c0SpectrumComponent D i
  let f : U → Spectrum (c0Sum D) := fun s ↦ g s.1
  have hge := (c0SpectrumComponent_isOpenEmbedding D i).isEmbedding
  have hfe : Topology.IsEmbedding f := hge.comp Topology.IsEmbedding.subtypeVal
  have hrange : Set.range f = g '' U := by
    ext s
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hopen : IsOpen (Set.range f) := by
    rw [hrange]
    exact (c0SpectrumComponent_isOpenEmbedding D i).isOpenMap U hs.neighborhood.1
  have hw (s : Spectrum (D i)) :
      elementWeight (c0NonunitalSingle D i a) (g s) = elementWeight a s := by
    rw [c0SpectrumComponent_elementWeight]
    congr 1
    exact lp.single_apply_self ∞ i a
  have hsection : LocalSection (c0Sum D) (g t) (Set.range f)
      (c0NonunitalSingle D i a) := by
    refine ⟨⟨hopen, ⟨⟨t, hs.neighborhood.2⟩, rfl⟩⟩, ?_, ?_⟩
    · exact idealElement_positive_coe _ _
        (positive_map_nonUnitalStarAlgHom (c0NonunitalCoordinateHom D i) hs.positive)
    · rintro s ⟨x, rfl⟩
      change 0 < elementWeight (c0NonunitalSingle D i a) (g x.1) ∧
        elementWeight (c0NonunitalSingle D i a) (g x.1) < ⊤
      rw [hw]
      exact hs.finiteSupport x.1 x.2
  refine ⟨Set.range f, hsection, ?_⟩
  let e : U ≃ₜ Set.range f := hfe.toHomeomorph
  let w : Set.range f → ℕ∞ := fun s ↦ elementWeight (c0NonunitalSingle D i a) s.1
  have heq : (fun s : U ↦ elementWeight a s.1) = w ∘ e := by
    funext s
    exact (hw s.1).symm
  change spaceRank w = spaceRank (fun s : U ↦ elementWeight a s.1)
  rw [heq]
  exact (spaceRank_eq_of_support_homeomorph w (w ∘ e)
    (e.subtype (fun _ ↦ Iff.rfl)) (fun _ ↦ rfl)).symm

/-- If [a defines a local section on U around the ambient spectral point
corresponding to t in the i-th summand](hyp:hs), then [the i-th coordinate of a defines
a local section around t on some set V whose section rank is at most the original
section rank](goal). -/
-- @node: c0LocalSection_restrict
lemma c0LocalSection_restrict (i : ι) {t : Spectrum (D i)}
    {U : Set (Spectrum (c0Sum D))} {a : c0Sum D}
    (hs : LocalSection (c0Sum D) (c0SpectrumComponent D i t) U a) :
    ∃ V : Set (Spectrum (D i)), LocalSection (D i) t V (a.1 i) ∧
      sectionRank V (a.1 i) ≤ sectionRank U a := by
  classical
  let g := c0SpectrumComponent D i
  let V := g ⁻¹' U
  have hV : IsOpen V := hs.neighborhood.1.preimage
    (c0SpectrumComponent_isOpenEmbedding D i).continuous
  have hsection : LocalSection (D i) t V (a.1 i) := by
    refine ⟨⟨hV, hs.neighborhood.2⟩,
      positive_map_nonUnitalStarAlgHom (c0NonunitalEvaluation D i) hs.positive, ?_⟩
    intro s hsV
    rw [← c0SpectrumComponent_elementWeight D i a s]
    exact hs.finiteSupport (g s) hsV
  let f : V → Spectrum (c0Sum D) := fun s ↦ g s.1
  have hf : Topology.IsEmbedding f :=
    (c0SpectrumComponent_isOpenEmbedding D i).isEmbedding.comp
      Topology.IsEmbedding.subtypeVal
  have hrange : Set.range f = U ∩ Set.range g := by
    ext s
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.2, ⟨x.1, rfl⟩⟩
    · rintro ⟨hsU, x, rfl⟩
      exact ⟨⟨x, hsU⟩, rfl⟩
  let e : V ≃ₜ ↑(U ∩ Set.range g) :=
    hf.toHomeomorph.trans (Homeomorph.setCongr hrange)
  let w : ↑(U ∩ Set.range g) → ℕ∞ := fun s ↦ elementWeight a s.1
  have heq : (fun s : V ↦ elementWeight (a.1 i) s.1) = w ∘ e := by
    funext s
    exact (c0SpectrumComponent_elementWeight D i a s.1).symm
  refine ⟨V, hsection, ?_⟩
  have hr : sectionRank V (a.1 i) = sectionRank (U ∩ Set.range g) a := by
    change spaceRank (fun s : V ↦ elementWeight (a.1 i) s.1) = spaceRank w
    rw [heq]
    exact spaceRank_eq_of_support_homeomorph w (w ∘ e)
      (e.subtype (fun _ ↦ Iff.rfl)) (fun _ ↦ rfl)
  rw [hr]
  exact localSection_sectionRank_open_subset_le hs
    (hs.neighborhood.1.inter (c0SpectrumComponent_isOpenEmbedding D i).isOpen_range)
    Set.inter_subset_left

/-- If [the c₀ direct sum is type I](hyp:hSum) and [every summand is type I](hyp:hD),
then [the Fell point rank at the ambient image of t in coordinate i equals the Fell
point rank at t in that summand](goal). -/
-- @node: c0SpectrumComponent_pointFellRank
lemma c0SpectrumComponent_pointFellRank (hSum : IsTypeI (c0Sum D))
    (hD : ∀ i, IsTypeI (D i)) (i : ι) (t : Spectrum (D i)) :
    pointFellRank hSum (c0SpectrumComponent D i t) = pointFellRank (hD i) t := by
  apply le_antisymm
  · apply le_iInf
    intro U
    apply le_iInf
    intro a
    apply le_iInf
    intro hs
    obtain ⟨V, hV, hr⟩ := c0LocalSection_ambient D i hs
    exact (pointFellRank_le_sectionRank hSum hV).trans (WithTop.coe_le_coe.mpr hr.le)
  · apply le_iInf
    intro U
    apply le_iInf
    intro a
    apply le_iInf
    intro hs
    obtain ⟨V, hV, hr⟩ := c0LocalSection_restrict D i hs
    exact (pointFellRank_le_sectionRank (hD i) hV).trans (WithTop.coe_le_coe.mpr hr)

/-- If [the c₀ direct sum is type I](hyp:hSum) and [every summand is type I](hyp:hD),
then [the Fell rank of the direct sum equals the supremum of the Fell ranks of its
summands](goal). -/
-- @node: c0Nonunital_fellRank
lemma c0Nonunital_fellRank (hSum : IsTypeI (c0Sum D)) (hD : ∀ i, IsTypeI (D i)) :
    fellRank hSum = ⨆ i, fellRank (hD i) := by
  apply le_antisymm
  · apply iSup_le
    intro t
    obtain ⟨i, s, rfl⟩ := c0SpectrumComponent_cover D t
    rw [c0SpectrumComponent_pointFellRank D hSum hD]
    exact (le_iSup (fun q ↦ pointFellRank (hD i) q) s).trans
      (le_iSup (fun j ↦ fellRank (hD j)) i)
  · apply iSup_le
    intro i
    apply iSup_le
    intro t
    rw [← c0SpectrumComponent_pointFellRank D hSum hD i t]
    exact le_iSup (fun q ↦ pointFellRank hSum q) (c0SpectrumComponent D i t)

end Papers.LiminaryCharacterization20261113
