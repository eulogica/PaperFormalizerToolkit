module

public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

public section

namespace Papers.DixmierSpectra260926319v2

/-- A standard Borel representative space modulo a Borel equivalence relation, equipped with
Mathlib's quotient sigma-algebra. -/
structure BorelQuotientPresentation (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] where
  relation : Setoid X
  relation_measurable : MeasurableSet {p : X × X | relation.r p.1 p.2}

namespace BorelQuotientPresentation

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  (P : BorelQuotientPresentation X)

@[expose] def quotientMap : X → Quotient P.relation := Quotient.mk P.relation

theorem measurable_quotientMap : Measurable P.quotientMap := by
  letI : Setoid X := P.relation
  change Measurable (Quotient.mk' : X → Quotient P.relation)
  exact measurable_quotient_mk'

theorem measurableSet_quotient_iff {A : Set (Quotient P.relation)} :
    MeasurableSet A ↔ MeasurableSet (P.quotientMap ⁻¹' A) := by
  letI : Setoid X := P.relation
  change MeasurableSet A ↔ MeasurableSet (Quotient.mk'' ⁻¹' A)
  exact measurableSet_quotient

end BorelQuotientPresentation

/-- A classwise Borel embedding has a quotient measurable embedding, a Borel lift of its forward
map, and a Borel lift of its inverse defined only on representatives whose quotient lies in the
embedding image. -/
structure ClasswiseBorelEmbedding
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : BorelQuotientPresentation X) (R : BorelQuotientPresentation Y) where
  map : Quotient P.relation → Quotient R.relation
  map_embedding : MeasurableEmbedding map
  forwardLift : X → Y
  measurable_forwardLift : Measurable forwardLift
  forwardLift_quotient : ∀ x,
    R.quotientMap (forwardLift x) = map (P.quotientMap x)
  inverseLift : {y : Y // R.quotientMap y ∈ Set.range map} → X
  measurable_inverseLift : Measurable inverseLift
  inverseLift_quotient : ∀ y,
    P.quotientMap (inverseLift y) =
      (map_embedding.equivRange).symm ⟨R.quotientMap y, y.property⟩

namespace ClasswiseBorelEmbedding

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}

/-- Extend a measurable map defined on a measurable subtype by a chosen point outside that subtype. -/
noncomputable def extendFromMeasurableSubtype
    (s : Set Y) (hX : Nonempty X)
    (f : {y : Y // y ∈ s} → X) : Y → X := by
  classical
  exact fun y => if hy : y ∈ s then f ⟨y, hy⟩ else Classical.choice hX

theorem measurable_extendFromMeasurableSubtype
    (s : Set Y) (hs : MeasurableSet s) (hX : Nonempty X)
    (f : {y : Y // y ∈ s} → X) (hf : Measurable f) :
    Measurable (extendFromMeasurableSubtype s hX f) := by
  classical
  change Measurable (fun y => if hy : y ∈ s then f ⟨y, hy⟩ else Classical.choice hX)
  exact Measurable.dite hf measurable_const hs

/-- A partial inverse lift has a Borel total extension. The chosen point is used only outside
`qY⁻¹(range map)`, the domain on which the original inverse lift is required. -/
noncomputable def totalInverseLift
    (F : ClasswiseBorelEmbedding P R) (hX : Nonempty X) : Y → X :=
  extendFromMeasurableSubtype
    {y | R.quotientMap y ∈ Set.range F.map} hX F.inverseLift
theorem measurable_totalInverseLift
    (F : ClasswiseBorelEmbedding P R) (hX : Nonempty X) :
    Measurable (F.totalInverseLift hX) := by
  exact measurable_extendFromMeasurableSubtype _
    (F.map_embedding.measurableSet_range.preimage R.measurable_quotientMap)
    hX _ F.measurable_inverseLift

theorem totalInverseLift_eq
    (F : ClasswiseBorelEmbedding P R) (hX : Nonempty X)
    (y : {y : Y // R.quotientMap y ∈ Set.range F.map}) :
    F.totalInverseLift hX y.1 = F.inverseLift y := by
  classical
  unfold totalInverseLift extendFromMeasurableSubtype
  change (if hy : R.quotientMap y.1 ∈ Set.range F.map then
      F.inverseLift ⟨y.1, hy⟩ else Classical.choice hX) = F.inverseLift y
  rw [dif_pos y.property]

/-- Paste maps defined on a measurable set and its complement. -/
noncomputable def pasteComplement
    (s : Set Y) (f : {y : Y // y ∈ s} → X)
    (g : {y : Y // y ∈ sᶜ} → X) : Y → X := by
  classical
  exact fun y => if hy : y ∈ s then f ⟨y, hy⟩ else g ⟨y, hy⟩

/-- Pasting measurable maps given on a measurable set and its complement is measurable. -/
theorem measurable_paste_complement
    (s : Set Y) (hs : MeasurableSet s)
    (f : {y : Y // y ∈ s} → X) (hf : Measurable f)
    (g : {y : Y // y ∈ sᶜ} → X) (hg : Measurable g) :
    Measurable (pasteComplement s f g) := by
  classical
  change Measurable (fun y => if hy : y ∈ s then f ⟨y, hy⟩ else g ⟨y, hy⟩)
  exact Measurable.dite hf hg hs

end ClasswiseBorelEmbedding


/- Branch sets in the paper's Cantor--Bernstein construction. -/
namespace MeasurableCantorBernstein

universe u v
variable {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]

def stage (f : α → β) (g : β → α) : ℕ → Set α
  | 0 => (Set.range g)ᶜ
  | n + 1 => g '' (f '' stage f g n)

def carrier (f : α → β) (g : β → α) : Set α := ⋃ n, stage f g n

theorem stage_measurable (f : α → β) (g : β → α)
    (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g) :
    ∀ n, MeasurableSet (stage f g n) := by
  intro n
  induction n with
  | zero => exact hg.measurableSet_range.compl
  | succ n ih => exact hg.measurableSet_image' (hf.measurableSet_image' ih)

theorem carrier_measurable (f : α → β) (g : β → α)
    (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g) :
    MeasurableSet (carrier f g) :=
  MeasurableSet.iUnion (stage_measurable f g hf hg)

theorem not_mem_carrier_mem_range (f : α → β) (g : β → α)
    (x : α) (hx : x ∉ carrier f g) : x ∈ Set.range g := by
  have hx0 : x ∉ stage f g 0 := by
    intro hx0
    exact hx (Set.mem_iUnion.mpr ⟨0, hx0⟩)
  simpa [stage] using hx0

theorem g_mem_carrier_iff (f : α → β) (g : β → α)
    (hg : Function.Injective g) (y : β) :
    g y ∈ carrier f g ↔ y ∈ f '' carrier f g := by
  constructor
  · intro hy
    rcases Set.mem_iUnion.mp hy with ⟨n, hn⟩
    cases n with
    | zero => simp [stage] at hn
    | succ n =>
      change g y ∈ g '' (f '' stage f g n) at hn
      rcases hn with ⟨z, hz, hzy⟩
      have hzy' : z = y := hg hzy
      subst z
      rcases hz with ⟨x, hx, hxf⟩
      exact ⟨x, Set.mem_iUnion.mpr ⟨n, hx⟩, hxf⟩
  · rintro ⟨x, hx, hxf⟩
    rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
    apply Set.mem_iUnion.mpr
    refine ⟨n + 1, ?_⟩
    change g y ∈ g '' (f '' stage f g n)
    rw [← hxf]
    exact ⟨f x, ⟨x, hn, rfl⟩, rfl⟩

end MeasurableCantorBernstein
end Papers.DixmierSpectra260926319v2


namespace Papers.DixmierSpectra260926319v2.MeasurableCantorBernstein

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  (F : ClasswiseBorelEmbedding P R) (G : ClasswiseBorelEmbedding R P)

local notation "Q" => Quotient P.relation
local notation "S" => Quotient R.relation

theorem map_equivRange_symm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : MeasurableEmbedding f) {b : β} (hb : b ∈ Set.range f) :
    f (hf.equivRange.symm ⟨b, hb⟩) = b := by
  rcases hb with ⟨a, rfl⟩
  simpa using congrArg f (hf.equivRange_symm_apply_mk a)

noncomputable def forwardMap (x : Q) : S := by
  classical
  exact if hx : x ∈ carrier F.map G.map then F.map x else
    G.map_embedding.equivRange.symm
      ⟨x, not_mem_carrier_mem_range F.map G.map x hx⟩

noncomputable def inverseMap (y : S) : Q := by
  classical
  exact if hy : y ∈ F.map '' carrier F.map G.map then
      F.map_embedding.equivRange.symm ⟨y, by
        rcases hy with ⟨x, hx, hxy⟩
        exact ⟨x, hxy⟩⟩
    else G.map y

theorem inverseMap_forwardMap (x : Q) : inverseMap F G (forwardMap F G x) = x := by
  classical
  let A := carrier F.map G.map
  let B := F.map '' A
  by_cases hx : x ∈ A
  · have hfx : F.map x ∈ B := ⟨x, hx, rfl⟩
    simp [forwardMap, inverseMap, A, B, hx, hfx]
  · have hxg : x ∈ Set.range G.map :=
      not_mem_carrier_mem_range F.map G.map x hx
    let z := G.map_embedding.equivRange.symm ⟨x, hxg⟩
    have hgz : G.map z = x := map_equivRange_symm G.map_embedding hxg
    have hzB : z ∉ B := by
      rintro ⟨w, hwA, hwz⟩
      have hgzA : G.map z ∈ A :=
        (g_mem_carrier_iff F.map G.map G.map_embedding.injective z).2
          ⟨w, hwA, hwz⟩
      exact hx (hgz ▸ hgzA)
    simp [forwardMap, inverseMap, A, B, hx, z, hzB, hgz]

theorem forwardMap_inverseMap (y : S) :
    forwardMap F G (inverseMap F G y) = y := by
  classical
  let A := carrier F.map G.map
  let B := F.map '' A
  by_cases hy : y ∈ B
  · rcases hy with ⟨x, hxA, hxy⟩
    have hyB : y ∈ B := ⟨x, hxA, hxy⟩
    have hfx : F.map_embedding.equivRange.symm ⟨y, ⟨x, hxy⟩⟩ = x := by
      subst y
      exact F.map_embedding.equivRange_symm_apply_mk x
    simp [forwardMap, inverseMap, A, B, hyB, hfx, hxA, hxy]
  · have hgy : G.map y ∉ A := by
      intro hgy
      exact hy ((g_mem_carrier_iff F.map G.map G.map_embedding.injective y).1 hgy)
    have hgy_range : G.map y ∈ Set.range G.map := ⟨y, rfl⟩
    simp [forwardMap, inverseMap, A, B, hy, hgy]

theorem measurable_forwardMap : Measurable (forwardMap F G) := by
  classical
  let A := carrier F.map G.map
  have hA : MeasurableSet A := carrier_measurable F.map G.map
    F.map_embedding G.map_embedding
  change Measurable (fun x => if hx : x ∈ A then F.map x else
    G.map_embedding.equivRange.symm
      ⟨x, not_mem_carrier_mem_range F.map G.map x hx⟩)
  exact Measurable.dite
    (F.map_embedding.measurable.comp measurable_subtype_coe)
    (by
      have hcomp : Measurable fun x : {x : Q // x ∈ Aᶜ} =>
        G.map_embedding.equivRange.symm
          ⟨x.1, not_mem_carrier_mem_range F.map G.map x.1 x.2⟩ := by
        apply G.map_embedding.equivRange.measurable_invFun.comp
        exact Measurable.subtype_mk measurable_subtype_coe
          (h := fun x => not_mem_carrier_mem_range F.map G.map x.1 x.2)
      exact hcomp)
    hA

theorem measurable_inverseMap : Measurable (inverseMap F G) := by
  classical
  let A := carrier F.map G.map
  let B := F.map '' A
  have hA : MeasurableSet A := carrier_measurable F.map G.map
    F.map_embedding G.map_embedding
  have hB : MeasurableSet B := F.map_embedding.measurableSet_image' hA
  change Measurable (fun y => if hy : y ∈ B then
    F.map_embedding.equivRange.symm ⟨y, by
      rcases hy with ⟨x, hx, hxy⟩
      exact ⟨x, hxy⟩⟩ else G.map y)
  exact Measurable.dite
    (by
      apply F.map_embedding.equivRange.measurable_invFun.comp
      exact Measurable.subtype_mk measurable_subtype_coe (h := by
        intro y
        rcases y.property with ⟨x, hx, hxy⟩
        exact ⟨x, hxy⟩))
    (G.map_embedding.measurable.comp measurable_subtype_coe)
    hB

noncomputable def measurableQuotientEquiv : Q ≃ᵐ S where
  toEquiv :=
    { toFun := forwardMap F G
      invFun := inverseMap F G
      left_inv := inverseMap_forwardMap F G
      right_inv := forwardMap_inverseMap F G }
  measurable_toFun := measurable_forwardMap F G
  measurable_invFun := measurable_inverseMap F G

noncomputable def forwardLift (x : X) : Y := by
  classical
  let A := carrier F.map G.map
  exact if hx : P.quotientMap x ∈ A then F.forwardLift x else
    G.inverseLift ⟨x, not_mem_carrier_mem_range F.map G.map (P.quotientMap x) hx⟩

noncomputable def inverseLift (y : Y) : X := by
  classical
  let A := carrier F.map G.map
  let B := F.map '' A
  exact if hy : R.quotientMap y ∈ B then
      F.inverseLift ⟨y, by
        rcases hy with ⟨x, hx, hxy⟩
        exact ⟨x, hxy⟩⟩
    else G.forwardLift y

theorem measurable_forwardLift : Measurable (forwardLift F G) := by
  classical
  let A := carrier F.map G.map
  have hA : MeasurableSet (P.quotientMap ⁻¹' A) :=
    (carrier_measurable F.map G.map F.map_embedding G.map_embedding).preimage
      P.measurable_quotientMap
  change Measurable (fun x => if hx : P.quotientMap x ∈ A then F.forwardLift x else
    G.inverseLift
      ⟨x, not_mem_carrier_mem_range F.map G.map (P.quotientMap x) hx⟩)
  exact Measurable.dite
    (F.measurable_forwardLift.comp measurable_subtype_coe)
    (by
      apply G.measurable_inverseLift.comp
      exact Measurable.subtype_mk measurable_subtype_coe (h := fun x =>
        not_mem_carrier_mem_range F.map G.map (P.quotientMap x.1) x.2))
    hA

theorem measurable_inverseLift : Measurable (inverseLift F G) := by
  classical
  let A := carrier F.map G.map
  let B := F.map '' A
  have hA : MeasurableSet A := carrier_measurable F.map G.map
    F.map_embedding G.map_embedding
  have hB : MeasurableSet (R.quotientMap ⁻¹' B) :=
    (F.map_embedding.measurableSet_image' hA).preimage R.measurable_quotientMap
  change Measurable (fun y => if hy : R.quotientMap y ∈ B then
    F.inverseLift ⟨y, by
      rcases hy with ⟨x, hx, hxy⟩
      exact ⟨x, hxy⟩⟩ else G.forwardLift y)
  exact Measurable.dite
    (by
      apply F.measurable_inverseLift.comp
      exact Measurable.subtype_mk measurable_subtype_coe (h := by
        intro y
        rcases y.property with ⟨x, hx, hxy⟩
        exact ⟨x, hxy⟩))
    (G.measurable_forwardLift.comp measurable_subtype_coe)
    hB

theorem quotient_forwardLift (x : X) :
    R.quotientMap (forwardLift F G x) = forwardMap F G (P.quotientMap x) := by
  classical
  let A := carrier F.map G.map
  by_cases hx : P.quotientMap x ∈ A
  · unfold forwardLift forwardMap
    rw [dif_pos hx, dif_pos hx]
    exact F.forwardLift_quotient x
  · unfold forwardLift forwardMap
    rw [dif_neg hx, dif_neg hx]
    exact G.inverseLift_quotient _

theorem quotient_inverseLift (y : Y) :
    P.quotientMap (inverseLift F G y) = inverseMap F G (R.quotientMap y) := by
  classical
  let A := carrier F.map G.map
  let B := F.map '' A
  by_cases hy : R.quotientMap y ∈ B
  · unfold inverseLift inverseMap
    rw [dif_pos hy, dif_pos hy]
    exact F.inverseLift_quotient _
  · unfold inverseLift inverseMap
    rw [dif_neg hy, dif_neg hy]
    exact G.forwardLift_quotient y

structure ClasswiseBorelEquivalence
    {X₀ Y₀ : Type*} [MeasurableSpace X₀] [MeasurableSpace Y₀]
    [StandardBorelSpace X₀] [StandardBorelSpace Y₀]
    (P₀ : BorelQuotientPresentation X₀) (R₀ : BorelQuotientPresentation Y₀) where
  quotientEquiv : Quotient P₀.relation ≃ᵐ Quotient R₀.relation
  forwardLift : X₀ → Y₀
  measurable_forwardLift : Measurable forwardLift
  forward_commutes : ∀ x, R₀.quotientMap (forwardLift x) =
    quotientEquiv (P₀.quotientMap x)
  inverseLift : Y₀ → X₀
  measurable_inverseLift : Measurable inverseLift
  inverse_commutes : ∀ y, P₀.quotientMap (inverseLift y) =
    quotientEquiv.symm (R₀.quotientMap y)

noncomputable def classwiseBorelEquivalence : ClasswiseBorelEquivalence P R where
  quotientEquiv := measurableQuotientEquiv F G
  forwardLift := forwardLift F G
  measurable_forwardLift := measurable_forwardLift F G
  forward_commutes := quotient_forwardLift F G
  inverseLift := inverseLift F G
  measurable_inverseLift := measurable_inverseLift F G
  inverse_commutes := quotient_inverseLift F G

/-- If both embeddings preserve a common label, so does the classwise
Cantor–Bernstein equivalence, in both directions. -/
theorem classwiseBorelEquivalence_over_label {T : Type*}
    (labelP : Q → T) (labelR : S → T)
    (hF : ∀ x, labelR (F.map x) = labelP x)
    (hG : ∀ y, labelP (G.map y) = labelR y) :
    ∃ e : ClasswiseBorelEquivalence P R,
      (∀ x, labelR (e.quotientEquiv x) = labelP x) ∧
      (∀ y, labelP (e.quotientEquiv.symm y) = labelR y) := by
  classical
  let e := classwiseBorelEquivalence F G
  have hForward (x : Q) : labelR (e.quotientEquiv x) = labelP x := by
    change labelR (forwardMap F G x) = labelP x
    by_cases hx : x ∈ carrier F.map G.map
    · simpa only [forwardMap, dif_pos hx] using hF x
    · have hx' : x ∈ Set.range G.map := not_mem_carrier_mem_range F.map G.map x hx
      let y := G.map_embedding.equivRange.symm ⟨x, hx'⟩
      have hy : G.map y = x := map_equivRange_symm G.map_embedding hx'
      rw [forwardMap, dif_neg hx]
      exact (hG y).symm.trans (congrArg labelP hy)
  refine ⟨e, hForward, fun y ↦ ?_⟩
  simpa only [MeasurableEquiv.apply_symm_apply] using (hForward (e.quotientEquiv.symm y)).symm

end MeasurableCantorBernstein
end DixmierSpectra260926319v2
end Papers

