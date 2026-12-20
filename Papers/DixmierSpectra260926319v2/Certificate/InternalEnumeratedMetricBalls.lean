module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalFunctionSpace
public import Papers.DixmierSpectra260926319v2.Certificate.InternalEvaluationCylinderEnumeration

/-!
# Enumerated balls from represented distance and order graphs

Separation forms each ball as a subset of the represented scalar carrier.
A pair of natural indices selects a center and a radius. Replacement
collects the resulting balls into one represented enumeration.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (InternalRelation)
open ForcingSemantics.NameRankFormula
  (zfcModel_kuratowskiPair_exists zfcModel_kuratowskiPair_injective)

/-- A relative ball described by the supplied distance and strict-order graphs. -/
def IsInternalMetricBall (M : MembershipModel)
    (scalar distance strictLess center radius ball : M.Carrier) : Prop :=
  ∀ x : M.Carrier, M.mem x ball ↔ M.mem x scalar ∧
    ∃ r : M.Carrier, InternalBinaryOperationValue M distance x center r ∧
      InternalRelation M strictLess r radius

private noncomputable def ballTestAt {α : Type*} (distance strictLess x center radius : α) :
    MembershipLanguage.Formula α :=
  exOne fun i r => binaryValueAt (i distance) (i x) (i center) r ⊓
    valueAt (i strictLess) r (i radius)

private theorem realize_ballTestAt {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (distance strictLess x center radius : α) :
    (ballTestAt distance strictLess x center radius).Realize v ↔
      ∃ r : M.Carrier, InternalBinaryOperationValue M (v distance) (v x) (v center) r ∧
        InternalRelation M (v strictLess) r (v radius) := by
  simp only [ballTestAt, realize_exOne M, Formula.realize_inf, realize_binaryValueAt M,
    realize_valueAt M, Sum.elim_inl, Sum.elim_inr, InternalRelation, InternalFunctionValue] <;> rfl

/-- The membership-language formula for a represented ball. -/
@[no_expose] noncomputable def internalMetricBallFormula {α : Type*}
    (scalar distance strictLess center radius ball : α) : MembershipLanguage.Formula α :=
  allOne fun i x => (memAt x (i ball)).iff
    (memAt x (i scalar) ⊓ ballTestAt (i distance) (i strictLess) x (i center) (i radius))

theorem internalMetricBallFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (scalar distance strictLess center radius ball : α) :
    (internalMetricBallFormula scalar distance strictLess center radius ball).Realize v ↔
      IsInternalMetricBall M (v scalar) (v distance) (v strictLess) (v center) (v radius) (v ball) := by
  simp only [internalMetricBallFormula, realize_allOne M, Formula.realize_iff,
    Formula.realize_inf, realize_memAt M, realize_ballTestAt M, Sum.elim_inl, Sum.elim_inr,
    IsInternalMetricBall]

/-- Separation and Extensionality give exactly one represented ball. -/
theorem zfcModel_internalMetricBall (Z : ZFCModel)
    (scalar distance strictLess center radius : Z.1.Carrier) :
    ∃! ball : Z.1.Carrier, IsInternalMetricBall Z.1 scalar distance strictLess center radius ball := by
  let formula : MembershipLanguage.Formula (Fin 5) := ballTestAt 0 1 4 2 3
  let params : Fin 4 → Z.1.Carrier := ![distance, strictLess, center, radius]
  obtain ⟨ball, hBall⟩ := zfcModel_separateMembershipFormula Z formula params scalar
  have hSpec : IsInternalMetricBall Z.1 scalar distance strictLess center radius ball := by
    intro x
    exact (hBall x).trans (and_congr Iff.rfl
      (realize_ballTestAt Z.1 (Fin.snoc params x) 0 1 4 2 3))
  exact ⟨ball, hSpec, fun other hOther =>
    Z.2.extensionality other ball fun x => (hOther x).trans (hSpec x).symm⟩

/-- The family of all balls with centers and radii from the supplied sets. -/
def IsInternalMetricBallFamily (M : MembershipModel)
    (scalar distance strictLess centers radii balls : M.Carrier) : Prop :=
  ∀ ball : M.Carrier, M.mem ball balls ↔
    ∃ center : M.Carrier, M.mem center centers ∧
      ∃ radius : M.Carrier, M.mem radius radii ∧
        IsInternalMetricBall M scalar distance strictLess center radius ball

private noncomputable def metricBallMemberAt {α : Type*}
    (scalar distance strictLess centers radii ball : α) : MembershipLanguage.Formula α :=
  exOne fun i center => memAt center (i centers) ⊓
    exOne fun j radius => memAt radius (j (i radii)) ⊓
      internalMetricBallFormula (j (i scalar)) (j (i distance)) (j (i strictLess))
        (j center) radius (j (i ball))

private theorem realize_metricBallMemberAt {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (scalar distance strictLess centers radii ball : α) :
    (metricBallMemberAt scalar distance strictLess centers radii ball).Realize v ↔
      ∃ center : M.Carrier, M.mem center (v centers) ∧
        ∃ radius : M.Carrier, M.mem radius (v radii) ∧
          IsInternalMetricBall M (v scalar) (v distance) (v strictLess) center radius (v ball) := by
  simp only [metricBallMemberAt, realize_exOne M, Formula.realize_inf, realize_memAt M,
    internalMetricBallFormula_realizes M, Sum.elim_inl, Sum.elim_inr]

/-- Power Set and Separation collect precisely the represented balls. -/
theorem zfcModel_internalMetricBallFamily (Z : ZFCModel)
    (scalar distance strictLess centers radii : Z.1.Carrier) :
    ∃ balls : Z.1.Carrier, IsInternalMetricBallFamily Z.1 scalar distance strictLess centers radii balls := by
  let formula : MembershipLanguage.Formula (Fin 6) := metricBallMemberAt 0 1 2 3 4 5
  let params : Fin 5 → Z.1.Carrier := ![scalar, distance, strictLess, centers, radii]
  obtain ⟨powers, hPowers⟩ := Z.2.power_set scalar
  obtain ⟨balls, hBalls⟩ := zfcModel_separateMembershipFormula Z formula params powers
  refine ⟨balls, fun ball => ?_⟩
  have hTruth : formula.Realize (Fin.snoc params ball) ↔
      ∃ center : Z.1.Carrier, Z.1.mem center centers ∧
        ∃ radius : Z.1.Carrier, Z.1.mem radius radii ∧
          IsInternalMetricBall Z.1 scalar distance strictLess center radius ball :=
    realize_metricBallMemberAt Z.1 (Fin.snoc params ball) 0 1 2 3 4 5
  constructor
  · intro h
    exact hTruth.mp ((hBalls ball).mp h).2
  · rintro ⟨center, hCenter, radius, hRadius, hBall⟩
    exact (hBalls ball).mpr
      ⟨(hPowers ball).mpr (fun x hx => ((hBall x).mp hx).1),
        hTruth.mpr ⟨center, hCenter, radius, hRadius, hBall⟩⟩

/-- The ball chosen by the center and radius at a represented pair index. -/
def IsInternalIndexedMetricBall (M : MembershipModel)
    (scalar distance strictLess pairs centerEnum radiusEnum index ball : M.Carrier) : Prop :=
  ∃ p i j : M.Carrier, InternalFunctionValue M pairs index p ∧ M.IsKuratowskiPair i j p ∧
    ∃ center radius : M.Carrier, InternalFunctionValue M centerEnum i center ∧
      InternalFunctionValue M radiusEnum j radius ∧
      IsInternalMetricBall M scalar distance strictLess center radius ball

private noncomputable def metricBallAtIndices {α : Type*}
    (scalar distance strictLess centerEnum radiusEnum i j ball : α) :
    MembershipLanguage.Formula α :=
  exOne fun u center => exOne fun v radius =>
    valueAt (v (u centerEnum)) (v (u i)) (v center) ⊓
      (valueAt (v (u radiusEnum)) (v (u j)) radius ⊓
        internalMetricBallFormula (v (u scalar)) (v (u distance)) (v (u strictLess))
          (v center) radius (v (u ball)))

private theorem realize_metricBallAtIndices {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (scalar distance strictLess centerEnum radiusEnum i j ball : α) :
    (metricBallAtIndices scalar distance strictLess centerEnum radiusEnum i j ball).Realize v ↔
      ∃ center radius : M.Carrier, InternalFunctionValue M (v centerEnum) (v i) center ∧
        InternalFunctionValue M (v radiusEnum) (v j) radius ∧
        IsInternalMetricBall M (v scalar) (v distance) (v strictLess) center radius (v ball) := by
  simp only [metricBallAtIndices, realize_exOne M, Formula.realize_inf, realize_valueAt M,
    internalMetricBallFormula_realizes M, Sum.elim_inl, Sum.elim_inr]

/-- The defining relation used to collect the indexed ball graph by Replacement. -/
@[no_expose] noncomputable def internalIndexedMetricBallFormula {α : Type*}
    (scalar distance strictLess pairs centerEnum radiusEnum index ball : α) :
    MembershipLanguage.Formula α :=
  exOne fun u p => exOne fun v i => exOne fun w j =>
    valueAt (w (v (u pairs))) (w (v (u index))) (w (v p)) ⊓
      (pairAt (w i) j (w (v p)) ⊓
        metricBallAtIndices (w (v (u scalar))) (w (v (u distance))) (w (v (u strictLess)))
          (w (v (u centerEnum))) (w (v (u radiusEnum))) (w i) j (w (v (u ball))))

theorem internalIndexedMetricBallFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (scalar distance strictLess pairs centerEnum radiusEnum index ball : α) :
    (internalIndexedMetricBallFormula scalar distance strictLess pairs centerEnum radiusEnum
      index ball).Realize v ↔
      IsInternalIndexedMetricBall M (v scalar) (v distance) (v strictLess) (v pairs)
        (v centerEnum) (v radiusEnum) (v index) (v ball) := by
  simp only [internalIndexedMetricBallFormula, IsInternalIndexedMetricBall, realize_exOne M,
    Formula.realize_inf, realize_valueAt M, realize_pairAt M, realize_metricBallAtIndices M,
    Sum.elim_inl, Sum.elim_inr]

/-- A represented pair enumeration combines the supplied center and radius enumerations. -/
theorem zfcModel_internalEnumeratedMetricBalls (Z : ZFCModel)
    {omega scalar distance strictLess centers radii pairs centerEnum radiusEnum : Z.1.Carrier}
    (hPairs : IsInternalNaturalPairEnumeration Z.1 omega pairs)
    (hCenters : IsInternalBasisEnumeration Z.1 omega centers centerEnum)
    (hRadii : IsInternalBasisEnumeration Z.1 omega radii radiusEnum) :
    ∃ balls enumeration : Z.1.Carrier,
      IsInternalMetricBallFamily Z.1 scalar distance strictLess centers radii balls ∧
      IsInternalBasisEnumeration Z.1 omega balls enumeration ∧
      ∀ i b, InternalFunctionValue Z.1 enumeration i b ↔ Z.1.mem i omega ∧
        IsInternalIndexedMetricBall Z.1 scalar distance strictLess pairs centerEnum radiusEnum i b := by
  obtain ⟨balls, hFamily⟩ := zfcModel_internalMetricBallFamily Z scalar distance strictLess centers radii
  let formula : MembershipLanguage.Formula (Fin 8) :=
    internalIndexedMetricBallFormula 0 1 2 3 4 5 6 7
  let params : Fin 6 → Z.1.Carrier := ![scalar, distance, strictLess, pairs, centerEnum, radiusEnum]
  have hRealizes (i b : Z.1.Carrier) :
      formula.Realize (Fin.snoc (Fin.snoc params i) b) ↔
        IsInternalIndexedMetricBall Z.1 scalar distance strictLess pairs centerEnum radiusEnum i b :=
    internalIndexedMetricBallFormula_realizes Z.1
      (Fin.snoc (Fin.snoc params i) b) 0 1 2 3 4 5 6 7
  have hTotal (k : Z.1.Carrier) (hk : Z.1.mem k omega) :
      ∃! b, IsInternalIndexedMetricBall Z.1 scalar distance strictLess pairs centerEnum radiusEnum k b := by
    obtain ⟨p, entry, hEntry, hEntryPair⟩ := hPairs.1.2.1 k hk
    have hp : InternalFunctionValue Z.1 pairs k p := ⟨entry, hEntry, hEntryPair⟩
    obtain ⟨i, j, hi, hj, hTag⟩ := (hPairs.2 p).mp ⟨k, hk, hp⟩
    obtain ⟨center, ce, hce, hcPair⟩ := hCenters.1.2.1 i hi
    obtain ⟨radius, re, hre, hrPair⟩ := hRadii.1.2.1 j hj
    have hc : InternalFunctionValue Z.1 centerEnum i center := ⟨ce, hce, hcPair⟩
    have hr : InternalFunctionValue Z.1 radiusEnum j radius := ⟨re, hre, hrPair⟩
    obtain ⟨ball, hBall, hBallUnique⟩ :=
      zfcModel_internalMetricBall Z scalar distance strictLess center radius
    refine ⟨ball, ⟨p, i, j, hp, hTag, center, radius, hc, hr, hBall⟩, ?_⟩
    rintro other ⟨p', i', j', hp', hTag', center', radius', hc', hr', hOther⟩
    have hP : p' = p := graphValue_unique Z.1 hPairs.1 hp' hp
    subst p'
    obtain ⟨hI, hJ⟩ := zfcModel_kuratowskiPair_injective Z hTag' hTag
    subst i'
    subst j'
    have hCenterEq : center' = center := graphValue_unique Z.1 hCenters.1 hc' hc
    have hRadiusEq : radius' = radius := graphValue_unique Z.1 hRadii.1 hr' hr
    subst center'
    subst radius'
    exact hBallUnique other hOther
  obtain ⟨graph, hGraph, hValue⟩ := zfcModel_graphOfRealizedFunction Z omega formula params
    (IsInternalIndexedMetricBall Z.1 scalar distance strictLess pairs centerEnum radiusEnum)
    hRealizes hTotal
  refine ⟨balls, graph, hFamily, ⟨hGraph, fun b => ?_⟩, hValue⟩
  constructor
  · intro hb
    obtain ⟨center, hCenter, radius, hRadius, hBall⟩ := (hFamily b).mp hb
    obtain ⟨i, hi, hc⟩ := (hCenters.2 center).mp hCenter
    obtain ⟨j, hj, hr⟩ := (hRadii.2 radius).mp hRadius
    obtain ⟨p, hTag⟩ := zfcModel_kuratowskiPair_exists Z i j
    obtain ⟨k, hk, hp⟩ := (hPairs.2 p).mpr ⟨i, j, hi, hj, hTag⟩
    exact ⟨k, hk, (hValue k b).mpr ⟨hk, p, i, j, hp, hTag, center, radius, hc, hr, hBall⟩⟩
  · rintro ⟨k, hk, hkb⟩
    obtain ⟨_, p, i, j, hp, hTag, center, radius, hc, hr, hBall⟩ := (hValue k b).mp hkb
    obtain ⟨i', j', hi', hj', hTag'⟩ := (hPairs.2 p).mp ⟨k, hk, hp⟩
    obtain ⟨hI, hJ⟩ := zfcModel_kuratowskiPair_injective Z hTag' hTag
    have hi : Z.1.mem i omega := hI ▸ hi'
    have hj : Z.1.mem j omega := hJ ▸ hj'
    exact (hFamily b).mpr
      ⟨center, (hCenters.2 center).mpr ⟨i, hi, hc⟩,
        radius, (hRadii.2 radius).mpr ⟨j, hj, hr⟩, hBall⟩

end Papers.DixmierSpectra260926319v2.Certificate
