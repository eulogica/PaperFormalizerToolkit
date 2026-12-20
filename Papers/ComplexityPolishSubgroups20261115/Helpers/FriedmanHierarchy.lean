module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.FriedmanLimitCode
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures

open Set MeasureTheory Order
open scoped Ordinal Cardinal

/-- A stage of Friedman's hierarchy, retaining its domain, measurable structure,
and equivalence relation as one bundle. -/
structure FriedmanLevel where
  Carrier : Type
  measurableSpace : MeasurableSpace Carrier
  Rel : Carrier → Carrier → Prop
  isEquiv : Equivalence Rel

/-- Mutual coverage on sequences, the NCS operation from Friedman's definition. -/
def friedmanNCSRel {X : Type} (R : X → X → Prop) (x y : ℕ → X) : Prop :=
  (∀ n, ∃ m, R (x n) (y m)) ∧ (∀ m, ∃ n, R (x n) (y m))

/-- The relation on a tagged disjoint union: labels agree and the component
equivalence relates the two values. -/
def friedmanSigmaRel {ι : Type} (L : ι → FriedmanLevel)
    (x y : Σ i, (L i).Carrier) : Prop :=
  ∃ h : x.1 = y.1, (L x.1).Rel x.2 (h ▸ y.2)

def friedmanBaseLevel : FriedmanLevel where
  Carrier := ℕ
  measurableSpace := ⊤
  Rel := Eq
  isEquiv := ⟨fun _ => rfl, fun {_ _} h => h.symm,
    fun {_ _ _} h₁ h₂ => h₁.trans h₂⟩

def friedmanSuccessorLevel (L : FriedmanLevel) : FriedmanLevel where
  Carrier := ℕ → L.Carrier
  measurableSpace := by
    letI : ∀ _ : ℕ, MeasurableSpace L.Carrier := fun _ => L.measurableSpace
    exact inferInstance
  Rel := friedmanNCSRel L.Rel
  isEquiv := by
    constructor
    · intro x
      constructor
      · intro n
        exact ⟨n, L.isEquiv.refl (x n)⟩
      · intro n
        exact ⟨n, L.isEquiv.refl (x n)⟩
    · intro x y h
      exact ⟨fun n => by
        obtain ⟨m, hm⟩ := h.2 n
        exact ⟨m, L.isEquiv.symm hm⟩,
        fun m => by
        obtain ⟨n, hn⟩ := h.1 m
        exact ⟨n, L.isEquiv.symm hn⟩⟩
    · intro x y z hxy hyz
      constructor
      · intro n
        obtain ⟨m, hxm⟩ := hxy.1 n
        obtain ⟨k, hmk⟩ := hyz.1 m
        exact ⟨k, L.isEquiv.trans hxm hmk⟩
      · intro k
        obtain ⟨m, hmk⟩ := hyz.2 k
        obtain ⟨n, hnm⟩ := hxy.2 m
        exact ⟨n, L.isEquiv.trans hnm hmk⟩

@[simp] theorem friedmanSuccessorLevel_carrier (L : FriedmanLevel) :
    (friedmanSuccessorLevel L).Carrier = (ℕ → L.Carrier) := rfl

def friedmanLimitLevel {ι : Type} (L : ι → FriedmanLevel) : FriedmanLevel where
  Carrier := Σ i, (L i).Carrier
  measurableSpace := by
    letI (i : ι) : MeasurableSpace (L i).Carrier := (L i).measurableSpace
    exact inferInstance
  Rel := friedmanSigmaRel L
  isEquiv := by
    constructor
    · intro x
      rcases x with ⟨i, xval⟩
      exact ⟨rfl, (L i).isEquiv.refl xval⟩
    · intro x y h
      rcases x with ⟨i, xval⟩
      rcases y with ⟨j, yval⟩
      obtain ⟨hidx, hxy⟩ := h
      change i = j at hidx
      subst j
      exact ⟨rfl, (L i).isEquiv.symm hxy⟩
    · intro x y z hxy hyz
      rcases x with ⟨i, xval⟩
      rcases y with ⟨j, yval⟩
      rcases z with ⟨k, zval⟩
      obtain ⟨hxyidx, hxyrel⟩ := hxy
      obtain ⟨hyzidx, hyzrel⟩ := hyz
      change i = j at hxyidx
      change j = k at hyzidx
      subst j
      subst k
      exact ⟨rfl, (L i).isEquiv.trans hxyrel hyzrel⟩

@[simp] theorem friedmanLimitLevel_carrier {ι : Type} (L : ι → FriedmanLevel) :
    (friedmanLimitLevel L).Carrier = (Σ i, (L i).Carrier) := rfl

/-- Friedman's exact zero/successor/limit hierarchy on ordinal-indexed stages. -/
noncomputable def friedmanLevel (a : Ordinal) : FriedmanLevel :=
  @Ordinal.limitRecOn (fun _ : Ordinal => FriedmanLevel) a
    friedmanBaseLevel
    (fun _ => friedmanSuccessorLevel)
    (fun l _ ih => friedmanLimitLevel fun b : l.ToType =>
      ih b.toOrd.val b.toOrd.property)

@[simp] theorem friedmanLevel_zero : friedmanLevel 0 = friedmanBaseLevel := by
  simp [friedmanLevel, Ordinal.limitRecOn_zero]

@[simp] theorem friedmanLevel_succ (a : Ordinal) :
    friedmanLevel (a + 1) = friedmanSuccessorLevel (friedmanLevel a) := by
  simp [friedmanLevel, Ordinal.limitRecOn_add_one]

theorem friedmanLevel_limit (a : Ordinal) (ha : IsSuccLimit a) :
    friedmanLevel a = friedmanLimitLevel (fun b : a.ToType => friedmanLevel b.toOrd.val) := by
  simp [friedmanLevel, friedmanLimitLevel, ha]
  apply MeasurableSpace.ext
  intro s
  rfl

@[simp] theorem friedmanLevel_carrier_succ (a : Ordinal) :
    (friedmanLevel (a + 1)).Carrier = (ℕ → (friedmanLevel a).Carrier) := by
  rw [friedmanLevel_succ, friedmanSuccessorLevel_carrier]

@[simp] theorem friedmanLevel_carrier_limit (a : Ordinal) (ha : IsSuccLimit a) :
    (friedmanLevel a).Carrier = (Σ b : a.ToType, (friedmanLevel b.toOrd.val).Carrier) := by
  rw [friedmanLevel_limit a ha, friedmanLimitLevel_carrier]

end Papers.ComplexityPolishSubgroups20261115.CountableStructures

namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.MembershipCode

open Papers.ComplexityPolishSubgroups20261115.CountableStructures
open Order Topology
open scoped Ordinal Cardinal

/-- The recursive raw membership code for the exact Friedman hierarchy. At a limit,
the component ordinal is retained by the tagged-pair constructor. -/
noncomputable def friedmanRawCode (a : Papers.ComplexityPolishSubgroups20261115.CountableOrdinal) :
    (friedmanLevel a.val).Carrier → MembershipCode :=
  @Ordinal.limitRecOn
    (fun o : Ordinal => (h : o < ω₁) → (friedmanLevel o).Carrier → MembershipCode)
    a.val
    (fun _ n => by
      have hn : ℕ := by simpa only [friedmanLevel_zero, friedmanBaseLevel] using n
      exact naturalCode hn)
    (fun β rec hsucc x => by
      have hx : ℕ → (friedmanLevel β).Carrier := by
        simpa only [friedmanLevel_carrier_succ] using x
      exact sequenceCode (fun n =>
        rec ((lt_add_one β).trans hsucc) (hx n)))
    (fun l hl rec hlimit x => by
      have hx : Σ b : l.ToType, (friedmanLevel b.toOrd.val).Carrier := by
        simpa only [friedmanLevel_carrier_limit l hl] using x
      let a' : Papers.ComplexityPolishSubgroups20261115.CountableOrdinal := ⟨l, hlimit⟩
      exact taggedLimitCode a' hx.1.toOrd
        (rec hx.1.toOrd.val hx.1.toOrd.property
          (hx.1.toOrd.property.trans hlimit) hx.2))
    a.property

private def friedmanZeroInput (x : (friedmanLevel 0).Carrier) : ℕ :=
  cast (congrArg FriedmanLevel.Carrier friedmanLevel_zero) x

private def friedmanSuccInput (a : Ordinal) (x : (friedmanLevel (a + 1)).Carrier) :
    ℕ → (friedmanLevel a).Carrier :=
  cast (friedmanLevel_carrier_succ a) x

private def friedmanLimitInput (a : Ordinal) (ha : IsSuccLimit a)
    (x : (friedmanLevel a).Carrier) : Σ b : a.ToType, (friedmanLevel b.toOrd.val).Carrier :=
  cast (friedmanLevel_carrier_limit a ha) x

private theorem friedmanRawCode_zero (h : (0 : Ordinal) < ω₁)
    (x : (friedmanLevel 0).Carrier) :
    friedmanRawCode ⟨0, h⟩ x = naturalCode (friedmanZeroInput x) := by
  simp only [friedmanRawCode, Ordinal.limitRecOn_zero]
  rfl

private theorem friedmanRawCode_succ (a : Ordinal) (h : a + 1 < ω₁)
    (x : (friedmanLevel (a + 1)).Carrier) :
    friedmanRawCode ⟨a + 1, h⟩ x = sequenceCode
      (fun n ↦ friedmanRawCode ⟨a, (lt_add_one a).trans h⟩ (friedmanSuccInput a x n)) := by
  simp only [friedmanRawCode, Ordinal.limitRecOn_add_one]
  rfl

private theorem friedmanRawCode_limit (a : Ordinal) (h : a < ω₁) (ha : IsSuccLimit a)
    (x : (friedmanLevel a).Carrier) :
    let y := friedmanLimitInput a ha x
    friedmanRawCode ⟨a, h⟩ x = taggedLimitCode ⟨a, h⟩ y.1.toOrd
      (friedmanRawCode (earlierOrdinal ⟨a, h⟩ y.1.toOrd) y.2) := by
  simp only [friedmanRawCode, Ordinal.limitRecOn_limit _ _ _ _ ha]
  rfl

/-- Every code for a fixed Friedman stage has the same countable upper rank bound. -/
theorem rawValid_friedmanRawCode (a : CountableOrdinal) (x : (friedmanLevel a.val).Carrier) :
    (friedmanRawCode a x).RawValid (friedmanRank a) := by
  obtain ⟨a, ha⟩ := a
  refine Ordinal.limitRecOn
    (motive := fun a ↦ ∀ (h : a < ω₁) (x : (friedmanLevel a).Carrier),
      (friedmanRawCode ⟨a, h⟩ x).RawValid (friedmanRank ⟨a, h⟩)) a ?_ ?_ ?_ ha x
  · intro h x
    rw [friedmanRawCode_zero]
    exact (rawValid_naturalCode (friedmanZeroInput x)).mono (by
      rw [CountableOrdinal.add_val, add_zero])
  · intro a ih h x
    rw [friedmanRawCode_succ]
    exact (rawValid_sequenceCode
      (fun n ↦ ih ((lt_add_one a).trans h) (friedmanSuccInput a x n))).mono (by
        simp only [CountableOrdinal.succ_val, CountableOrdinal.add_val, add_assoc, le_refl])
  · intro a ha ih h x
    rw [friedmanRawCode_limit a h ha]
    let y := friedmanLimitInput a ha x
    exact rawValid_taggedLimitCode (a := ⟨a, h⟩) ha y.1.toOrd
      (ih y.1.toOrd.val y.1.toOrd.property (y.1.toOrd.property.trans h) y.2)

private theorem measurable_friedmanLevel_cast {L M : FriedmanLevel} (h : L = M) :
    @Measurable L.Carrier M.Carrier L.measurableSpace M.measurableSpace
      (cast (congrArg FriedmanLevel.Carrier h)) := by
  subst M
  exact @measurable_id _ L.measurableSpace

set_option maxHeartbeats 800000 in
/-- The recursive code is Borel for the product and disjoint-union measurable structures
of the exact Friedman hierarchy. -/
theorem measurable_friedmanRawCode (a : CountableOrdinal) :
    @Measurable (friedmanLevel a.val).Carrier MembershipCode
      (friedmanLevel a.val).measurableSpace inferInstance (friedmanRawCode a) := by
  obtain ⟨a, ha⟩ := a
  let : SecondCountableTopology MembershipCode := polish.toSecondCountableTopology
  have hSeq : Measurable (sequenceCode : (ℕ → MembershipCode) → MembershipCode) :=
    continuous_sequenceCode.measurable
  have hPair : Measurable
      (fun p : MembershipCode × MembershipCode ↦ orderedPairCode p.1 p.2) :=
    continuous_orderedPairCode.measurable
  refine Ordinal.limitRecOn
    (motive := fun a ↦ ∀ h : a < ω₁,
      @Measurable (friedmanLevel a).Carrier MembershipCode
        (friedmanLevel a).measurableSpace inferInstance (friedmanRawCode ⟨a, h⟩)) a ?_ ?_ ?_ ha
  · intro h
    rw [funext (friedmanRawCode_zero h)]
    have hNat : @Measurable ℕ MembershipCode friedmanBaseLevel.measurableSpace
        inferInstance naturalCode := by
      intro s hs
      trivial
    exact hNat.comp (measurable_friedmanLevel_cast friedmanLevel_zero)
  · intro a ih h
    rw [funext (friedmanRawCode_succ a h)]
    let : MeasurableSpace (friedmanLevel a).Carrier := (friedmanLevel a).measurableSpace
    have hCodes : Measurable (fun y : ℕ → (friedmanLevel a).Carrier ↦
        fun n ↦ friedmanRawCode ⟨a, (lt_add_one a).trans h⟩ (y n)) :=
      measurable_pi_lambda _ fun n ↦ (ih ((lt_add_one a).trans h)).comp (measurable_pi_apply n)
    exact (hSeq.comp hCodes).comp (measurable_friedmanLevel_cast (friedmanLevel_succ a))
  · intro a ha ih h
    rw [funext (friedmanRawCode_limit a h ha)]
    let _ : ∀ b : a.ToType, MeasurableSpace (friedmanLevel b.toOrd.val).Carrier :=
      fun b ↦ (friedmanLevel b.toOrd.val).measurableSpace
    have hTagged : Measurable
        (fun y : Σ b : a.ToType, (friedmanLevel b.toOrd.val).Carrier ↦
          taggedLimitCode ⟨a, h⟩ y.1.toOrd
            (friedmanRawCode (earlierOrdinal ⟨a, h⟩ y.1.toOrd) y.2)) := by
      apply Measurable.of_comap_le
      refine le_iInf fun b ↦ MeasurableSpace.comap_le_iff_le_map.2 ?_
      change Measurable (fun x : (friedmanLevel b.toOrd.val).Carrier ↦
        orderedPairCode (naturalCode (limitTag ⟨a, h⟩ b.toOrd))
          (friedmanRawCode (earlierOrdinal ⟨a, h⟩ b.toOrd) x))
      have hCode : @Measurable (friedmanLevel b.toOrd.val).Carrier MembershipCode
          (friedmanLevel b.toOrd.val).measurableSpace inferInstance
          (friedmanRawCode (earlierOrdinal ⟨a, h⟩ b.toOrd)) :=
        ih b.toOrd.val b.toOrd.property (b.toOrd.property.trans h)
      have hProd : Measurable
          (fun x : (friedmanLevel b.toOrd.val).Carrier ↦
            (naturalCode (limitTag ⟨a, h⟩ b.toOrd),
              friedmanRawCode (earlierOrdinal ⟨a, h⟩ b.toOrd) x)) :=
        measurable_const.prodMk hCode
      exact hPair.comp hProd
    exact hTagged.comp (measurable_friedmanLevel_cast (friedmanLevel_limit a ha))

/-- The set represented at the root of a Friedman code. -/
noncomputable def friedmanCollapse (a : CountableOrdinal) (x : (friedmanLevel a.val).Carrier) :
    ZFSet.{0} :=
  relationCollapse (rawValid_friedmanRawCode a x).wellFounded (friedmanRawCode a x).root

private theorem friedmanCollapse_eq_of_code_eq {a β : CountableOrdinal}
    {x : (friedmanLevel a.val).Carrier} {c : MembershipCode}
    (h : friedmanRawCode a x = c) (hc : c.RawValid β) :
    friedmanCollapse a x = relationCollapse hc.wellFounded c.root := by
  subst c
  rfl

private theorem friedmanLevel_cast_rel {L M : FriedmanLevel} (h : L = M) (x y : L.Carrier) :
    L.Rel x y ↔ M.Rel (cast (congrArg FriedmanLevel.Carrier h) x)
      (cast (congrArg FriedmanLevel.Carrier h) y) := by
  subst M
  rfl

set_option maxHeartbeats 800000 in
/-- Two inputs at a Friedman stage are equivalent exactly when the codes have
equal collapsed roots. -/
theorem friedmanLevel_rel_iff_collapse_eq (a : CountableOrdinal)
    (x y : (friedmanLevel a.val).Carrier) :
    (friedmanLevel a.val).Rel x y ↔ friedmanCollapse a x = friedmanCollapse a y := by
  obtain ⟨a, ha⟩ := a
  refine Ordinal.limitRecOn
    (motive := fun a ↦ ∀ (h : a < ω₁) (x y : (friedmanLevel a).Carrier),
      (friedmanLevel a).Rel x y ↔ friedmanCollapse ⟨a, h⟩ x = friedmanCollapse ⟨a, h⟩ y)
    a ?_ ?_ ?_ ha x y
  · intro h x y
    rw [friedmanCollapse_eq_of_code_eq (friedmanRawCode_zero h x)
      (rawValid_naturalCode (friedmanZeroInput x)),
      friedmanCollapse_eq_of_code_eq (friedmanRawCode_zero h y)
        (rawValid_naturalCode (friedmanZeroInput y)),
      collapse_naturalCode_eq_iff]
    exact friedmanLevel_cast_rel friedmanLevel_zero x y
  · intro a ih h x y
    let b : CountableOrdinal := ⟨a, (lt_add_one a).trans h⟩
    let X := friedmanSuccInput a x
    let Y := friedmanSuccInput a y
    have hX (n : ℕ) : (friedmanRawCode b (X n)).RawValid (friedmanRank b) :=
      rawValid_friedmanRawCode b (X n)
    have hY (n : ℕ) : (friedmanRawCode b (Y n)).RawValid (friedmanRank b) :=
      rawValid_friedmanRawCode b (Y n)
    rw [friedmanCollapse_eq_of_code_eq (friedmanRawCode_succ a h x) (rawValid_sequenceCode hX),
      friedmanCollapse_eq_of_code_eq (friedmanRawCode_succ a h y) (rawValid_sequenceCode hY),
      collapse_sequenceCode_eq_iff hX hY]
    refine (friedmanLevel_cast_rel (friedmanLevel_succ a) x y).trans ?_
    change friedmanNCSRel (friedmanLevel a).Rel X Y ↔
      (∀ n, ∃ m, friedmanCollapse b (X n) = friedmanCollapse b (Y m)) ∧
        (∀ m, ∃ n, friedmanCollapse b (X n) = friedmanCollapse b (Y m))
    exact and_congr
      (forall_congr' fun n ↦ exists_congr fun m ↦ ih b.property (X n) (Y m))
      (forall_congr' fun m ↦ exists_congr fun n ↦ ih b.property (X n) (Y m))
  · intro a ha ih h x y
    let b : CountableOrdinal := ⟨a, h⟩
    let X := friedmanLimitInput a ha x
    let Y := friedmanLimitInput a ha y
    have hX := rawValid_friedmanRawCode (earlierOrdinal b X.1.toOrd) X.2
    have hY := rawValid_friedmanRawCode (earlierOrdinal b Y.1.toOrd) Y.2
    have hXT := rawValid_taggedLimitCode (a := b) ha X.1.toOrd hX
    have hYT := rawValid_taggedLimitCode (a := b) ha Y.1.toOrd hY
    rw [friedmanCollapse_eq_of_code_eq (friedmanRawCode_limit a h ha x) hXT,
      friedmanCollapse_eq_of_code_eq (friedmanRawCode_limit a h ha y) hYT]
    refine (friedmanLevel_cast_rel (friedmanLevel_limit a ha) x y).trans ?_
    have hSigma (u v : Σ i : a.ToType, (friedmanLevel i.toOrd.val).Carrier) :
        friedmanSigmaRel (fun i : a.ToType ↦ friedmanLevel i.toOrd.val) u v ↔
          u.1.toOrd = v.1.toOrd ∧
            friedmanCollapse (earlierOrdinal b u.1.toOrd) u.2 =
              friedmanCollapse (earlierOrdinal b v.1.toOrd) v.2 := by
      rcases u with ⟨i, u⟩
      rcases v with ⟨j, v⟩
      have hCode := ih i.toOrd.val i.toOrd.property (i.toOrd.property.trans h)
      constructor
      · rintro ⟨e, hRel⟩
        change i = j at e
        subst j
        exact ⟨rfl, (hCode u v).mp hRel⟩
      · rintro ⟨e, hEq⟩
        have e' : i = j := Ordinal.ToType.mk.symm.injective e
        subst j
        exact ⟨rfl, (hCode u v).mpr hEq⟩
    exact (hSigma X Y).trans
      (collapse_taggedLimitCode_eq_iff (a := b) ha X.1.toOrd Y.1.toOrd hX hY).symm

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.MembershipCode
