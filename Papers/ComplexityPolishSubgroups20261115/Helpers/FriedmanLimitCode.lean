module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.FriedmanNaturalCode
public import Papers.ComplexityPolishSubgroups20261115.Helpers.FriedmanSequenceCode

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.MembershipCode

open Set Order Topology
open scoped Ordinal

theorem RawValid.mono {c : MembershipCode} {α β : CountableOrdinal} (h : c.RawValid α)
    (hαβ : α.val ≤ β.val) : c.RawValid β := by
  refine ⟨h.active_root, h.endpoints, ?_, h.rooted⟩
  intro n hn
  exact (relationRankBelow_iff_rank_lt _ _ _).mpr
    ⟨h.wellFounded.apply n, (h.rank_lt hn).trans_le hαβ⟩

def repeatPair (c d : MembershipCode) (n : ℕ) : MembershipCode := if n = 0 then c else d

theorem rawValid_repeatPair {α : CountableOrdinal} {c d : MembershipCode}
    (hc : c.RawValid α) (hd : d.RawValid α) (n : ℕ) : (repeatPair c d n).RawValid α := by
  by_cases h : n = 0 <;> simp [repeatPair, h, hc, hd]

def singletonCode (c : MembershipCode) : MembershipCode := sequenceCode (fun _ ↦ c)

def unorderedPairCode (c d : MembershipCode) : MembershipCode := sequenceCode (repeatPair c d)

/-- The Kuratowski pair obtained by two countable-set constructions. -/
def orderedPairCode (c d : MembershipCode) : MembershipCode :=
  unorderedPairCode (singletonCode c) (unorderedPairCode c d)

theorem continuous_orderedPairCode : Continuous (fun p : MembershipCode × MembershipCode ↦ orderedPairCode p.1 p.2) := by
  have hS : Continuous singletonCode := continuous_sequenceCode.comp (continuous_pi fun _ ↦ continuous_id)
  have hP : Continuous (fun p : MembershipCode × MembershipCode ↦ unorderedPairCode p.1 p.2) := by
    apply continuous_sequenceCode.comp
    apply continuous_pi
    intro n
    by_cases h : n = 0
    · simpa only [repeatPair, if_pos h] using (continuous_fst : Continuous (Prod.fst : MembershipCode × MembershipCode → _))
    · simpa only [repeatPair, if_neg h] using (continuous_snd : Continuous (Prod.snd : MembershipCode × MembershipCode → _))
  exact hP.comp ((hS.comp continuous_fst).prodMk hP)

theorem rawValid_singletonCode {c : MembershipCode} {α : CountableOrdinal} (h : c.RawValid α) :
    (singletonCode c).RawValid (CountableOrdinal.succ α) := rawValid_sequenceCode (fun _ ↦ h)

theorem rawValid_unorderedPairCode {c d : MembershipCode} {α : CountableOrdinal}
    (hc : c.RawValid α) (hd : d.RawValid α) : (unorderedPairCode c d).RawValid (CountableOrdinal.succ α) :=
  rawValid_sequenceCode (rawValid_repeatPair hc hd)

theorem rawValid_orderedPairCode {c d : MembershipCode} {α : CountableOrdinal}
    (hc : c.RawValid α) (hd : d.RawValid α) :
    (orderedPairCode c d).RawValid (CountableOrdinal.succ (CountableOrdinal.succ α)) :=
  rawValid_unorderedPairCode (rawValid_singletonCode hc) (rawValid_unorderedPairCode hc hd)

theorem collapse_singletonCode {c : MembershipCode} {α : CountableOrdinal} (h : c.RawValid α) :
    relationCollapse (rawValid_singletonCode h).wellFounded (singletonCode c).root =
      ({relationCollapse h.wellFounded c.root} : ZFSet.{0}) := by
  change relationCollapse (rawValid_sequenceCode (fun _ : ℕ ↦ h)).wellFounded
    (sequenceCode (fun _ ↦ c)).root = _
  rw [collapse_sequenceCode_root (C := fun _ ↦ c) (α := α) (fun _ ↦ h)]
  ext x
  simp only [ZFSet.mem_range, ZFSet.mem_singleton]
  exact ⟨fun ⟨_, hEq⟩ ↦ hEq.symm, fun hEq ↦ ⟨0, hEq.symm⟩⟩

private theorem collapse_of_eq {c d : MembershipCode} {α β : CountableOrdinal}
    (hc : c.RawValid α) (hd : d.RawValid β) (he : c = d) :
    relationCollapse hc.wellFounded c.root = relationCollapse hd.wellFounded d.root := by
  subst d
  rfl

theorem collapse_unorderedPairCode {c d : MembershipCode} {α : CountableOrdinal}
    (hc : c.RawValid α) (hd : d.RawValid α) :
    relationCollapse (rawValid_unorderedPairCode hc hd).wellFounded (unorderedPairCode c d).root =
      ({relationCollapse hc.wellFounded c.root, relationCollapse hd.wellFounded d.root} : ZFSet.{0}) := by
  change relationCollapse (rawValid_sequenceCode (rawValid_repeatPair hc hd)).wellFounded
    (sequenceCode (repeatPair c d)).root = _
  rw [collapse_sequenceCode_root (C := repeatPair c d) (α := α) (rawValid_repeatPair hc hd)]
  ext x
  rw [ZFSet.mem_range, ZFSet.mem_pair]
  constructor
  · rintro ⟨n, hn⟩
    by_cases he : n = 0
    · exact Or.inl (hn.symm.trans (collapse_of_eq (rawValid_repeatPair hc hd n) hc (if_pos he)))
    · exact Or.inr (hn.symm.trans (collapse_of_eq (rawValid_repeatPair hc hd n) hd (if_neg he)))
  · rintro (hl | hr)
    · exact ⟨0, (collapse_of_eq (rawValid_repeatPair hc hd 0) hc (if_pos rfl)).trans hl.symm⟩
    · exact ⟨1, (collapse_of_eq (rawValid_repeatPair hc hd 1) hd (if_neg Nat.one_ne_zero)).trans hr.symm⟩

theorem collapse_orderedPairCode {c d : MembershipCode} {α : CountableOrdinal}
    (hc : c.RawValid α) (hd : d.RawValid α) :
    relationCollapse (rawValid_orderedPairCode hc hd).wellFounded (orderedPairCode c d).root =
      ZFSet.pair (relationCollapse hc.wellFounded c.root) (relationCollapse hd.wellFounded d.root) := by
  unfold orderedPairCode
  rw [collapse_unorderedPairCode (rawValid_singletonCode hc) (rawValid_unorderedPairCode hc hd),
    collapse_singletonCode hc, collapse_unorderedPairCode hc hd]
  rfl

abbrev friedmanRank (α : CountableOrdinal) : CountableOrdinal := friedmanBaseRank.add α

/-- A fixed natural label for each strict predecessor of a countable ordinal. -/
noncomputable def limitTag (a : CountableOrdinal) : Iio a.val → ℕ :=
  (@Countable.exists_injective_nat _ (countable_predecessors a)).choose

theorem limitTag_injective (a : CountableOrdinal) : Function.Injective (limitTag a) :=
  (@Countable.exists_injective_nat _ (countable_predecessors a)).choose_spec

def earlierOrdinal (a : CountableOrdinal) (b : Iio a.val) : CountableOrdinal :=
  ⟨b.val, b.property.trans a.property⟩

/-- A tagged component of a countable disjoint union. -/
noncomputable def taggedLimitCode (a : CountableOrdinal) (b : Iio a.val) (c : MembershipCode) : MembershipCode :=
  orderedPairCode (naturalCode (limitTag a b)) c

set_option maxHeartbeats 800000 in
theorem measurable_taggedLimitCode (a : CountableOrdinal)
    [MeasurableSpace (Iio a.val)] [MeasurableSingletonClass (Iio a.val)] :
    Measurable (fun p : Iio a.val × MembershipCode ↦ taggedLimitCode a p.1 p.2) := by
  let : Countable (Iio a.val) := countable_predecessors a
  let : SecondCountableTopology MembershipCode := polish.toSecondCountableTopology
  have hPair : Measurable (fun p : MembershipCode × MembershipCode ↦ orderedPairCode p.1 p.2) :=
    continuous_orderedPairCode.measurable
  have hTag : Measurable (fun b : Iio a.val ↦ naturalCode (limitTag a b)) := measurable_of_countable _
  exact hPair.comp ((hTag.comp measurable_fst).prodMk measurable_snd)

private theorem rawValid_limitTag {a : CountableOrdinal} (b : Iio a.val) :
    (naturalCode (limitTag a b)).RawValid (friedmanRank (earlierOrdinal a b)) :=
  (rawValid_naturalCode _).mono (by simp only [CountableOrdinal.add_val]; exact le_self_add)

theorem rawValid_taggedLimitCode {a : CountableOrdinal} (ha : IsSuccLimit a.val) (b : Iio a.val)
    {c : MembershipCode} (hc : c.RawValid (friedmanRank (earlierOrdinal a b))) :
    (taggedLimitCode a b c).RawValid (friedmanRank a) := by
  have hTwo := ha.succ_lt (ha.succ_lt b.property)
  have hPlus : (friedmanBaseRank.val + (b.val + 1 + 1)) < friedmanBaseRank.val + a.val :=
    (add_lt_add_iff_left _).mpr (by simpa only [succ_eq_add_one] using hTwo)
  exact (rawValid_orderedPairCode (rawValid_limitTag b) hc).mono (by
    simpa only [CountableOrdinal.succ_val, CountableOrdinal.add_val, earlierOrdinal, add_assoc] using hPlus.le)

theorem collapse_taggedLimitCode_eq_iff {a : CountableOrdinal} (ha : IsSuccLimit a.val) (b e : Iio a.val)
    {c d : MembershipCode} (hc : c.RawValid (friedmanRank (earlierOrdinal a b)))
    (hd : d.RawValid (friedmanRank (earlierOrdinal a e))) :
    relationCollapse (rawValid_taggedLimitCode ha b hc).wellFounded (taggedLimitCode a b c).root =
      relationCollapse (rawValid_taggedLimitCode ha e hd).wellFounded (taggedLimitCode a e d).root ↔
    b = e ∧ relationCollapse hc.wellFounded c.root = relationCollapse hd.wellFounded d.root := by
  change relationCollapse (rawValid_orderedPairCode (rawValid_limitTag b) hc).wellFounded
    (orderedPairCode (naturalCode (limitTag a b)) c).root =
    relationCollapse (rawValid_orderedPairCode (rawValid_limitTag e) hd).wellFounded
      (orderedPairCode (naturalCode (limitTag a e)) d).root ↔ _
  rw [collapse_orderedPairCode (rawValid_limitTag b) hc, collapse_orderedPairCode (rawValid_limitTag e) hd,
    ZFSet.pair_inj]
  change (relationCollapse (rawValid_naturalCode (limitTag a b)).wellFounded _ =
    relationCollapse (rawValid_naturalCode (limitTag a e)).wellFounded _ ∧ _) ↔ _
  rw [collapse_naturalCode_eq_iff]
  exact and_congr ⟨fun h ↦ limitTag_injective a h, congrArg (limitTag a)⟩ Iff.rfl

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.MembershipCode
