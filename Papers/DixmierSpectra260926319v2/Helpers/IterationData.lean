module

public import Papers.DixmierSpectra260926319v2.Helpers.ForcingSemantics
public import Papers.DixmierSpectra260926319v2.Helpers.ModelTheoryZF
public import Toolkit.Foundations.SetTheory.CountableGenericFilter
public import Mathlib.Data.Countable.Defs

/-!
# Countable generic stages and quotient extensions

This module turns a countable enumeration of internally represented dense sets into a generic
filter, citing Jech's published Rasiowa–Sikorski lemma, and constructs the quotient membership
structure from an explicit name-equality/congruence interface. It does not yet construct internal
Sacks predicates or a countable-support iteration; those remain separate obligations.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.IterationData

open ForcingSemantics

variable {M : ModelTheory.MembershipModel}

/-- An internal preorder together with antisymmetry on its conditions. -/
structure InternalPoset (M : ModelTheory.MembershipModel) where
  preorder : InternalPreorder M
  laws : preorder.IsPreorder
  antisymm : ∀ {p q}, preorder.IsCondition p → preorder.IsCondition q →
    preorder.Strengthens p q → preorder.Strengthens q p → p = q

namespace InternalPoset

/-- External conditions represented by members of the internal condition set. -/
abbrev Condition (P : InternalPoset M) :=
  {p : M.Carrier // P.preorder.IsCondition p}

instance instPartialOrder (P : InternalPoset M) : PartialOrder P.Condition where
  le p q := P.preorder.Strengthens p.val q.val
  le_refl p := P.laws.1 p.val p.property
  le_trans p q r hpq hqr := P.laws.2 p.val q.val r.val
    p.property q.property r.property hpq hqr
  le_antisymm p q hpq hqp := by
    apply Subtype.ext
    exact P.antisymm p.property q.property hpq hqp

/-- A subset of the subtype of conditions represented by an internal dense set. -/
def representedDense (P : InternalPoset M) (D : M.Carrier) : Set P.Condition :=
  {p | M.mem p.val D}

/-- The internal-density hypothesis makes the represented subset externally dense. -/
theorem representedDense_isDense (P : InternalPoset M) (D : M.Carrier)
    (hD : InternalDense P.preorder D) :
    Toolkit.Foundations.SetTheory.CountableGenericFilter.IsDenseSet
      (representedDense P D) := by
  intro p
  obtain ⟨q, hq, hqp, hqD⟩ := hD.2 p.val p.property
  exact ⟨⟨q, hq⟩, hqD, hqp⟩

/-- An enumeration of every dense subset represented by an element of the internal model.
The existence of this enumeration is the countability bridge still required from a countable model.
-/
structure DenseEnumeration (P : InternalPoset M) where
  sets : ℕ → Set P.Condition
  dense : ∀ n,
    Toolkit.Foundations.SetTheory.CountableGenericFilter.IsDenseSet (sets n)
  covers : ∀ D, InternalDense P.preorder D →
    ∃ n, ∀ p, p ∈ sets n ↔ M.mem p.val D

/-- If the model carrier is countable, enumerate all internally represented dense sets.
Non-dense carrier elements are replaced by the always-dense set of all conditions. -/
noncomputable def DenseEnumeration.ofCountableCarrier (P : InternalPoset M)
    [Nonempty M.Carrier] [Countable M.Carrier] : DenseEnumeration P := by
  classical
  let enum : ℕ → M.Carrier := Classical.choose (exists_surjective_nat M.Carrier)
  have hEnum : Function.Surjective enum :=
    Classical.choose_spec (exists_surjective_nat M.Carrier)
  have hConditions : InternalDense P.preorder P.preorder.conditions := by
    constructor
    · intro q hq
      exact hq
    · intro p hp
      exact ⟨p, hp, P.laws.1 p hp, hp⟩
  let defaultDense : Set P.Condition := P.representedDense P.preorder.conditions
  let sets : ℕ → Set P.Condition := fun n =>
    if h : InternalDense P.preorder (enum n) then P.representedDense (enum n) else defaultDense
  refine ⟨sets, ?_, ?_⟩
  · intro n
    by_cases h : InternalDense P.preorder (enum n)
    · simpa [sets, h] using P.representedDense_isDense (enum n) h
    · simpa [sets, h, defaultDense] using
        P.representedDense_isDense P.preorder.conditions hConditions
  · intro D hD
    obtain ⟨n, hn⟩ := hEnum D
    refine ⟨n, ?_⟩
    intro p
    simp [sets, hn, hD, defaultDense, representedDense]
/-- A filter on the external condition subtype which meets every internally represented dense set.
-/
structure CountableGenericStage (P : InternalPoset M) where
  generic : Set P.Condition
  nonempty : ∃ p, p ∈ generic
  filter : Toolkit.Foundations.SetTheory.CountableGenericFilter.IsForcingFilter generic
  meetsInternalDense : ∀ D, InternalDense P.preorder D →
    ∃ p, p ∈ generic ∧ M.mem p.val D

/-- Build a generic stage from a dense-set enumeration by the cited countable generic-filter
result. This invokes the named Jech source axiom, rather than reproducing its diagonal proof. -/
noncomputable def ofDenseEnumeration (P : InternalPoset M) (D : DenseEnumeration P)
    (p₀ : P.Condition) : CountableGenericStage P := by
  classical
  let sourceResult :=
    Toolkit.Foundations.SetTheory.CountableGenericFilter.jech_ch14_lemma14_4_countable_dense_sets
      D.sets D.dense p₀
  let G := Classical.choose sourceResult
  have hsource := Classical.choose_spec sourceResult
  rcases hsource with ⟨hp₀, hfilter, hmeet⟩
  refine ⟨G, ⟨p₀, hp₀⟩, hfilter, ?_⟩
  intro d hd
  obtain ⟨n, hn⟩ := D.covers d hd
  obtain ⟨p, hpG, hpD⟩ := hmeet n
  refine ⟨p, hpG, ?_⟩
  rw [hn] at hpD
  exact hpD

/-- For a countable model carrier, the generic stage follows directly from the Jech source gate. -/
noncomputable def CountableGenericStage.ofCountableCarrier (P : InternalPoset M)
    [Nonempty M.Carrier] [Countable M.Carrier] (p₀ : P.Condition) : CountableGenericStage P :=
  ofDenseEnumeration P (DenseEnumeration.ofCountableCarrier P) p₀
/-- A semantic ZFC model has a nonempty carrier by its empty-set axiom, so countability of its
carrier suffices to invoke the cited countable generic-filter result. -/
noncomputable def CountableGenericStage.ofCountableZFCModel
    (M : ModelTheory.ZFCModel) [Countable M.1.Carrier]
    (P : InternalPoset M.1) (p₀ : P.Condition) : CountableGenericStage P := by
  letI : Nonempty M.1.Carrier := ModelTheory.ZFCModel.nonemptyCarrier M
  exact ofCountableCarrier P p₀

/-- View a filter on the condition subtype as a subset of the model carrier. -/
def CountableGenericStage.asCarrierSet (P : InternalPoset M)
    (G : CountableGenericStage P) : Set M.Carrier :=
  {p | ∃ hp : P.preorder.IsCondition p, (⟨p, hp⟩ : P.Condition) ∈ G.generic}

/-- The generic filter laws transfer from the condition subtype to the carrier presentation used by
`GenericForcingContext`. -/
theorem CountableGenericStage.toGenericFilter (P : InternalPoset M)
    (G : CountableGenericStage P) :
    GenericFilter P.preorder (G.asCarrierSet P) := by
  constructor
  · intro p hp
    exact hp.1
  · obtain ⟨p, hp⟩ := G.nonempty
    exact ⟨p.val, ⟨p.property, hp⟩⟩
  · intro p q hp hq hpq
    obtain ⟨hpcond, hpG⟩ := hp
    exact ⟨hq, G.filter.1 hpG hpq⟩
  · intro p q hp hq
    obtain ⟨_, hpG⟩ := hp
    obtain ⟨_, hqG⟩ := hq
    obtain ⟨r, hrG, hrp, hrq⟩ := G.filter.2 hpG hqG
    exact ⟨r.val, ⟨r.property, hrG⟩, hrp, hrq⟩
  · intro D hD
    obtain ⟨p, hpG, hpD⟩ := G.meetsInternalDense D hD
    exact ⟨p.val, ⟨p.property, hpG⟩, hpD⟩

/-- The model-relative forcing context generated by a countable generic stage. -/
noncomputable def CountableGenericStage.toContext (P : InternalPoset M)
    (G : CountableGenericStage P) : GenericForcingContext M where
  forcing := P.preorder
  preorder := P.laws
  generic := G.asCarrierSet P
  genericFilter := G.toGenericFilter P

end InternalPoset

/-- Directly construct a model-relative generic context over a countable semantic ZFC model. The
underlying filter is obtained from the Jech 14.4 source gate through the countable-stage helper. -/
noncomputable def GenericForcingContext.ofCountableZFCModel
    (M : ModelTheory.ZFCModel) [Countable M.1.Carrier]
    (P : InternalPoset M.1) (p₀ : P.Condition) : GenericForcingContext M.1 :=
  (InternalPoset.CountableGenericStage.ofCountableZFCModel M P p₀).toContext P

/-- Restrict an existing generic context to a subforcing on the same membership model, provided
the old generic filter is contained in the restricted condition set and every internally
represented dense set for the restriction is already dense for the original forcing. This is a
same-model inheritance result; it does not construct an intermediate model or prove that a
particular iteration restriction satisfies these hypotheses. -/
noncomputable def GenericForcingContext.restrictConditions
    (E : GenericForcingContext M) (conditions : M.Carrier)
    (hconditions : ∀ p, M.mem p conditions → E.forcing.IsCondition p)
    (hgeneric : ∀ p, p ∈ E.generic → M.mem p conditions)
    (hdense : ∀ D, InternalDense
      ⟨conditions, E.forcing.strengthensFormula⟩ D → InternalDense E.forcing D) :
    GenericForcingContext M where
  forcing := ⟨conditions, E.forcing.strengthensFormula⟩
  preorder := by
    constructor
    · intro p hp
      exact E.preorder.1 p (hconditions p hp)
    · intro p q r hp hq hr hpq hqr
      exact E.preorder.2 p q r (hconditions p hp) (hconditions q hq)
        (hconditions r hr) hpq hqr
  generic := E.generic
  genericFilter := by
    constructor
    · intro p hp
      exact hgeneric p hp
    · exact E.genericFilter.nonempty
    · intro p q hp hq hpq
      exact E.genericFilter.upward hp (hconditions q hq) hpq
    · intro p q hp hq
      exact E.genericFilter.directed hp hq
    · intro D hD
      exact E.genericFilter.meets_internal_dense D (hdense D hD)

namespace GenericQuotientInterface

variable {E : GenericForcingContext M} {A : AtomicForcing E}

/-- The quotient name carrier equipped with its induced membership relation. This constructs a
membership structure; proving that it satisfies ZFC and the generic truth theorem is still an
explicit forcing obligation. -/
noncomputable def membershipModel (I : GenericQuotientInterface E A) :
    ModelTheory.MembershipModel :=
  ⟨I.Extension, I.extensionMember⟩

end GenericQuotientInterface

end Papers.DixmierSpectra260926319v2.IterationData

end



