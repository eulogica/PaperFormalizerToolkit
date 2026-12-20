module

public import Papers.DixmierSpectra260926319v2.Helpers.MembershipModel
public import Papers.DixmierSpectra260926319v2.Helpers.ModelTheoryZF
public import Toolkit.Foundations.SetTheory.JechRank

/-!
# Model-relative forcing data

This module defines a set-sized forcing preorder, an internally coded name-closure predicate, and
external filters generic over internally coded dense sets. A first-order membership-language
formula realizes exactly the Lean-level name-closure predicate on any `MembershipModel`; this
semantic equivalence does not assume transitivity or external well-foundedness.

This is a partial foundation only. It does not prove that the closure witness exists for every
standard forcing name in a model of ZFC, or identify all such names with this predicate. A
conditional formula interpreter is defined below over supplied atomic forcing predicates, but no
model-derived forcing relation or actual name evaluation is constructed. There is no forcing truth
lemma, generic-extension or restriction construction, or countable-support iteration with Sacks
forcing computed in each intermediate model.

For an arbitrary possibly ill-founded membership model, an external recursive definition of
`τᴳ` by recursion on members of `τ` is not justified. A formula-level forcing recursion over
explicit atomic relations and a quotient target interface are now present, but the atomic relations
are not derived from the model and the quotient equivalence/congruence laws are interface fields.
The internal forcing definition, name-value quotient construction, and generic truth/adequacy proof
remain obligations.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.ForcingSemantics

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open FirstOrder.Language.BoundedFormula

universe u

/-- Interpret a bounded formula using only its `n` bounded-variable values in `xs`. -/
def realizesBounded {n : ℕ} (M : ModelTheory.MembershipModel)
    (φ : ModelTheory.MembershipLanguage.BoundedFormula Empty n)
    (xs : Fin n → M.Carrier) : Prop :=
  φ.Realize (fun e => nomatch e) xs

/-- A set-sized forcing preorder inside `M`. Conditions are the members of the internal set
`conditions`; `strengthens p q` is specified by a formula in the membership language. -/
structure InternalPreorder (M : ModelTheory.MembershipModel) where
  conditions : M.Carrier
  strengthensFormula : ModelTheory.MembershipLanguage.BoundedFormula Empty 2

namespace InternalPreorder

variable {M : ModelTheory.MembershipModel}

/-- An element of the model is a condition exactly when it belongs to the condition set. -/
def IsCondition (P : InternalPreorder M) (p : M.Carrier) : Prop :=
  M.mem p P.conditions

/-- The model internally satisfies the formula saying that `p` strengthens `q`. -/
def Strengthens (P : InternalPreorder M) (p q : M.Carrier) : Prop :=
  realizesBounded M P.strengthensFormula ![p, q]

/-- The interpreted condition and strengthening formulas form a preorder on conditions. -/
def IsPreorder (P : InternalPreorder M) : Prop :=
  (∀ p, P.IsCondition p → P.Strengthens p p) ∧
  (∀ p q r, P.IsCondition p → P.IsCondition q → P.IsCondition r →
    P.Strengthens p q → P.Strengthens q r → P.Strengthens p r)

end InternalPreorder

/-- An internal dense set is an element of `M` whose members are conditions and which contains
an extension of every condition. Membership in the dense set is interpreted by `M.mem`. -/
def InternalDense {M : ModelTheory.MembershipModel} (P : InternalPreorder M)
    (D : M.Carrier) : Prop :=
  (∀ q, M.mem q D → P.IsCondition q) ∧
  (∀ p, P.IsCondition p → ∃ q, P.IsCondition q ∧ P.Strengthens q p ∧ M.mem q D)

/-- The membership relation says that `s` is a singleton with sole member `a`. -/
def IsSingleton (M : ModelTheory.MembershipModel) (a s : M.Carrier) : Prop :=
  ∀ x, M.mem x s ↔ x = a

/-- The membership relation says that `u` is the unordered pair `{a,b}`. -/
def IsUnorderedPair (M : ModelTheory.MembershipModel) (a b u : M.Carrier) : Prop :=
  ∀ x, M.mem x u ↔ x = a ∨ x = b

/-- Kuratowski's ordered-pair code `{{a},{a,b}}`, stated only through the model's membership
relation. -/
def IsKuratowskiPair (M : ModelTheory.MembershipModel) (a b pair : M.Carrier) : Prop :=
  ∃ singleton unorderedPair, IsSingleton M a singleton ∧ IsUnorderedPair M a b unorderedPair ∧
    (∀ x, M.mem x pair ↔ x = singleton ∨ x = unorderedPair)

namespace NameFormula

open FirstOrder.Language

/-- Membership-language formulas over a specified type of free variables. -/
abbrev Formula (α : Type*) := ModelTheory.MembershipLanguage.Formula α

def singletonBody : Formula (Fin 2 ⊕ Fin 1) :=
  (ModelTheory.membershipSymbol.formula₂
      (Term.var (Sum.inr 0)) (Term.var (Sum.inl 1))).iff
    (Term.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)))

/-- Formula for the singleton relation, with free variables `(a,s)`. -/
noncomputable def singleton : Formula (Fin 2) :=
  FirstOrder.Language.Formula.iAlls (Fin 1) singletonBody

def unorderedPairBody : Formula (Fin 3 ⊕ Fin 1) :=
  (ModelTheory.membershipSymbol.formula₂
      (Term.var (Sum.inr 0)) (Term.var (Sum.inl 2))).iff
    (Term.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊔
      Term.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inl 1)))

/-- Formula for the unordered-pair relation, with free variables `(a,b,u)`. -/
noncomputable def unorderedPair : Formula (Fin 3) :=
  FirstOrder.Language.Formula.iAlls (Fin 1) unorderedPairBody

def singletonPairMap : Fin 2 → Fin 3 ⊕ Fin 2 :=
  Fin.cases (Sum.inl 0) (fun _ => Sum.inr 0)

def unorderedPairMap : Fin 3 → Fin 3 ⊕ Fin 2 :=
  Fin.cases (Sum.inl 0) (fun i => Fin.cases (Sum.inl 1) (fun _ => Sum.inr 1) i)

def pairMembersBody : Formula ((Fin 3 ⊕ Fin 2) ⊕ Fin 1) :=
  (ModelTheory.membershipSymbol.formula₂
      (Term.var (Sum.inr 0)) (Term.var (Sum.inl (Sum.inl 2)))).iff
    (Term.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inl (Sum.inr 0))) ⊔
      Term.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inl (Sum.inr 1))))

theorem pairMembers_realizes (M : ModelTheory.MembershipModel) (a b pair : M.Carrier)
    (i : Fin 2 → M.Carrier) :
    (FirstOrder.Language.Formula.iAlls (Fin 1) pairMembersBody).Realize
      (Sum.elim ![a, b, pair] i) ↔
      ∀ x, M.mem x pair ↔ x = i 0 ∨ x = i 1 := by
  simp [pairMembersBody]
  constructor
  · intro h x
    exact h (fun _ ↦ x)
  · intro h j
    exact h (j 0)

noncomputable def kuratowskiPairWitness : Formula (Fin 3 ⊕ Fin 2) :=
  FirstOrder.Language.Formula.relabel singletonPairMap singleton ⊓
    (FirstOrder.Language.Formula.relabel unorderedPairMap unorderedPair ⊓
    FirstOrder.Language.Formula.iAlls (Fin 1) pairMembersBody
    )

/-- Formula saying that the third parameter is Kuratowski's `{{a},{a,b}}` pair. -/
noncomputable def kuratowskiPair : Formula (Fin 3) :=
  FirstOrder.Language.Formula.iExs (Fin 2) kuratowskiPairWitness

abbrev NameContext := Fin 2 ⊕ Fin 1
abbrev NameStepContext := NameContext ⊕ Fin 2
abbrev NamePairContext := NameStepContext ⊕ Fin 2

theorem fin2_eta {α : Type*} (i : Fin 2 → α) : i = ![i 0, i 1] := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact Fin.elim0 j

def nameStepAssignment {M : ModelTheory.MembershipModel} (P τ : M.Carrier)
    (N : Fin 1 → M.Carrier) (σ pair : M.Carrier) : NameStepContext → M.Carrier :=
  Sum.elim (Sum.elim ![P, τ] N) ![σ, pair]

def namePairMap : Fin 3 → NamePairContext :=
  Fin.cases (Sum.inr 0) (fun i => Fin.cases (Sum.inr 1)
    (fun _ => Sum.inl (Sum.inr 1)) i)

noncomputable def namePairWitness : Formula NamePairContext :=
  FirstOrder.Language.Formula.relabel namePairMap kuratowskiPair ⊓
    (ModelTheory.membershipSymbol.formula₂
      (Term.var (Sum.inr 0)) (Term.var (Sum.inl (Sum.inl (Sum.inr 0)))) ⊓
    ModelTheory.membershipSymbol.formula₂
      (Term.var (Sum.inr 1)) (Term.var (Sum.inl (Sum.inl (Sum.inl 0)))))

def namePairAssignment {M : ModelTheory.MembershipModel} (P τ : M.Carrier)
    (N : Fin 1 → M.Carrier) (σ pair : M.Carrier) (values : Fin 2 → M.Carrier) :
    NamePairContext → M.Carrier :=
  Sum.elim (Sum.elim (Sum.elim ![P, τ] N) ![σ, pair]) values

noncomputable def nameStepBody : Formula NameStepContext :=
  (ModelTheory.membershipSymbol.formula₂
      (Term.var (Sum.inr 0)) (Term.var (Sum.inl (Sum.inr 0))) ⊓
    ModelTheory.membershipSymbol.formula₂
      (Term.var (Sum.inr 1)) (Term.var (Sum.inr 0))).imp
    (FirstOrder.Language.Formula.iExs (Fin 2) namePairWitness)

noncomputable def nameClosureBody : Formula NameContext :=
    ModelTheory.membershipSymbol.formula₂
      (Term.var (Sum.inl 1)) (Term.var (Sum.inr 0)) ⊓
    FirstOrder.Language.Formula.iAlls (Fin 2) nameStepBody

/-- First-order membership-language formula for the internal name-closure predicate. The free
variables are the condition set `P` and candidate name `τ`. -/
noncomputable def internalName : Formula (Fin 2) :=
  FirstOrder.Language.Formula.iExs (Fin 1) nameClosureBody

/-- Realization of the singleton formula agrees with the external definition above. -/
theorem singleton_realizes (M : ModelTheory.MembershipModel) (a s : M.Carrier) :
    singleton.Realize ![a, s] ↔ IsSingleton M a s := by
  simp [singleton, singletonBody, IsSingleton]
  constructor
  · intro h x
    exact h (fun _ ↦ x)
  · intro h i
    exact h (i 0)

/-- Realization of the unordered-pair formula agrees with the external definition above. -/
theorem unorderedPair_realizes (M : ModelTheory.MembershipModel) (a b pair : M.Carrier) :
    unorderedPair.Realize ![a, b, pair] ↔ IsUnorderedPair M a b pair := by
  simp [unorderedPair, unorderedPairBody, IsUnorderedPair]
  constructor
  · intro h x
    exact h (fun _ ↦ x)
  · intro h i
    exact h (i 0)

theorem singletonPair_relabel_realizes (M : ModelTheory.MembershipModel)
    (a b pair : M.Carrier) (i : Fin 2 → M.Carrier) :
    (FirstOrder.Language.Formula.relabel singletonPairMap singleton).Realize
      (Sum.elim ![a, b, pair] i) ↔ IsSingleton M a (i 0) := by
  rw [FirstOrder.Language.Formula.realize_relabel]
  have hassign : Sum.elim ![a, b, pair] i ∘ singletonPairMap = ![a, i 0] := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact Fin.elim0 j
  rw [hassign]
  exact singleton_realizes M a (i 0)

theorem unorderedPair_relabel_realizes (M : ModelTheory.MembershipModel)
    (a b pair : M.Carrier) (i : Fin 2 → M.Carrier) :
    (FirstOrder.Language.Formula.relabel unorderedPairMap unorderedPair).Realize
      (Sum.elim ![a, b, pair] i) ↔ IsUnorderedPair M a b (i 1) := by
  rw [FirstOrder.Language.Formula.realize_relabel]
  have hassign : Sum.elim ![a, b, pair] i ∘ unorderedPairMap = ![a, b, i 1] := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
  rw [hassign]
  exact unorderedPair_realizes M a b (i 1)

theorem kuratowskiPairWitness_realizes (M : ModelTheory.MembershipModel)
    (a b pair : M.Carrier) (i : Fin 2 → M.Carrier) :
    kuratowskiPairWitness.Realize (Sum.elim ![a, b, pair] i) ↔
      IsSingleton M a (i 0) ∧ IsUnorderedPair M a b (i 1) ∧
        ∀ x, M.mem x pair ↔ x = i 0 ∨ x = i 1 := by
  simp only [kuratowskiPairWitness, FirstOrder.Language.Formula.realize_inf,
    singletonPair_relabel_realizes, unorderedPair_relabel_realizes, pairMembers_realizes]

/-- Realization of the Kuratowski-pair formula agrees with its membership-theoretic definition. -/
theorem kuratowskiPair_realizes (M : ModelTheory.MembershipModel) (a b pair : M.Carrier) :
    kuratowskiPair.Realize ![a, b, pair] ↔ IsKuratowskiPair M a b pair := by
  rw [kuratowskiPair, FirstOrder.Language.Formula.realize_iExs]
  simp only [kuratowskiPairWitness_realizes]
  constructor
  · rintro ⟨i, hs, hu, hp⟩
    exact ⟨i 0, i 1, hs, hu, hp⟩
  · rintro ⟨s, u, hs, hu, hp⟩
    refine ⟨![s, u], ?_⟩
    simpa using And.intro hs (And.intro hu hp)

theorem namePairWitness_realizes (M : ModelTheory.MembershipModel)
    (P τ : M.Carrier) (N : Fin 1 → M.Carrier) (σ pair : M.Carrier)
    (values : Fin 2 → M.Carrier) :
    namePairWitness.Realize (namePairAssignment P τ N σ pair values) ↔
      IsKuratowskiPair M (values 0) (values 1) pair ∧
        M.mem (values 0) (N 0) ∧ M.mem (values 1) P := by
  have hmap :
      namePairAssignment P τ N σ pair values ∘ namePairMap =
        ![values 0, values 1, pair] := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
  simp only [namePairWitness, FirstOrder.Language.Formula.realize_inf,
    FirstOrder.Language.Formula.realize_relabel]
  rw [hmap, kuratowskiPair_realizes]
  simp [namePairAssignment]

theorem nameStepBody_realizes (M : ModelTheory.MembershipModel)
    (P τ : M.Carrier) (N : Fin 1 → M.Carrier) (σ pair : M.Carrier) :
    nameStepBody.Realize (nameStepAssignment P τ N σ pair) ↔
      (M.mem σ (N 0) ∧ M.mem pair σ) →
        ∃ subname condition, IsKuratowskiPair M subname condition pair ∧
          M.mem subname (N 0) ∧ M.mem condition P := by
  simp only [nameStepBody, FirstOrder.Language.Formula.realize_imp,
    FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_rel₂,
    FirstOrder.Language.Formula.realize_iExs, nameStepAssignment,
    ModelTheory.MembershipModel.relMap_membership]
  constructor
  · intro h hσ
    obtain ⟨values, hvalues⟩ := h hσ
    have hvalues' := (namePairWitness_realizes M P τ N σ pair values).mp hvalues
    exact ⟨values 0, values 1, hvalues'.1, hvalues'.2.1, hvalues'.2.2⟩
  · intro h hσ
    obtain ⟨subname, condition, hpair, hsubname, hcondition⟩ := h hσ
    refine ⟨![subname, condition], ?_⟩
    exact (namePairWitness_realizes M P τ N σ pair ![subname, condition]).mpr
      (by simpa using And.intro hpair (And.intro hsubname hcondition))

theorem nameClosureBody_realizes (M : ModelTheory.MembershipModel)
    (P τ : M.Carrier) (N : Fin 1 → M.Carrier) :
    nameClosureBody.Realize (Sum.elim ![P, τ] N) ↔
      M.mem τ (N 0) ∧
        ∀ σ pair, (M.mem σ (N 0) ∧ M.mem pair σ) →
          ∃ subname condition, IsKuratowskiPair M subname condition pair ∧
            M.mem subname (N 0) ∧ M.mem condition P := by
  simp only [nameClosureBody, FirstOrder.Language.Formula.realize_inf,
    FirstOrder.Language.Formula.realize_rel₂, FirstOrder.Language.Formula.realize_iAlls,
    FirstOrder.Language.Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    ModelTheory.MembershipModel.relMap_membership]
  constructor
  · rintro ⟨hτ, hsteps⟩
    refine ⟨hτ, ?_⟩
    intro σ pair hante
    have hstep : nameStepBody.Realize (nameStepAssignment P τ N σ pair) := by
      simpa [nameStepAssignment] using hsteps ![σ, pair]
    exact (nameStepBody_realizes M P τ N σ pair).mp hstep hante
  · rintro ⟨hτ, hsteps⟩
    constructor
    · exact hτ
    · intro i
      have hstep : nameStepBody.Realize (nameStepAssignment P τ N (i 0) (i 1)) :=
        (nameStepBody_realizes M P τ N (i 0) (i 1)).mpr fun hante =>
          hsteps (i 0) (i 1) (by simpa using hante)
      have hindex : i = ![i 0, i 1] := fin2_eta i
      change nameStepBody.Realize (Sum.elim (Sum.elim ![P, τ] N) i)
      rw [hindex]
      simpa [nameStepAssignment] using hstep

end NameFormula

/-- A closure predicate over carrier elements: a candidate belongs to a carrier element closed
under first coordinates of pair members, and each such pair's second coordinate belongs to the
internal condition set. Its quantifiers range over the model carrier, so it performs no external
recursion through membership. `NameFormula.realizes_internalName_iff` proves its equivalence with
the first-order formula above. -/
def IsInternalName {M : ModelTheory.MembershipModel} (P : InternalPreorder M)
    (τ : M.Carrier) : Prop :=
  ∃ nameClosure, M.mem τ nameClosure ∧
    ∀ σ, M.mem σ nameClosure → ∀ pair, M.mem pair σ →
      ∃ subname condition, IsKuratowskiPair M subname condition pair ∧
        M.mem subname nameClosure ∧ M.mem condition P.conditions

/-- Transitivity of a set in the interpreted membership relation. -/
def IsTransitiveMembershipSet (M : ModelTheory.MembershipModel) (x : M.Carrier) : Prop :=
  ∀ y, M.mem y x → ∀ z, M.mem z y → M.mem z x

/-- A semantic von Neumann ordinal: a transitive set of transitive sets linearly ordered by
membership. In a `ZFCModel`, the Foundation field supplies well-foundedness of this order. -/
def IsMembershipOrdinal (M : ModelTheory.MembershipModel) (α : M.Carrier) : Prop :=
  IsTransitiveMembershipSet M α ∧
    (∀ x, M.mem x α → IsTransitiveMembershipSet M x) ∧
    (∀ x, M.mem x α → ∀ y, M.mem y α →
      x = y ∨ M.mem x y ∨ M.mem y x)

/-- The Toolkit's source-shaped Jech rank predicate has the same ordinal interpretation as the
paper helper predicate used by the set-coded name graph. -/
theorem JechRankDefinable.ordinal_value_isMembershipOrdinal
    (Z : ModelTheory.ZFCModel.{u})
    (J : Toolkit.Foundations.SetTheory.JechRank.DefinableRank.{u})
    (x α : Z.1.Carrier) (hα : J.formula.Realize ![x, α]) :
    IsMembershipOrdinal Z.1 α := by
  simpa [IsMembershipOrdinal, IsTransitiveMembershipSet,
    Toolkit.Foundations.SetTheory.JechRank.IsVonNeumannOrdinal,
    Toolkit.Foundations.SetTheory.JechRank.IsTransitiveSet] using
      J.ordinal_value Z x α hα

namespace NameRankFormula

open FirstOrder.Language

abbrev Formula (α : Type*) := ModelTheory.MembershipLanguage.Formula α
abbrev Term (α : Type*) := ModelTheory.MembershipLanguage.Term α

def mem {α : Type*} (x y : Term α) : Formula α :=
  ModelTheory.membershipSymbol.formula₂ x y

def transitiveBody : Formula (Fin 1 ⊕ Fin 2) :=
  (mem (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊓
    mem (Term.var (Sum.inr 1)) (Term.var (Sum.inr 0))).imp
    (mem (Term.var (Sum.inr 1)) (Term.var (Sum.inl 0)))

/-- Formula saying that every member of the argument is transitive. -/
noncomputable def transitiveSet : Formula (Fin 1) :=
  Formula.iAlls (Fin 2) transitiveBody

noncomputable def ordinalTransitiveBody : Formula (Fin 1 ⊕ Fin 1) :=
  (mem (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0))).imp
    (transitiveSet.relabel (fun _ => Sum.inr (0 : Fin 1)))

def ordinalLinearBody : Formula (Fin 1 ⊕ Fin 2) :=
  (mem (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊓
    mem (Term.var (Sum.inr 1)) (Term.var (Sum.inl 0))).imp
    (Term.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) ⊔
      mem (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) ⊔
      mem (Term.var (Sum.inr 1)) (Term.var (Sum.inr 0)))

/-- First-order membership formula for the semantic ordinal predicate. -/
noncomputable def membershipOrdinal : Formula (Fin 1) :=
  transitiveSet ⊓ (Formula.iAlls (Fin 1) ordinalTransitiveBody ⊓
    Formula.iAlls (Fin 2) ordinalLinearBody)

theorem transitiveSet_realizes (M : ModelTheory.MembershipModel) (α : M.Carrier) :
    transitiveSet.Realize ![α] ↔ IsTransitiveMembershipSet M α := by
  simp only [transitiveSet, FirstOrder.Language.Formula.realize_iAlls, transitiveBody, FirstOrder.Language.Formula.realize_imp,
    FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_rel₂, mem,
    FirstOrder.Language.Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    ModelTheory.MembershipModel.relMap_membership]
  constructor
  · intro h y hy z hzy
    exact h ![y, z] (by simpa using And.intro hy hzy)
  · intro h i hi
    exact h (i 0) hi.1 (i 1) hi.2

theorem ordinalTransitiveBody_realizes (M : ModelTheory.MembershipModel)
    (α x : M.Carrier) :
    ordinalTransitiveBody.Realize (Sum.elim ![α] ![x]) ↔
      (M.mem x α → IsTransitiveMembershipSet M x) := by
  simp only [ordinalTransitiveBody, FirstOrder.Language.Formula.realize_imp, FirstOrder.Language.Formula.realize_rel₂,
    ModelTheory.MembershipModel.relMap_membership, FirstOrder.Language.Formula.realize_relabel,
    mem, FirstOrder.Language.Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  have hassign :
      Sum.elim ![α] ![x] ∘ (fun _ : Fin 1 => Sum.inr (0 : Fin 1)) = ![x] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact Fin.elim0 j
  rw [hassign, transitiveSet_realizes]
  simp

theorem ordinalLinearBody_realizes (M : ModelTheory.MembershipModel)
    (α x y : M.Carrier) :
    ordinalLinearBody.Realize (Sum.elim ![α] ![x, y]) ↔
      (M.mem x α → M.mem y α → x = y ∨ M.mem x y ∨ M.mem y x) := by
  simp [ordinalLinearBody, mem, FirstOrder.Language.Term.realize_var,
    ModelTheory.MembershipModel.relMap_membership, or_assoc]

theorem membershipOrdinal_realizes (M : ModelTheory.MembershipModel) (α : M.Carrier) :
    membershipOrdinal.Realize ![α] ↔ IsMembershipOrdinal M α := by
  simp only [membershipOrdinal, FirstOrder.Language.Formula.realize_inf, transitiveSet_realizes,
    FirstOrder.Language.Formula.realize_iAlls]
  constructor
  · rintro ⟨htrans, ⟨htransMembers, hlinear⟩⟩
    refine ⟨htrans, ?_, ?_⟩
    · intro x hx
      exact (ordinalTransitiveBody_realizes M α x).mp (htransMembers ![x]) hx
    · intro x hx y hy
      exact (ordinalLinearBody_realizes M α x y).mp (hlinear ![x, y]) hx hy
  · rintro ⟨htrans, htransMembers, hlinear⟩
    refine ⟨htrans, ⟨?_, ?_⟩⟩
    · intro i
      have hindex : i = ![i 0] := by
        funext j
        cases j using Fin.cases with
        | zero => rfl
        | succ k => exact Fin.elim0 k
      rw [hindex]
      exact (ordinalTransitiveBody_realizes M α (i 0)).mpr
        (fun hx => htransMembers (i 0) hx)
    · intro i
      have hindex : i = ![i 0, i 1] := NameFormula.fin2_eta i
      rw [hindex]
      exact (ordinalLinearBody_realizes M α (i 0) (i 1)).mpr
        (fun hx hy => hlinear (i 0) hx (i 1) hy)
/-- Move the finite free-variable context of a formula into the bounded-variable context used by
ZFC's separation and replacement schemes. -/
def asBounded {n : ℕ} (φ : Formula (Fin n)) :
    ModelTheory.MembershipLanguage.BoundedFormula Empty n :=
  FirstOrder.Language.BoundedFormula.relabel Sum.inr φ

theorem realize_asBounded {n : ℕ} (φ : Formula (Fin n))
    (M : ModelTheory.MembershipModel) (xs : Fin n → M.Carrier) :
    (asBounded φ).Realize (fun e => nomatch e) xs ↔ φ.Realize xs := by
  simpa [asBounded] using
    (FirstOrder.Language.Formula.realize_relabel_sumInr (φ := φ)
      (v := fun e : Empty => nomatch e) (x := xs))

/-- The ordinal formula on a bounded singleton assignment realizes the semantic predicate. -/
theorem zfcModel_ordinalAtSnoc (Z : ModelTheory.ZFCModel) (x : Z.1.Carrier) :
    Z.1.realizesBounded (asBounded membershipOrdinal) (Fin.snoc Fin.elim0 x) ↔
      IsMembershipOrdinal Z.1 x := by
  change (asBounded membershipOrdinal).Realize (fun e => nomatch e)
    (Fin.snoc Fin.elim0 x) ↔ IsMembershipOrdinal Z.1 x
  rw [realize_asBounded]
  have hindex : Fin.snoc (Fin.elim0 : Fin 0 → Z.1.Carrier) x = ![x] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact Fin.elim0 j
  rw [hindex, membershipOrdinal_realizes]

/-- Separation in `ZFCModel` forms the set of elements of `a` that satisfy the ordinal formula. -/
theorem zfcModel_separateOrdinalMembers (Z : ModelTheory.ZFCModel) (a : Z.1.Carrier) :
    ∃ b, ∀ x, Z.1.mem x b ↔ Z.1.mem x a ∧ IsMembershipOrdinal Z.1 x := by
  obtain ⟨b, hb⟩ := Z.2.separation (φ := asBounded membershipOrdinal)
    (params := Fin.elim0) a
  refine ⟨b, ?_⟩
  intro x
  rw [hb x, zfcModel_ordinalAtSnoc Z x]

def hasRankPairMap : Fin 3 → Fin 3 ⊕ Fin 1 :=
  ![Sum.inl (1 : Fin 3), Sum.inl 2, Sum.inr (0 : Fin 1)]

/-- Formula for one rank-graph entry, with free variables `(rankGraph, name, rank)` and an
existentially quantified entry. -/
noncomputable def hasRankBody : Formula (Fin 3 ⊕ Fin 1) :=
  mem (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊓
    NameFormula.kuratowskiPair.relabel hasRankPairMap

/-- First-order formula saying that the rank graph assigns `rank` to `name`. -/
noncomputable def hasRank : Formula (Fin 3) :=
  Formula.iExs (Fin 1) hasRankBody
end NameRankFormula
/-- An ordered-pair entry in an internally coded rank graph assigns `rank` to `name`. -/
def HasInternalNameRank (M : ModelTheory.MembershipModel)
    (rankGraph name rank : M.Carrier) : Prop :=
  ∃ entry, M.mem entry rankGraph ∧ IsKuratowskiPair M name rank entry

theorem NameRankFormula.hasRankBody_realizes (M : ModelTheory.MembershipModel)
    (rankGraph name rank entry : M.Carrier) :
    NameRankFormula.hasRankBody.Realize (Sum.elim ![rankGraph, name, rank] ![entry]) ↔
      M.mem entry rankGraph ∧ IsKuratowskiPair M name rank entry := by
  simp only [NameRankFormula.hasRankBody, FirstOrder.Language.Formula.realize_inf,
    NameRankFormula.mem, FirstOrder.Language.Formula.realize_rel₂,
    FirstOrder.Language.Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    ModelTheory.MembershipModel.relMap_membership, FirstOrder.Language.Formula.realize_relabel]
  have hmap : Sum.elim ![rankGraph, name, rank] ![entry] ∘
      NameRankFormula.hasRankPairMap = ![name, rank, entry] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k =>
        cases k using Fin.cases with
        | zero => rfl
        | succ l => exact Fin.elim0 l
  rw [hmap, NameFormula.kuratowskiPair_realizes]
  simp

/-- The formula-level rank lookup relation realizes its membership-theoretic graph predicate. -/
theorem NameRankFormula.hasRank_realizes (M : ModelTheory.MembershipModel)
    (rankGraph name rank : M.Carrier) :
    NameRankFormula.hasRank.Realize ![rankGraph, name, rank] ↔
      HasInternalNameRank M rankGraph name rank := by
  simp only [NameRankFormula.hasRank, FirstOrder.Language.Formula.realize_iExs,
    HasInternalNameRank]
  constructor
  · rintro ⟨i, hi⟩
    have hindex : i = ![i 0] := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ k => exact Fin.elim0 k
    rw [hindex] at hi
    exact ⟨i 0, (NameRankFormula.hasRankBody_realizes M rankGraph name rank (i 0)).mp hi⟩
  · rintro ⟨entry, hentry⟩
    exact ⟨![entry],
      (NameRankFormula.hasRankBody_realizes M rankGraph name rank entry).mpr hentry⟩
namespace NameRankFormula

def graphEntryPairMap : Fin 3 → (Fin 2 ⊕ Fin 1) ⊕ Fin 2 :=
  ![Sum.inr (0 : Fin 2), Sum.inr 1, Sum.inl (Sum.inr (0 : Fin 1))]

def graphEntryOrdinalMap : Fin 1 → (Fin 2 ⊕ Fin 1) ⊕ Fin 2 :=
  fun _ => Sum.inr (1 : Fin 2)

/-- Witness that one rank-graph entry codes a name and an ordinal rank in the domain. -/
noncomputable def graphEntryWitness : Formula ((Fin 2 ⊕ Fin 1) ⊕ Fin 2) :=
  mem (Term.var (Sum.inr (0 : Fin 2))) (Term.var (Sum.inl (Sum.inl (0 : Fin 2)))) ⊓
    (NameFormula.kuratowskiPair.relabel graphEntryPairMap ⊓
      membershipOrdinal.relabel graphEntryOrdinalMap)

/-- Every entry of a rank graph decodes as a name-ordinal pair from the domain. -/
noncomputable def graphEntryBody : Formula (Fin 2 ⊕ Fin 1) :=
  (mem (Term.var (Sum.inr (0 : Fin 1))) (Term.var (Sum.inl (1 : Fin 2)))).imp
    (Formula.iExs (Fin 2) graphEntryWitness)

noncomputable def allGraphEntries : Formula (Fin 2) :=
  Formula.iAlls (Fin 1) graphEntryBody

def uniqueNameRankMap : Fin 3 → (Fin 2 ⊕ Fin 1) ⊕ Fin 1 :=
  ![Sum.inl (Sum.inl (1 : Fin 2)), Sum.inl (Sum.inr (0 : Fin 1)),
    Sum.inr (0 : Fin 1)]

/-- Each member of the name domain has a unique value under the rank graph. -/
noncomputable def uniqueNameRankBody : Formula (Fin 2 ⊕ Fin 1) :=
  (mem (Term.var (Sum.inr (0 : Fin 1))) (Term.var (Sum.inl (0 : Fin 2)))).imp
    ((hasRank.relabel uniqueNameRankMap).iExsUnique (Fin 1))

noncomputable def allNameRanks : Formula (Fin 2) :=
  Formula.iAlls (Fin 1) uniqueNameRankBody

/-- First-order formula for the set-coded ordinal rank graph over a name domain. -/
noncomputable def internalNameRankGraph : Formula (Fin 2) :=
  allGraphEntries ⊓ allNameRanks

theorem graphEntryWitness_realizes (M : ModelTheory.MembershipModel)
    (domain graph entry name rank : M.Carrier) :
    graphEntryWitness.Realize
        (Sum.elim (Sum.elim ![domain, graph] ![entry]) ![name, rank]) ↔
      M.mem name domain ∧ IsKuratowskiPair M name rank entry ∧
        IsMembershipOrdinal M rank := by
  let v : ((Fin 2 ⊕ Fin 1) ⊕ Fin 2) → M.Carrier :=
    Sum.elim (Sum.elim ![domain, graph] ![entry]) ![name, rank]
  have hmem :
      (mem (Term.var (Sum.inr (0 : Fin 2)))
        (Term.var (Sum.inl (Sum.inl (0 : Fin 2))))).Realize v ↔
        M.mem name domain := by
    change M.mem (v (Sum.inr 0)) (v (Sum.inl (Sum.inl 0))) ↔ _
    have hname : v (Sum.inr (0 : Fin 2)) = name := by simp [v]
    have hdomain : v (Sum.inl (Sum.inl (0 : Fin 2))) = domain := by simp [v]
    rw [hname, hdomain]
  have hpair :
      (NameFormula.kuratowskiPair.relabel graphEntryPairMap).Realize v ↔
        IsKuratowskiPair M name rank entry := by
    rw [FirstOrder.Language.Formula.realize_relabel]
    have hmap : v ∘ graphEntryPairMap = ![name, rank, entry] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ k =>
          cases k using Fin.cases with
          | zero => rfl
          | succ l => exact Fin.elim0 l
    rw [hmap, NameFormula.kuratowskiPair_realizes]
  have hord :
      (membershipOrdinal.relabel graphEntryOrdinalMap).Realize v ↔
        IsMembershipOrdinal M rank := by
    rw [FirstOrder.Language.Formula.realize_relabel]
    have hmap : v ∘ graphEntryOrdinalMap = ![rank] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact Fin.elim0 j
    rw [hmap, membershipOrdinal_realizes]
  simp only [graphEntryWitness, FirstOrder.Language.Formula.realize_inf]
  rw [hmem, hpair, hord]

theorem graphEntryBody_realizes (M : ModelTheory.MembershipModel)
    (domain graph entry : M.Carrier) :
    graphEntryBody.Realize (Sum.elim ![domain, graph] ![entry]) ↔
      (M.mem entry graph →
        ∃ name rank, M.mem name domain ∧ IsKuratowskiPair M name rank entry ∧
          IsMembershipOrdinal M rank) := by
  simp only [graphEntryBody, FirstOrder.Language.Formula.realize_imp,
    FirstOrder.Language.Formula.realize_iExs, mem,
    FirstOrder.Language.Formula.realize_rel₂, FirstOrder.Language.Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, ModelTheory.MembershipModel.relMap_membership]
  constructor
  · intro h hentry
    obtain ⟨i, hi⟩ := h hentry
    have hindex : i = ![i 0, i 1] := NameFormula.fin2_eta i
    rw [hindex] at hi
    exact ⟨i 0, i 1, (graphEntryWitness_realizes M domain graph entry (i 0) (i 1)).mp hi⟩
  · intro h hentry
    obtain ⟨name, rank, hname, hpair, hord⟩ := h hentry
    exact ⟨![name, rank],
      (graphEntryWitness_realizes M domain graph entry name rank).mpr
        ⟨hname, hpair, hord⟩⟩

theorem allGraphEntries_realizes (M : ModelTheory.MembershipModel)
    (domain graph : M.Carrier) :
    allGraphEntries.Realize ![domain, graph] ↔
      ∀ entry, M.mem entry graph →
        ∃ name rank, M.mem name domain ∧ IsKuratowskiPair M name rank entry ∧
          IsMembershipOrdinal M rank := by
  simp only [allGraphEntries, FirstOrder.Language.Formula.realize_iAlls]
  constructor
  · intro h entry hentry
    exact (graphEntryBody_realizes M domain graph entry).mp (h ![entry]) hentry
  · intro h i
    have hindex : i = ![i 0] := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ k => exact Fin.elim0 k
    rw [hindex]
    exact (graphEntryBody_realizes M domain graph (i 0)).mpr (h (i 0))

/-- The first-order uniqueness clause for a rank graph realizes unique rank assignment. -/
theorem uniqueNameRankBody_realizes (M : ModelTheory.MembershipModel)
    (domain graph name : M.Carrier) :
    uniqueNameRankBody.Realize (Sum.elim ![domain, graph] ![name]) ↔
      (M.mem name domain → ∃! rank, HasInternalNameRank M graph name rank) := by
  simp only [uniqueNameRankBody, FirstOrder.Language.Formula.realize_imp, mem,
    FirstOrder.Language.Formula.realize_rel₂, FirstOrder.Language.Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, ModelTheory.MembershipModel.relMap_membership,
    FirstOrder.Language.Formula.realize_iExsUnique,
    FirstOrder.Language.Formula.realize_relabel]
  have hmap (i : Fin 1 → M.Carrier) :
      Sum.elim (Sum.elim ![domain, graph] ![name]) i ∘ uniqueNameRankMap =
        ![graph, name, i 0] := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k =>
        cases k using Fin.cases with
        | zero => rfl
        | succ l => exact Fin.elim0 l
  constructor
  · intro h hname
    have hname' : M.mem name domain := by simpa using hname
    obtain ⟨i, hi, huniq⟩ := h hname'
    have hrank : HasInternalNameRank M graph name (i 0) := by
      rw [hmap i] at hi
      exact (hasRank_realizes M graph name (i 0)).mp hi
    refine ⟨i 0, hrank, ?_⟩
    intro rank hrank
    have hrank' : hasRank.Realize ![graph, name, rank] :=
      (hasRank_realizes M graph name rank).mpr hrank
    have hpred : Formula.Realize hasRank
        (Sum.elim (Sum.elim ![domain, graph] ![name]) (fun _ => rank) ∘
          uniqueNameRankMap) := by
      rw [hmap (fun _ => rank)]
      exact hrank'
    have hfun := huniq (fun _ => rank) hpred
    have hcoord : rank = i 0 := by
      simpa using congrArg (fun f : Fin 1 → M.Carrier => f 0) hfun
    exact hcoord
  · intro h hname
    have hname' : M.mem name domain := by simpa using hname
    obtain ⟨rank, hrank, hrankuniq⟩ := h hname'
    refine ⟨fun _ => rank, ?_, ?_⟩
    · have hpred : Formula.Realize hasRank
          (Sum.elim (Sum.elim ![domain, graph] ![name]) (fun _ => rank) ∘
            uniqueNameRankMap) := by
        rw [hmap (fun _ => rank)]
        exact (hasRank_realizes M graph name rank).mpr hrank
      exact hpred
    · intro i hi
      have hrank' : HasInternalNameRank M graph name (i 0) := by
        rw [hmap i] at hi
        exact (hasRank_realizes M graph name (i 0)).mp hi
      have heq := hrankuniq (i 0) hrank'
      funext j
      cases j using Fin.cases with
      | zero => simpa using heq
      | succ k => exact Fin.elim0 k
/-- Every name in the domain has a unique rank exactly when its universal formula holds. -/
theorem allNameRanks_realizes (M : ModelTheory.MembershipModel)
    (domain graph : M.Carrier) :
    allNameRanks.Realize ![domain, graph] ↔
      ∀ name, M.mem name domain → ∃! rank, HasInternalNameRank M graph name rank := by
  simp only [allNameRanks, FirstOrder.Language.Formula.realize_iAlls]
  constructor
  · intro h name hname
    exact (uniqueNameRankBody_realizes M domain graph name).mp (h ![name]) hname
  · intro h i
    have hindex : i = ![i 0] := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ k => exact Fin.elim0 k
    rw [hindex]
    exact (uniqueNameRankBody_realizes M domain graph (i 0)).mpr (h (i 0))
end NameRankFormula
/-- A set-coded graph assigning exactly one internal ordinal to each element of `nameDomain`.
Every graph entry is a Kuratowski pair whose first coordinate is in the domain and whose second
coordinate satisfies the membership-theoretic ordinal predicate. -/
def IsInternalNameRankGraph (M : ModelTheory.MembershipModel)
    (nameDomain rankGraph : M.Carrier) : Prop :=
  (∀ entry, M.mem entry rankGraph →
    ∃ name rank, M.mem name nameDomain ∧ IsKuratowskiPair M name rank entry ∧
      IsMembershipOrdinal M rank) ∧
  (∀ name, M.mem name nameDomain →
    ∃! rank, HasInternalNameRank M rankGraph name rank)

/-- The formula for an internal rank graph realizes its semantic set-coded graph predicate. -/
theorem NameRankFormula.internalNameRankGraph_realizes
    (M : ModelTheory.MembershipModel) (nameDomain rankGraph : M.Carrier) :
    NameRankFormula.internalNameRankGraph.Realize ![nameDomain, rankGraph] ↔
      IsInternalNameRankGraph M nameDomain rankGraph := by
  simp only [NameRankFormula.internalNameRankGraph,
    FirstOrder.Language.Formula.realize_inf]
  rw [NameRankFormula.allGraphEntries_realizes,
    NameRankFormula.allNameRanks_realizes]
  rfl
namespace NameRankFormula

/-- Slot assignments for coding one rank-decreasing name step. Free variables are
`(conditions, domain, rankGraph, sigma, pair)`; four bound variables code
`(subname, condition, subrank, sigmaRank)`. -/
def rankStepPairMap : Fin 3 → Fin 5 ⊕ Fin 4 :=
  ![Sum.inr (0 : Fin 4), Sum.inr 1, Sum.inl 4]

def rankStepSubrankMap : Fin 3 → Fin 5 ⊕ Fin 4 :=
  ![Sum.inl 2, Sum.inr (0 : Fin 4), Sum.inr 2]

def rankStepParentRankMap : Fin 3 → Fin 5 ⊕ Fin 4 :=
  ![Sum.inl 2, Sum.inl 3, Sum.inr 3]

/-- Formula for witnesses that a pair member of `sigma` codes a domain subname with a
condition, and that the subname's graph rank is a member of `sigma`'s graph rank. -/
noncomputable def rankStepWitness : Formula (Fin 5 ⊕ Fin 4) :=
  (NameFormula.kuratowskiPair.relabel rankStepPairMap ⊓
    (mem (Term.var (Sum.inr (0 : Fin 4))) (Term.var (Sum.inl 1)) ⊓
      (mem (Term.var (Sum.inr 1)) (Term.var (Sum.inl 0)) ⊓
        ((hasRank.relabel rankStepSubrankMap) ⊓
          ((hasRank.relabel rankStepParentRankMap) ⊓
            mem (Term.var (Sum.inr 2)) (Term.var (Sum.inr 3)))))))

/-- One-step rank-decrease clause, conditional on `pair ∈ sigma`. -/
noncomputable def rankStepBody : Formula (Fin 5) :=
  (mem (Term.var (4 : Fin 5)) (Term.var (3 : Fin 5))).imp
    (Formula.iExs (Fin 4) rankStepWitness)

theorem fin4_eta {α : Type*} (i : Fin 4 → α) : i = ![i 0, i 1, i 2, i 3] := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j

theorem rankStepWitness_realizes (M : ModelTheory.MembershipModel)
    (conditions domain graph sigma pair : M.Carrier) (values : Fin 4 → M.Carrier) :
    rankStepWitness.Realize (Sum.elim ![conditions, domain, graph, sigma, pair] values) ↔
      IsKuratowskiPair M (values 0) (values 1) pair ∧
      M.mem (values 0) domain ∧ M.mem (values 1) conditions ∧
      HasInternalNameRank M graph (values 0) (values 2) ∧
      HasInternalNameRank M graph sigma (values 3) ∧ M.mem (values 2) (values 3) := by
  let v : (Fin 5 ⊕ Fin 4) → M.Carrier :=
    Sum.elim ![conditions, domain, graph, sigma, pair] values
  have hpair : (NameFormula.kuratowskiPair.relabel rankStepPairMap).Realize v ↔
      IsKuratowskiPair M (values 0) (values 1) pair := by
    rw [FirstOrder.Language.Formula.realize_relabel]
    have hmap : v ∘ rankStepPairMap = ![values 0, values 1, pair] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
          cases j using Fin.cases with
          | zero => rfl
          | succ k => exact Fin.elim0 k
    rw [hmap, NameFormula.kuratowskiPair_realizes]
  have hsubname : (mem (Term.var (Sum.inr (0 : Fin 4)))
      (Term.var (Sum.inl (1 : Fin 5)))).Realize v ↔ M.mem (values 0) domain := by
    change M.mem (v (Sum.inr 0)) (v (Sum.inl 1)) ↔ _
    have hv : v (Sum.inr (0 : Fin 4)) = values 0 := by simp [v]
    have hd : v (Sum.inl (1 : Fin 5)) = domain := by simp [v]
    rw [hv, hd]
  have hcondition : (mem (Term.var (Sum.inr (1 : Fin 4)))
      (Term.var (Sum.inl (0 : Fin 5)))).Realize v ↔ M.mem (values 1) conditions := by
    change M.mem (v (Sum.inr 1)) (v (Sum.inl 0)) ↔ _
    have hv : v (Sum.inr (1 : Fin 4)) = values 1 := by simp [v]
    have hc : v (Sum.inl (0 : Fin 5)) = conditions := by simp [v]
    rw [hv, hc]
  have hsubrank : (hasRank.relabel rankStepSubrankMap).Realize v ↔
      HasInternalNameRank M graph (values 0) (values 2) := by
    rw [FirstOrder.Language.Formula.realize_relabel]
    have hmap : v ∘ rankStepSubrankMap = ![graph, values 0, values 2] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
          cases j using Fin.cases with
          | zero => rfl
          | succ k => exact Fin.elim0 k
    rw [hmap, hasRank_realizes]
  have hparentRank : (hasRank.relabel rankStepParentRankMap).Realize v ↔
      HasInternalNameRank M graph sigma (values 3) := by
    rw [FirstOrder.Language.Formula.realize_relabel]
    have hmap : v ∘ rankStepParentRankMap = ![graph, sigma, values 3] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
          cases j using Fin.cases with
          | zero => rfl
          | succ k => exact Fin.elim0 k
    rw [hmap, hasRank_realizes]
  have hdecrease : (mem (Term.var (Sum.inr (2 : Fin 4)))
      (Term.var (Sum.inr 3))).Realize v ↔ M.mem (values 2) (values 3) := by
    change M.mem (v (Sum.inr 2)) (v (Sum.inr 3)) ↔ _
    have hv₂ : v (Sum.inr (2 : Fin 4)) = values 2 := by simp [v]
    have hv₃ : v (Sum.inr (3 : Fin 4)) = values 3 := by simp [v]
    rw [hv₂, hv₃]
  simp only [rankStepWitness, FirstOrder.Language.Formula.realize_inf]
  rw [hpair, hsubname, hcondition, hsubrank, hparentRank, hdecrease]

theorem rankStepBody_realizes (M : ModelTheory.MembershipModel)
    (conditions domain graph sigma pair : M.Carrier) :
    rankStepBody.Realize ![conditions, domain, graph, sigma, pair] ↔
      (M.mem pair sigma →
        ∃ subname condition subrank sigmaRank,
          IsKuratowskiPair M subname condition pair ∧
          M.mem subname domain ∧ M.mem condition conditions ∧
          HasInternalNameRank M graph subname subrank ∧
          HasInternalNameRank M graph sigma sigmaRank ∧ M.mem subrank sigmaRank) := by
  simp only [rankStepBody, FirstOrder.Language.Formula.realize_imp, mem,
    FirstOrder.Language.Formula.realize_rel₂, FirstOrder.Language.Term.realize_var,
    Sum.elim_inl, ModelTheory.MembershipModel.relMap_membership,
    FirstOrder.Language.Formula.realize_iExs]
  constructor
  · intro h hpair
    have hpair' : M.mem pair sigma := by simpa using hpair
    obtain ⟨values, hv⟩ := h hpair'
    have hvalues : values = ![values 0, values 1, values 2, values 3] := fin4_eta values
    rw [hvalues] at hv
    exact ⟨values 0, values 1, values 2, values 3,
      (rankStepWitness_realizes M conditions domain graph sigma pair
        ![values 0, values 1, values 2, values 3]).mp hv⟩
  · intro h hpair
    have hpair' : M.mem pair sigma := by simpa using hpair
    obtain ⟨subname, condition, subrank, sigmaRank, hcode, hsubname, hcondition,
      hsubrank, hsigmaRank, hdecrease⟩ := h hpair'
    refine ⟨![subname, condition, subrank, sigmaRank], ?_⟩
    exact (rankStepWitness_realizes M conditions domain graph sigma pair
      ![subname, condition, subrank, sigmaRank]).mpr
        ⟨hcode, hsubname, hcondition, hsubrank, hsigmaRank, hdecrease⟩

end NameRankFormula
/-- A rank-coded internal forcing name. The witnesses are all carrier elements: `nameDomain`
contains the name and every subname, `rankGraph` codes an ordinal rank for each domain element,
and ranks strictly decrease when passing to the first coordinate of any coded pair member. Thus
the predicate is interpreted in the membership structure and uses no external recursion. -/
def IsRankCodedInternalName {M : ModelTheory.MembershipModel}
    (P : InternalPreorder M) (τ : M.Carrier) : Prop :=
  ∃ nameDomain rankGraph,
    M.mem τ nameDomain ∧ IsInternalNameRankGraph M nameDomain rankGraph ∧
    ∀ σ, M.mem σ nameDomain → ∀ pair, M.mem pair σ →
      ∃ subname condition,
        IsKuratowskiPair M subname condition pair ∧
        M.mem subname nameDomain ∧ M.mem condition P.conditions ∧
        ∃ subrank σrank,
          HasInternalNameRank M rankGraph subname subrank ∧
          HasInternalNameRank M rankGraph σ σrank ∧ M.mem subrank σrank

namespace NameRankFormula

def rankStepsPairMap : Fin 5 → Fin 3 ⊕ Fin 2 :=
  ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1]

/-- For a domain element, every pair member satisfies the rank-decrease witness clause. -/
noncomputable def rankStepsBody : Formula (Fin 3 ⊕ Fin 2) :=
  (mem (Term.var (Sum.inr (0 : Fin 2))) (Term.var (Sum.inl 1))).imp
    (rankStepBody.relabel rankStepsPairMap)

noncomputable def allRankSteps : Formula (Fin 3) :=
  Formula.iAlls (Fin 2) rankStepsBody

def rankCodedGraphMap : Fin 2 → Fin 2 ⊕ Fin 2 :=
  ![Sum.inr (0 : Fin 2), Sum.inr 1]

def rankCodedStepsMap : Fin 3 → Fin 2 ⊕ Fin 2 :=
  ![Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 1]

/-- Witness formula for the set of names and their ordinal ranks, together with rank decrease
along every coded pair member. -/
noncomputable def rankCodedWitness : Formula (Fin 2 ⊕ Fin 2) :=
  mem (Term.var (Sum.inl (1 : Fin 2))) (Term.var (Sum.inr (0 : Fin 2))) ⊓
    ((internalNameRankGraph.relabel rankCodedGraphMap) ⊓
      (allRankSteps.relabel rankCodedStepsMap))

/-- First-order membership-language formula for the full rank-coded-name predicate. -/
noncomputable def rankCodedName : Formula (Fin 2) :=
  Formula.iExs (Fin 2) rankCodedWitness

theorem rankStepsBody_realizes (M : ModelTheory.MembershipModel)
    (conditions domain graph : M.Carrier) (values : Fin 2 → M.Carrier) :
    rankStepsBody.Realize (Sum.elim ![conditions, domain, graph] values) ↔
      (M.mem (values 0) domain → M.mem (values 1) (values 0) →
        ∃ subname condition subrank sigmaRank,
          IsKuratowskiPair M subname condition (values 1) ∧
          M.mem subname domain ∧ M.mem condition conditions ∧
          HasInternalNameRank M graph subname subrank ∧
          HasInternalNameRank M graph (values 0) sigmaRank ∧
          M.mem subrank sigmaRank) := by
  simp only [rankStepsBody, FirstOrder.Language.Formula.realize_imp, mem,
    FirstOrder.Language.Formula.realize_rel₂, FirstOrder.Language.Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, ModelTheory.MembershipModel.relMap_membership,
    FirstOrder.Language.Formula.realize_relabel]
  have hmap : Sum.elim ![conditions, domain, graph] values ∘ rankStepsPairMap =
      ![conditions, domain, graph, values 0, values 1] := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j =>
          cases j using Fin.cases with
          | zero => rfl
          | succ j =>
            cases j using Fin.cases with
            | zero => rfl
            | succ k => exact Fin.elim0 k
  rw [hmap, rankStepBody_realizes]
  constructor
  · intro h hdomain hpair
    have hdomain' : M.mem (values 0) domain := by simpa using hdomain
    have hpair' : M.mem (values 1) (values 0) := by simpa using hpair
    exact h hdomain' hpair'
  · intro h hdomain hpair
    have hdomain' : M.mem (values 0) domain := by simpa using hdomain
    have hpair' : M.mem (values 1) (values 0) := by simpa using hpair
    exact h hdomain' hpair'

theorem allRankSteps_realizes (M : ModelTheory.MembershipModel)
    (conditions domain graph : M.Carrier) :
    allRankSteps.Realize ![conditions, domain, graph] ↔
      ∀ sigma, M.mem sigma domain → ∀ pair, M.mem pair sigma →
        ∃ subname condition subrank sigmaRank,
          IsKuratowskiPair M subname condition pair ∧
          M.mem subname domain ∧ M.mem condition conditions ∧
          HasInternalNameRank M graph subname subrank ∧
          HasInternalNameRank M graph sigma sigmaRank ∧ M.mem subrank sigmaRank := by
  simp only [allRankSteps, FirstOrder.Language.Formula.realize_iAlls]
  constructor
  · intro h sigma hσ pair hpair
    have hbody :=
      (rankStepsBody_realizes M conditions domain graph ![sigma, pair]).mp
        (h ![sigma, pair])
    exact hbody (by simpa using hσ) (by simpa using hpair)
  · intro h i
    have hindex : i = ![i 0, i 1] := NameFormula.fin2_eta i
    rw [hindex]
    exact (rankStepsBody_realizes M conditions domain graph ![i 0, i 1]).mpr
      (fun hσ hpair => h (i 0) (by simpa using hσ) (i 1) (by simpa using hpair))

theorem rankCodedWitness_realizes (M : ModelTheory.MembershipModel)
    (conditions tau : M.Carrier) (values : Fin 2 → M.Carrier) :
    rankCodedWitness.Realize (Sum.elim ![conditions, tau] values) ↔
      M.mem tau (values 0) ∧ IsInternalNameRankGraph M (values 0) (values 1) ∧
        (∀ sigma, M.mem sigma (values 0) → ∀ pair, M.mem pair sigma →
          ∃ subname condition subrank sigmaRank,
            IsKuratowskiPair M subname condition pair ∧
            M.mem subname (values 0) ∧ M.mem condition conditions ∧
            HasInternalNameRank M (values 1) subname subrank ∧
            HasInternalNameRank M (values 1) sigma sigmaRank ∧
            M.mem subrank sigmaRank) := by
  let v : (Fin 2 ⊕ Fin 2) → M.Carrier := Sum.elim ![conditions, tau] values
  have hmem : (mem (Term.var (Sum.inl (1 : Fin 2)))
      (Term.var (Sum.inr (0 : Fin 2)))).Realize v ↔
      M.mem tau (values 0) := by
    change M.mem (v (Sum.inl 1)) (v (Sum.inr 0)) ↔ _
    have htau : v (Sum.inl (1 : Fin 2)) = tau := by simp [v]
    have hdomain : v (Sum.inr (0 : Fin 2)) = values 0 := by simp [v]
    rw [htau, hdomain]
  have hgraph : (internalNameRankGraph.relabel rankCodedGraphMap).Realize v ↔
      IsInternalNameRankGraph M (values 0) (values 1) := by
    rw [FirstOrder.Language.Formula.realize_relabel]
    have hmap : v ∘ rankCodedGraphMap = ![values 0, values 1] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
    rw [hmap, internalNameRankGraph_realizes]
  have hsteps : (allRankSteps.relabel rankCodedStepsMap).Realize v ↔
      ∀ sigma, M.mem sigma (values 0) → ∀ pair, M.mem pair sigma →
        ∃ subname condition subrank sigmaRank,
          IsKuratowskiPair M subname condition pair ∧
          M.mem subname (values 0) ∧ M.mem condition conditions ∧
          HasInternalNameRank M (values 1) subname subrank ∧
          HasInternalNameRank M (values 1) sigma sigmaRank ∧
          M.mem subrank sigmaRank := by
    rw [FirstOrder.Language.Formula.realize_relabel]
    have hmap : v ∘ rankCodedStepsMap = ![conditions, values 0, values 1] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j =>
          cases j using Fin.cases with
          | zero => rfl
          | succ j => exact Fin.elim0 j
    rw [hmap, allRankSteps_realizes]
  simp only [rankCodedWitness, FirstOrder.Language.Formula.realize_inf]
  rw [hmem, hgraph, hsteps]

theorem rankCodedName_realizes (M : ModelTheory.MembershipModel)
    (P : InternalPreorder M) (tau : M.Carrier) :
    rankCodedName.Realize ![P.conditions, tau] ↔ IsRankCodedInternalName P tau := by
  simp only [rankCodedName, FirstOrder.Language.Formula.realize_iExs]
  constructor
  · rintro ⟨values, hv⟩
    have hvalues : values = ![values 0, values 1] := NameFormula.fin2_eta values
    rw [hvalues] at hv
    rcases (rankCodedWitness_realizes M P.conditions tau
      ![values 0, values 1]).mp hv with ⟨hmember, hgraph, hsteps⟩
    refine ⟨values 0, values 1, ?_, ?_, ?_⟩
    · simpa using hmember
    · simpa using hgraph
    · intro sigma hσ pair hpair
      obtain ⟨subname, condition, subrank, sigmaRank, hcode, hsubname, hcondition,
        hsubrank, hsigmaRank, hdecrease⟩ := hsteps sigma (by simpa using hσ) pair hpair
      exact ⟨subname, condition, hcode, hsubname, hcondition,
        subrank, sigmaRank, hsubrank, hsigmaRank, hdecrease⟩
  · rintro ⟨domain, graph, hmember, hgraph, hsteps⟩
    refine ⟨![domain, graph], ?_⟩
    apply (rankCodedWitness_realizes M P.conditions tau ![domain, graph]).mpr
    refine ⟨?_, ?_, ?_⟩
    · simpa using hmember
    · simpa using hgraph
    · intro sigma hσ pair hpair
      have hσ' : M.mem sigma domain := by simpa using hσ
      obtain ⟨subname, condition, hcode, hsubname, hcondition, hranks⟩ :=
        hsteps sigma hσ' pair hpair
      obtain ⟨subrank, sigmaRank, hsubrank, hsigmaRank, hdecrease⟩ := hranks
      exact ⟨subname, condition, subrank, sigmaRank, hcode, hsubname, hcondition,
        hsubrank, hsigmaRank, hdecrease⟩

theorem zfcModel_rankCodedNameAtSnoc (Z : ModelTheory.ZFCModel)
    (P : InternalPreorder Z.1) (tau : Z.1.Carrier) :
    Z.1.realizesBounded (asBounded rankCodedName)
      (Fin.snoc ![P.conditions] tau) ↔ IsRankCodedInternalName P tau := by
  change (asBounded rankCodedName).Realize (fun e => nomatch e)
    (Fin.snoc ![P.conditions] tau) ↔ IsRankCodedInternalName P tau
  rw [realize_asBounded]
  have hindex : Fin.snoc ![P.conditions] tau = ![P.conditions, tau] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact Fin.elim0 j
  rw [hindex, rankCodedName_realizes]

/-- Separation forms, inside any semantic ZFC model, the subset of a given set consisting of
rank-coded names for a fixed internal condition set. This uses the explicit rank-coded formula;
it does not establish that every `IsInternalName` has such a rank graph. -/
theorem zfcModel_separateRankCodedNames (Z : ModelTheory.ZFCModel)
    (P : InternalPreorder Z.1) (a : Z.1.Carrier) :
    ∃ b, ∀ tau, Z.1.mem tau b ↔
      Z.1.mem tau a ∧ IsRankCodedInternalName P tau := by
  obtain ⟨b, hb⟩ := Z.2.separation (φ := asBounded rankCodedName)
    (params := ![P.conditions]) a
  refine ⟨b, ?_⟩
  intro tau
  rw [hb tau, zfcModel_rankCodedNameAtSnoc]

/-- A first-order graph-entry formula built from any binary formula defining a unique value.
The free variables are the domain element and a Kuratowski pair of that element with its value. -/
def replacementGraphRankMap : Fin 2 → Fin 2 ⊕ Fin 1 := ![Sum.inl 0, Sum.inr 0]

def replacementGraphPairMap : Fin 3 → Fin 2 ⊕ Fin 1 :=
  ![Sum.inl 0, Sum.inr 0, Sum.inl 1]

noncomputable def replacementGraphBody (rankFormula : Formula (Fin 2)) :
    Formula (Fin 2 ⊕ Fin 1) :=
  rankFormula.relabel replacementGraphRankMap ⊓
    (NameFormula.kuratowskiPair.relabel replacementGraphPairMap)

noncomputable def replacementGraphValue (rankFormula : Formula (Fin 2)) : Formula (Fin 2) :=
  Formula.iExs (Fin 1) (replacementGraphBody rankFormula)

theorem replacementGraphBody_realizes (M : ModelTheory.MembershipModel)
    (rankFormula : Formula (Fin 2)) (x entry : M.Carrier) (value : Fin 1 → M.Carrier) :
    (replacementGraphBody rankFormula).Realize (Sum.elim ![x, entry] value) ↔
      rankFormula.Realize ![x, value 0] ∧
        IsKuratowskiPair M x (value 0) entry := by
  have vR : Sum.elim ![x, entry] value ∘ replacementGraphRankMap = ![x, value 0] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact Fin.elim0 j
  have vPair : Sum.elim ![x, entry] value ∘ replacementGraphPairMap =
      ![x, value 0, entry] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
  simp only [replacementGraphBody, FirstOrder.Language.Formula.realize_inf,
    FirstOrder.Language.Formula.realize_relabel]
  rw [vR, vPair, NameFormula.kuratowskiPair_realizes]

theorem replacementGraphValue_realizes (M : ModelTheory.MembershipModel)
    (rankFormula : Formula (Fin 2)) (x entry : M.Carrier) :
    (replacementGraphValue rankFormula).Realize ![x, entry] ↔
      ∃ value, rankFormula.Realize ![x, value] ∧ IsKuratowskiPair M x value entry := by
  simp only [replacementGraphValue, FirstOrder.Language.Formula.realize_iExs]
  constructor
  · rintro ⟨values, hvalues⟩
    have hindex : values = ![values 0] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
    rw [hindex] at hvalues
    exact ⟨values 0,
      (replacementGraphBody_realizes M rankFormula x entry ![values 0]).mp hvalues⟩
  · rintro ⟨value, hrank, hpair⟩
    refine ⟨![value], ?_⟩
    exact (replacementGraphBody_realizes M rankFormula x entry ![value]).mpr
      ⟨hrank, hpair⟩

theorem zfcModel_replacementGraphValueAtSnoc (Z : ModelTheory.ZFCModel)
    (rankFormula : Formula (Fin 2)) (x entry : Z.1.Carrier) :
    Z.1.realizesBounded (asBounded (replacementGraphValue rankFormula))
      (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → Z.1.Carrier) x) entry) ↔
      (replacementGraphValue rankFormula).Realize ![x, entry] := by
  change (asBounded (replacementGraphValue rankFormula)).Realize (fun e => nomatch e)
      (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → Z.1.Carrier) x) entry) ↔ _
  rw [realize_asBounded]
  have hindex :
      Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → Z.1.Carrier) x) entry = ![x, entry] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact Fin.elim0 j
  rw [hindex]

/-- Pairing and extensionality give a unique Kuratowski-pair code for any two model elements. -/
theorem zfcModel_kuratowskiPair_exists (Z : ModelTheory.ZFCModel)
    (x y : Z.1.Carrier) : ∃ pair, IsKuratowskiPair Z.1 x y pair := by
  obtain ⟨singleton, hsingleton⟩ := Z.2.pairing x x
  have hsingleton' : IsSingleton Z.1 x singleton := by
    intro z
    simpa [ModelTheory.MembershipModel.IsUnorderedPair] using hsingleton z
  obtain ⟨unorderedPair, hunordered⟩ := Z.2.pairing x y
  have hunordered' : IsUnorderedPair Z.1 x y unorderedPair := by
    intro z
    change Z.1.mem z unorderedPair ↔ z = x ∨ z = y
    simpa [ModelTheory.MembershipModel.IsUnorderedPair] using hunordered z
  obtain ⟨pair, hpair⟩ := Z.2.pairing singleton unorderedPair
  have hpair' : ∀ z, Z.1.mem z pair ↔ z = singleton ∨ z = unorderedPair := by
    intro z
    change Z.1.mem z pair ↔ z = singleton ∨ z = unorderedPair
    simpa [ModelTheory.MembershipModel.IsUnorderedPair] using hpair z
  exact ⟨pair, ⟨singleton, unorderedPair, hsingleton', hunordered', hpair'⟩⟩

/-- Extensionality makes a Kuratowski pair with fixed coordinates unique. -/
theorem zfcModel_kuratowskiPair_unique (Z : ModelTheory.ZFCModel)
    {x y pair pair' : Z.1.Carrier}
    (hpair : IsKuratowskiPair Z.1 x y pair)
    (hpair' : IsKuratowskiPair Z.1 x y pair') : pair = pair' := by
  rcases hpair with ⟨singleton, unorderedPair, hs, hu, hp⟩
  rcases hpair' with ⟨singleton', unorderedPair', hs', hu', hp'⟩
  have hsingleton : singleton = singleton' := by
    apply Z.2.extensionality singleton singleton'
    intro z
    rw [hs z, hs' z]
  have hunordered : unorderedPair = unorderedPair' := by
    apply Z.2.extensionality unorderedPair unorderedPair'
    intro z
    rw [hu z, hu' z]
  apply Z.2.extensionality pair pair'
  intro z
  rw [hp z, hp' z, hsingleton, hunordered]

/-- Equality of Kuratowski-pair codes determines both coordinates in an extensional ZFC model. -/
theorem zfcModel_kuratowskiPair_injective (Z : ModelTheory.ZFCModel)
    {x y x' y' pair : Z.1.Carrier}
    (hpair : IsKuratowskiPair Z.1 x y pair)
    (hpair' : IsKuratowskiPair Z.1 x' y' pair) : x = x' ∧ y = y' := by
  rcases hpair with ⟨singleton, unorderedPair, hs, hu, hp⟩
  rcases hpair' with ⟨singleton', unorderedPair', hs', hu', hp'⟩
  have hsingletonInPair : Z.1.mem singleton' pair :=
    (hp' singleton').2 (Or.inl rfl)
  have hsingletonChoice : singleton' = singleton ∨ singleton' = unorderedPair :=
    (hp singleton').1 hsingletonInPair
  have hx : x = x' := by
    have hmem : Z.1.mem x singleton' := by
      rcases hsingletonChoice with hsEq | huEq
      · rw [hsEq]
        exact (hs x).2 rfl
      · rw [huEq]
        exact (hu x).2 (Or.inl rfl)
    exact (hs' x).1 hmem
  by_cases hyx : y = x
  · have hunorderedEq : unorderedPair = singleton := by
      apply Z.2.extensionality unorderedPair singleton
      intro z
      rw [hu z, hs z]
      simp [hyx]
    have hunorderedInPair : Z.1.mem unorderedPair' pair :=
      (hp' unorderedPair').2 (Or.inr rfl)
    have hunorderedChoice : unorderedPair' = singleton ∨
        unorderedPair' = unorderedPair := (hp unorderedPair').1 hunorderedInPair
    have hunorderedSingleton : unorderedPair' = singleton := by
      rcases hunorderedChoice with hsEq | huEq
      · exact hsEq
      · exact huEq.trans hunorderedEq
    have hy' : y' = x := by
      have hmem : Z.1.mem y' singleton := by
        rw [← hunorderedSingleton]
        exact (hu' y').2 (Or.inr rfl)
      exact (hs y').1 hmem
    exact ⟨hx, hyx.trans hy'.symm⟩
  · have hsingletonNe : singleton ≠ unorderedPair := by
      intro hEq
      have hmem : Z.1.mem y singleton := by
        rw [hEq]
        exact (hu y).2 (Or.inr rfl)
      exact hyx ((hs y).1 hmem)
    have hsingletonEq : singleton' = singleton := by
      rcases hsingletonChoice with hsEq | huEq
      · exact hsEq
      · have hmem : Z.1.mem y singleton' := by
          rw [huEq]
          exact (hu y).2 (Or.inr rfl)
        have hyx' : y = x' := (hs' y).1 hmem
        exact False.elim (hyx (hyx'.trans hx.symm))
    have hunorderedInPair : Z.1.mem unorderedPair pair :=
      (hp unorderedPair).2 (Or.inr rfl)
    have hunorderedChoice : unorderedPair = singleton' ∨
        unorderedPair = unorderedPair' := (hp' unorderedPair).1 hunorderedInPair
    have hunorderedEq : unorderedPair = unorderedPair' := by
      rcases hunorderedChoice with hsEq | huEq
      · exact False.elim (hsingletonNe (hsEq.trans hsingletonEq).symm)
      · exact huEq
    have hmem : Z.1.mem y unorderedPair' := by
      rw [← hunorderedEq]
      exact (hu y).2 (Or.inr rfl)
    rcases (hu' y).1 hmem with hyx' | hyy'
    · exact False.elim (hyx (hyx'.trans hx.symm))
    · exact ⟨hx, hyy'⟩

/-- ZFC Replacement forms the set-coded graph of any uniquely formula-defined value relation.
This is the Replacement step needed after a source-matched rank formula has been encoded; the
rank formula itself is intentionally still an explicit parameter. -/
theorem zfcModel_replacementGraph (Z : ModelTheory.ZFCModel)
    (rankFormula : Formula (Fin 2)) (domain : Z.1.Carrier)
    (uniqueValue : ∀ x, Z.1.mem x domain →
      ∃! value, rankFormula.Realize ![x, value]) :
    ∃ graph, ∀ entry, Z.1.mem entry graph ↔
      ∃ x value, Z.1.mem x domain ∧ rankFormula.Realize ![x, value] ∧
        IsKuratowskiPair Z.1 x value entry := by
  obtain ⟨graph, hgraph⟩ := Z.2.replacement
    (φ := asBounded (replacementGraphValue rankFormula)) (params := Fin.elim0) domain
    (by
      intro x hx
      obtain ⟨value, hvalue, hunique⟩ := uniqueValue x hx
      obtain ⟨entry, hpair⟩ := zfcModel_kuratowskiPair_exists Z x value
      refine ⟨entry, ?_, ?_⟩
      · exact (zfcModel_replacementGraphValueAtSnoc Z rankFormula x entry).mpr
          ((replacementGraphValue_realizes Z.1 rankFormula x entry).mpr
            ⟨value, hvalue, hpair⟩)
      · intro entry' hentry'
        obtain ⟨value', hvalue', hpair'⟩ :=
          (replacementGraphValue_realizes Z.1 rankFormula x entry').mp
            ((zfcModel_replacementGraphValueAtSnoc Z rankFormula x entry').mp hentry')
        have hvalueEq : value' = value := hunique value' hvalue'
        subst value'
        exact (zfcModel_kuratowskiPair_unique (Z := Z) (x := x) (y := value)
          (pair := entry) (pair' := entry') hpair hpair').symm)
  refine ⟨graph, ?_⟩
  intro entry
  rw [hgraph entry]
  constructor
  · rintro ⟨x, hx, hentry⟩
    obtain ⟨value, hvalue, hpair⟩ :=
      (replacementGraphValue_realizes Z.1 rankFormula x entry).mp
        ((zfcModel_replacementGraphValueAtSnoc Z rankFormula x entry).mp hentry)
    exact ⟨x, value, hx, hvalue, hpair⟩
  · rintro ⟨x, value, hx, hvalue, hpair⟩
    refine ⟨x, hx, ?_⟩
    exact (zfcModel_replacementGraphValueAtSnoc Z rankFormula x entry).mpr
      ((replacementGraphValue_realizes Z.1 rankFormula x entry).mpr
        ⟨value, hvalue, hpair⟩)

/-- Restrict any formula-defined class rank to a set by the model's Replacement scheme. -/
theorem zfcModel_definableRankGraphOn (Z : ModelTheory.ZFCModel.{u})
    (J : Toolkit.Foundations.SetTheory.JechRank.DefinableRank.{u})
    (domain : Z.1.Carrier) :
    ∃ graph, IsInternalNameRankGraph Z.1 domain graph ∧
      (∀ entry, Z.1.mem entry graph ↔
        ∃ name rank, Z.1.mem name domain ∧
          J.formula.Realize ![name, rank] ∧ IsKuratowskiPair Z.1 name rank entry) := by
  have hUnique : ∀ x, Z.1.mem x domain →
      ∃! value, J.formula.Realize ![x, value] := by
    intro x _
    exact J.unique_value Z x
  obtain ⟨graph, hgraph⟩ := zfcModel_replacementGraph Z J.formula domain hUnique
  refine ⟨graph, ?_, hgraph⟩
  constructor
  · intro entry hentry
    obtain ⟨name, rank, hname, hrank, hpair⟩ := (hgraph entry).mp hentry
    exact ⟨name, rank, hname, hpair,
      JechRankDefinable.ordinal_value_isMembershipOrdinal Z J name rank hrank⟩
  · intro name hname
    obtain ⟨rank, hrank, hrankUnique⟩ := J.unique_value Z name
    have hNameRank : HasInternalNameRank Z.1 graph name rank := by
      obtain ⟨entry, hpair⟩ := zfcModel_kuratowskiPair_exists Z name rank
      refine ⟨entry, ?_, hpair⟩
      rw [hgraph entry]
      exact ⟨name, rank, hname, hrank, hpair⟩
    refine ⟨rank, hNameRank, ?_⟩
    intro rank' hNameRank'
    rcases hNameRank' with ⟨entry, hentry, hpair'⟩
    obtain ⟨name', value', hname', hvalue', hpair⟩ := (hgraph entry).mp hentry
    obtain ⟨hnameEq, hvalueEq⟩ :=
      zfcModel_kuratowskiPair_injective Z hpair hpair'
    subst name'
    subst value'
    exact hrankUnique rank' hvalue'

/-- Every closure-only internal name in a semantic ZFC model has the rank graph needed by the
rank-coded presentation. The only nonstandard dependency is the named Jech 6.3 rank-class gate;
the set graph itself is proved using the model's Replacement field. -/
theorem zfcModel_rankCodedName_of_internalName (Z : ModelTheory.ZFCModel.{u})
    (P : InternalPreorder Z.1) (τ : Z.1.Carrier)
    (hτ : IsInternalName P τ) : IsRankCodedInternalName P τ := by
  obtain ⟨nameDomain, hτDomain, hclosure⟩ := hτ
  let J : Toolkit.Foundations.SetTheory.JechRank.DefinableRank.{u} :=
    Toolkit.Foundations.SetTheory.JechRank.jech_ch6_lemma6_3_definable_rank
  obtain ⟨rankGraph, hRankGraph, hEntries⟩ :=
    zfcModel_definableRankGraphOn Z J nameDomain
  refine ⟨nameDomain, rankGraph, hτDomain, hRankGraph, ?_⟩
  intro σ hσ pair hpair
  obtain ⟨subname, condition, hcode, hsubname, hcondition⟩ :=
    hclosure σ hσ pair hpair
  have hcode' := hcode
  rcases hcode with ⟨singleton, unorderedPair, hsingleton, hunordered, hpairMembers⟩
  obtain ⟨subrank, hsubrank, _⟩ := hRankGraph.2 subname hsubname
  obtain ⟨sigmaRank, hsigmaRank, _⟩ := hRankGraph.2 σ hσ
  have rankFormula_of_graph : ∀ {name rank},
      HasInternalNameRank Z.1 rankGraph name rank → J.formula.Realize ![name, rank] := by
    intro name rank hnameRank
    rcases hnameRank with ⟨entry, hentry, hpair⟩
    obtain ⟨name', value', hname', hvalue', hpair'⟩ := (hEntries entry).mp hentry
    obtain ⟨hnameEq, hvalueEq⟩ :=
      zfcModel_kuratowskiPair_injective Z hpair' hpair
    subst name'
    subst value'
    exact hvalue'
  obtain ⟨singletonRank, hsingletonRank, _⟩ := J.unique_value Z singleton
  obtain ⟨pairRank, hpairRank, _⟩ := J.unique_value Z pair
  have hSubInSingleton : Z.1.mem subname singleton := (hsingleton subname).2 rfl
  have hSingletonInPair : Z.1.mem singleton pair :=
    (hpairMembers singleton).2 (Or.inl rfl)
  have hPairInSigma : Z.1.mem pair σ := hpair
  have hSubrankInSingletonRank : Z.1.mem subrank singletonRank :=
    J.lowers_membership Z singleton subname singletonRank subrank
      hSubInSingleton hsingletonRank (rankFormula_of_graph hsubrank)
  have hSingletonRankInPairRank : Z.1.mem singletonRank pairRank :=
    J.lowers_membership Z pair singleton pairRank singletonRank
      hSingletonInPair hpairRank hsingletonRank
  have hPairRankInSigmaRank : Z.1.mem pairRank sigmaRank :=
    J.lowers_membership Z σ pair sigmaRank pairRank
      hPairInSigma (rankFormula_of_graph hsigmaRank) hpairRank
  have hOrdinal :=
    JechRankDefinable.ordinal_value_isMembershipOrdinal Z J σ sigmaRank
      (rankFormula_of_graph hsigmaRank)
  have hSingletonRankInSigmaRank :=
    hOrdinal.1 pairRank hPairRankInSigmaRank singletonRank hSingletonRankInPairRank
  have hDecrease :=
    hOrdinal.1 singletonRank hSingletonRankInSigmaRank subrank hSubrankInSingletonRank
  exact ⟨subname, condition, hcode', hsubname, hcondition,
    subrank, sigmaRank, hsubrank, hsigmaRank, hDecrease⟩
end NameRankFormula
/-- A rank-coded name is an internal name: its name domain itself is a closure witness. This
implication is proved for every membership structure, hence also holds under `ZFCModel`. -/
theorem internalName_of_rankCodedInternalName {M : ModelTheory.MembershipModel}
    {P : InternalPreorder M} {τ : M.Carrier}
    (hτ : IsRankCodedInternalName P τ) : IsInternalName P τ := by
  obtain ⟨nameDomain, rankGraph, hmember, _hranks, hclosure⟩ := hτ
  refine ⟨nameDomain, hmember, ?_⟩
  intro σ hσ pair hpair
  obtain ⟨subname, condition, hcode, hsubname, hcondition, _hranks⟩ :=
    hclosure σ hσ pair hpair
  exact ⟨subname, condition, hcode, hsubname, hcondition⟩

/-- The same rank-coded-to-closure implication for an arbitrary semantic ZFC model. The proof
uses only the witness definition, so it does not assume transitivity or external
well-foundedness. -/
theorem zfcModel_internalName_of_rankCodedInternalName
    (Z : ModelTheory.ZFCModel) (P : InternalPreorder Z.1) (τ : Z.1.Carrier)
    (hτ : IsRankCodedInternalName P τ) : IsInternalName P τ :=
  internalName_of_rankCodedInternalName hτ
/-- The first-order name-closure formula realizes exactly the Lean-level closure predicate.
This equivalence is semantic and uses no transitivity or external well-foundedness assumption. -/
theorem NameFormula.realizes_internalName_iff {M : ModelTheory.MembershipModel}
    (P : InternalPreorder M) (τ : M.Carrier) :
    NameFormula.internalName.Realize ![P.conditions, τ] ↔ IsInternalName P τ := by
  rw [NameFormula.internalName, FirstOrder.Language.Formula.realize_iExs]
  simp only [NameFormula.nameClosureBody_realizes]
  constructor
  · rintro ⟨N, hτ, hsteps⟩
    refine ⟨N 0, hτ, ?_⟩
    intro σ hσ pair hpair
    exact hsteps σ pair ⟨hσ, hpair⟩
  · rintro ⟨nameClosure, hτ, hsteps⟩
    refine ⟨fun _ ↦ nameClosure, hτ, ?_⟩
    intro σ pair hante
    exact hsteps σ hante.1 pair hante.2

/-- The subtype of carrier elements satisfying the Lean-level name-closure predicate. -/
def InternalName {M : ModelTheory.MembershipModel} (P : InternalPreorder M) :=
  {τ : M.Carrier // IsInternalName P τ}

namespace InternalName

/-- A pair member of a coded internal name decomposes into an internal subname and a condition,
while retaining the original Kuratowski-pair witness. This follows from the supplied closure set;
it does not identify this closure predicate with the paper's rank-recursive class of all names. -/
theorem decompose_pair_member {M : ModelTheory.MembershipModel}
    {P : InternalPreorder M} (τ : InternalName P) {pair : M.Carrier}
    (hpair : M.mem pair τ.1) :
    ∃ subname : InternalName P,
      ∃ condition : {p : M.Carrier // P.IsCondition p},
        IsKuratowskiPair M subname.1 condition.1 pair := by
  obtain ⟨closure, hτ, hclosed⟩ := τ.2
  obtain ⟨subname, condition, hcode, hsubname, hcondition⟩ :=
    hclosed τ.1 hτ pair hpair
  refine ⟨⟨subname, ?_⟩, ⟨condition, hcondition⟩, hcode⟩
  refine ⟨closure, hsubname, ?_⟩
  intro σ hσ pair' hpair'
  exact hclosed σ hσ pair' hpair'

end InternalName
/-- The filter and genericity clauses for a subset of the external carrier. The dense sets tested
are precisely those represented by elements of the internal membership structure. -/
structure GenericFilter {M : ModelTheory.MembershipModel} (P : InternalPreorder M)
    (G : Set M.Carrier) : Prop where
  conditions : ∀ ⦃p⦄, p ∈ G → P.IsCondition p
  nonempty : ∃ p, p ∈ G
  upward : ∀ ⦃p q⦄, p ∈ G → P.IsCondition q → P.Strengthens p q → q ∈ G
  directed : ∀ ⦃p q⦄, p ∈ G → q ∈ G →
    ∃ r, r ∈ G ∧ P.Strengthens r p ∧ P.Strengthens r q
  meets_internal_dense : ∀ D, InternalDense P D → ∃ p, p ∈ G ∧ M.mem p D

/-- A model-relative forcing context with a definable preorder and a generic filter over every
dense subset represented in the model. -/
structure GenericForcingContext (M : ModelTheory.MembershipModel) where
  forcing : InternalPreorder M
  preorder : forcing.IsPreorder
  generic : Set M.Carrier
  genericFilter : GenericFilter forcing generic

/-- A filter in `GenericForcingContext` meets each internally represented dense set. -/
theorem GenericForcingContext.meets_dense {M : ModelTheory.MembershipModel} (D : M.Carrier)
    (E : GenericForcingContext M) (hD : InternalDense E.forcing D) :
    ∃ p, p ∈ E.generic ∧ M.mem p D :=
  E.genericFilter.meets_internal_dense D hD

/-! ## Formula clauses and a quotient-extension interface

The declarations below are deliberately an interface layer. The formula recursion supplies the
usual logical forcing clauses once its two atomic relations have been provided. It does not define
those atomic relations from the internal name hierarchy. In particular, no `AtomicForcing` or
`GenericQuotientInterface` instance is constructed here, and no generic truth lemma is proved.
The quotient therefore records the intended target construction without claiming that the forcing
relation, its equality laws, or the quotient extension have been obtained from ZFC.
-/

variable {M : ModelTheory.MembershipModel}

/-- Conditions and candidate internal names for the current forcing context. `InternalName` here
is exactly the closure-predicate subtype proved equivalent to `NameFormula.internalName`; proving
that it captures all usual ZFC names is a later obligation. -/
abbrev ForcingCondition (E : GenericForcingContext M) :=
  {p : M.Carrier // E.forcing.IsCondition p}

abbrev ForcingName (E : GenericForcingContext M) := InternalName E.forcing

/-- The two atomic forcing relations required to interpret formulas. Their construction from the
internal forcing-name definition, and proofs of their standard recursive clauses, are not supplied
by this interface. -/
structure AtomicForcing (E : GenericForcingContext M) where
  equal : ForcingCondition E → ForcingName E → ForcingName E → Prop
  member : ForcingCondition E → ForcingName E → ForcingName E → Prop

/-- Evaluate a term using only its bounded-name assignment. The dummy relation interpretation is
irrelevant because the membership language has no function symbols. -/
def nameTermValue {E : GenericForcingContext M} {n : ℕ}
    (xs : Fin n → ForcingName E)
    (t : ModelTheory.MembershipLanguage.Term (Empty ⊕ Fin n)) : ForcingName E := by
  letI : ModelTheory.MembershipLanguage.Structure (ForcingName E) :=
    ModelTheory.membershipStructure (ForcingName E) (fun _ _ => False)
  exact t.realize (Sum.elim (fun e => nomatch e) xs)

/-- Formula-level forcing clauses over a fixed atomic forcing interpretation, using the actual
first-order membership-language syntax. Equality and membership atoms use the supplied forced
relations; implication is tested below every strengthening, and `all` ranges over all supplied
internal names. This does not define the atomic relations or prove adequacy. -/
def Forces {E : GenericForcingContext M} (A : AtomicForcing E) :
    ∀ {n : ℕ}, ModelTheory.MembershipLanguage.BoundedFormula Empty n →
      (Fin n → ForcingName E) → ForcingCondition E → Prop
  | _, .falsum, _, _ => False
  | _, .equal t₁ t₂, xs, p =>
      A.equal p (nameTermValue xs t₁) (nameTermValue xs t₂)
  | _, .rel R ts, xs, p => by
      letI : ModelTheory.MembershipLanguage.Structure (ForcingName E) :=
        ModelTheory.membershipStructure (ForcingName E) (A.member p)
      exact RelMap R (fun i => (ts i).realize (Sum.elim (fun e => nomatch e) xs))
  | _, .imp φ ψ, xs, p =>
      ∀ q : ForcingCondition E,
        E.forcing.Strengthens q.val p.val → Forces A φ xs q → Forces A ψ xs q
  | _, .all φ, xs, p =>
      ∀ τ : ForcingName E, Forces A φ (Fin.snoc xs τ) p

/-- `τ` and `σ` are generically forced equal when some condition in the external generic filter
forces their equality according to the supplied atomic relation. -/
def GenericallyEqual {E : GenericForcingContext M} (A : AtomicForcing E)
    (τ σ : ForcingName E) : Prop :=
  ∃ p : ForcingCondition E, p.val ∈ E.generic ∧
    Forces A (ModelTheory.eqBound 0 1) ![τ, σ] p

/-- Generically forced membership, using the same explicit atomic forcing interpretation. -/
def GenericallyMember {E : GenericForcingContext M} (A : AtomicForcing E)
    (τ σ : ForcingName E) : Prop :=
  ∃ p : ForcingCondition E, p.val ∈ E.generic ∧
    Forces A (ModelTheory.memBound 0 1) ![τ, σ] p

/-- Prerequisites for forming the generic quotient extension. The fields assert only the
equivalence/congruence needed to define a quotient and a membership relation; there is no instance
or theorem here showing that these properties follow from a ZFC model or the forcing clauses. -/
structure GenericQuotientInterface {M : ModelTheory.MembershipModel}
    (E : GenericForcingContext M) (A : AtomicForcing E) where
  nameSetoid : Setoid (ForcingName E)
  nameSetoid_iff : ∀ τ σ, nameSetoid.r τ σ ↔ GenericallyEqual A τ σ
  member_respects : ∀ ⦃τ τ' σ σ'⦄, nameSetoid.r τ τ' → nameSetoid.r σ σ' →
    (GenericallyMember A τ σ ↔ GenericallyMember A τ' σ')

namespace GenericQuotientInterface

variable {M : ModelTheory.MembershipModel} {E : GenericForcingContext M}
  {A : AtomicForcing E}

/-- The carrier obtained by quotienting names by generic forced equality. -/
abbrev Extension (I : GenericQuotientInterface E A) := Quotient I.nameSetoid

/-- The canonical map from an internal name to its quotient class. -/
def nameClass (I : GenericQuotientInterface E A) (τ : ForcingName E) : I.Extension :=
  Quotient.mk I.nameSetoid τ

/-- Names selected for a quotient-level restriction of the generic extension. This is only a
subset of the supplied names; the definition does not identify it with the names of an
intermediate forcing model. -/
abbrev RestrictedNames (I : GenericQuotientInterface E A)
    (S : Set (ForcingName E)) := {τ : ForcingName E // τ ∈ S}

/-- The induced equality relation on a selected subset of names. -/
def restrictedNameSetoid (I : GenericQuotientInterface E A)
    (S : Set (ForcingName E)) : Setoid (I.RestrictedNames S) where
  r τ σ := I.nameSetoid.r τ.1 σ.1
  iseqv := {
    refl := fun τ => I.nameSetoid.iseqv.refl τ.1
    symm := fun {τ σ} h => I.nameSetoid.iseqv.symm h
    trans := fun {τ σ ρ} hτσ hσρ => I.nameSetoid.iseqv.trans hτσ hσρ
  }

/-- The quotient of the selected names by the equality inherited from the full generic
quotient. -/
abbrev RestrictedExtension (I : GenericQuotientInterface E A)
    (S : Set (ForcingName E)) := Quotient (I.restrictedNameSetoid S)

/-- Map a restricted quotient class to its class in the full generic extension. -/
def restrictedNameClassMap (I : GenericQuotientInterface E A)
    {S : Set (ForcingName E)} : I.RestrictedExtension S → I.Extension :=
  Quotient.lift (fun τ : I.RestrictedNames S => I.nameClass τ.1) (by
    intro τ σ h
    exact Quotient.sound h)

/-- The canonical map from a selected-name quotient into the full generic quotient is injective.
This is a quotient-theoretic fact, conditional on the already supplied `nameSetoid`; it does not
construct forcing names or prove that the image is an intermediate model. -/
theorem restrictedNameClassMap_injective (I : GenericQuotientInterface E A)
    {S : Set (ForcingName E)} :
    Function.Injective (I.restrictedNameClassMap (S := S)) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro τ σ hxy
  apply Quotient.sound
  change Quotient.mk I.nameSetoid τ.1 = Quotient.mk I.nameSetoid σ.1 at hxy
  exact Quotient.exact (s := I.nameSetoid) hxy

/-- Membership on the selected-name quotient, descended from the same supplied generic
membership relation as the full extension. -/
def restrictedExtensionMember (I : GenericQuotientInterface E A)
    {S : Set (ForcingName E)} (x y : I.RestrictedExtension S) : Prop :=
  Quotient.liftOn₂ x y (fun τ σ => GenericallyMember A τ.1 σ.1) (by
    intro τ τ' σ σ' hτ hσ
    exact propext (I.member_respects hτ hσ))

/-- The selected-name quotient with its induced membership relation. This is only a membership
structure; its ZFC axioms and identification with any paper-specific intermediate extension are
not established here. -/
noncomputable def restrictedMembershipModel (I : GenericQuotientInterface E A)
    (S : Set (ForcingName E)) : ModelTheory.MembershipModel :=
  ⟨I.RestrictedExtension S, I.restrictedExtensionMember⟩

/-- Membership on the quotient, well-defined using the explicitly supplied congruence field. -/
def extensionMember (I : GenericQuotientInterface E A) (x y : I.Extension) : Prop :=
  Quotient.liftOn₂ x y (fun τ σ => GenericallyMember A τ σ) (by
    intro τ τ' σ σ' hτ hσ
    exact propext (I.member_respects hτ hσ))

/-- The inclusion of a selected-name quotient into the full quotient preserves and reflects
membership. -/
theorem restrictedNameClassMap_mem_iff (I : GenericQuotientInterface E A)
    {S : Set (ForcingName E)} (x y : I.RestrictedExtension S) :
    I.extensionMember (I.restrictedNameClassMap (S := S) x)
      (I.restrictedNameClassMap (S := S) y) ↔
      I.restrictedExtensionMember x y := by
  refine Quotient.inductionOn₂ x y ?_
  intro τ σ
  rfl

/-- The canonical map is an embedding of membership structures: it is injective and preserves
and reflects the binary membership relation. This still says nothing about ZFC in the restricted
structure. -/
def restrictedMembershipEmbedding (I : GenericQuotientInterface E A)
    (S : Set (ForcingName E)) :
    Function.Embedding (I.restrictedMembershipModel S).Carrier I.Extension where
  toFun := I.restrictedNameClassMap
  inj' := I.restrictedNameClassMap_injective

/-- Relational compatibility of the restricted membership-structure embedding. -/
theorem restrictedMembershipEmbedding_mem_iff (I : GenericQuotientInterface E A)
    (S : Set (ForcingName E)) (x y : (I.restrictedMembershipModel S).Carrier) :
    (I.restrictedMembershipModel S).mem x y ↔
      I.extensionMember (I.restrictedMembershipEmbedding S x)
        (I.restrictedMembershipEmbedding S y) := by
  exact (I.restrictedNameClassMap_mem_iff x y).symm

/-- Realize an actual bounded first-order membership-language formula in the quotient extension,
using the supplied names as values for its bounded variables. -/
def realizes (I : GenericQuotientInterface E A) {n : ℕ}
    (φ : ModelTheory.MembershipLanguage.BoundedFormula Empty n)
    (xs : Fin n → ForcingName E) : Prop := by
  letI : ModelTheory.MembershipLanguage.Structure I.Extension :=
    ModelTheory.membershipStructure I.Extension I.extensionMember
  exact φ.Realize (fun e => nomatch e) (fun i => I.nameClass (xs i))

/-- Atomic equality fragment of `GenericTruthTarget` for the canonical two-name assignment. This
uses the supplied setoid/equality correspondence field; this does not construct
the forced relation. -/
theorem realizes_eqBound_iff_genericallyEqual (I : GenericQuotientInterface E A)
    (τ σ : ForcingName E) :
    I.realizes (ModelTheory.eqBound 0 1) ![τ, σ] ↔ GenericallyEqual A τ σ := by
  change Quotient.mk I.nameSetoid τ = Quotient.mk I.nameSetoid σ ↔ _
  simp only [Quotient.eq]
  exact I.nameSetoid_iff τ σ

/-- Atomic membership fragment of `GenericTruthTarget` for the canonical two-name assignment.
Membership on the quotient reduces definitionally to the supplied generically-forced membership. -/
theorem realizes_memBound_iff_genericallyMember (I : GenericQuotientInterface E A)
    (τ σ : ForcingName E) :
    I.realizes (ModelTheory.memBound 0 1) ![τ, σ] ↔ GenericallyMember A τ σ := by
  change I.extensionMember (I.nameClass τ) (I.nameClass σ) ↔ _
  rfl

/-- Exact name-parametric target of the generic truth/adequacy theorem: a formula holds in the
quotient extension iff some generic condition forces it. This is an unproved proposition; the
interface fields alone do not imply it. -/
def GenericTruthTarget (I : GenericQuotientInterface E A) : Prop :=
  ∀ {n : ℕ} (φ : ModelTheory.MembershipLanguage.BoundedFormula Empty n)
    (xs : Fin n → ForcingName E),
    I.realizes φ xs ↔ ∃ p : ForcingCondition E, p.val ∈ E.generic ∧ Forces A φ xs p

end GenericQuotientInterface

end Papers.DixmierSpectra260926319v2.ForcingSemantics

end
