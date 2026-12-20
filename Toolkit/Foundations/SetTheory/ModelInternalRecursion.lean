module

public import Papers.DixmierSpectra260926319v2.Helpers.ForcingSemantics

/-!
# Internal recursion primitives over semantic set models

This module gives model-relative predicates and Separation constructors for relation
predecessors and restrictions of set-coded graphs. Internal well-foundedness quantifies only over
subsets represented by carrier elements. It is therefore meaningful for externally ill-founded
models. These primitives do not assert a recursion theorem or use external `WellFounded.fix`.

The implementation currently reuses the paper-specific membership-language and semantic ZFC
helpers. Moving those generic foundations into Toolkit is a separate reuse task.
-/

@[expose] public section

namespace Toolkit.Foundations.SetTheory.ModelInternalRecursion

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics

abbrev Formula (α : Type*) := NameRankFormula.Formula α
abbrev Term (α : Type*) := MembershipLanguage.Term α

def mem {α : Type*} (x y : MembershipLanguage.Term α) : Formula α :=
  membershipSymbol.formula₂ x y

/-- The external relation decoded from a carrier element of Kuratowski-pair entries. -/
def InternalRelation (M : MembershipModel) (R x y : M.Carrier) : Prop :=
  ∃ entry, M.mem entry R ∧ IsKuratowskiPair M x y entry

/-- Every entry of `R` codes a pair of elements of `P`. -/
def IsRelationCodeOn (M : MembershipModel) (P R : M.Carrier) : Prop :=
  ∀ entry, M.mem entry R →
    ∃ x y, M.mem x P ∧ M.mem y P ∧ IsKuratowskiPair M x y entry

/-- Formula saying that `pair` is a Kuratowski code of two members of `domain`. -/
def productPairMap : Fin 3 → Fin 2 ⊕ Fin 2 :=
  ![Sum.inr 0, Sum.inr 1, Sum.inl 1]

noncomputable def productPairWitness : Formula (Fin 2 ⊕ Fin 2) :=
  mem (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0))
    ⊓ (mem (Term.var (Sum.inr 1)) (Term.var (Sum.inl 0))
      ⊓ Formula.relabel productPairMap NameFormula.kuratowskiPair)

noncomputable def productPairFormula : Formula (Fin 2) :=
  Formula.iExs (Fin 2) productPairWitness

/-- The formula defining the Kuratowski-coded Cartesian square is faithful to the semantic
membership relation. -/
theorem productPairWitness_realizes (M : MembershipModel) (domain pair : M.Carrier)
    (values : Fin 2 → M.Carrier) :
    productPairWitness.Realize (Sum.elim ![domain, pair] values) ↔
      M.mem (values 0) domain ∧ M.mem (values 1) domain ∧
        IsKuratowskiPair M (values 0) (values 1) pair := by
  have hmap : Sum.elim ![domain, pair] values ∘ productPairMap =
      ![values 0, values 1, pair] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  simp only [productPairWitness, Formula.realize_inf, Formula.realize_relabel]
  rw [hmap, NameFormula.kuratowskiPair_realizes]
  simp [mem, MembershipModel.relMap_membership]

theorem productPairFormula_realizes (M : MembershipModel) (domain pair : M.Carrier) :
    productPairFormula.Realize ![domain, pair] ↔
      ∃ x y, M.mem x domain ∧ M.mem y domain ∧ IsKuratowskiPair M x y pair := by
  rw [productPairFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨values, hvalues⟩
    exact ⟨values 0, values 1,
      (productPairWitness_realizes M domain pair values).mp hvalues⟩
  · rintro ⟨x, y, hx, hy, hpair⟩
    refine ⟨![x, y], ?_⟩
    exact (productPairWitness_realizes M domain pair ![x, y]).mpr
      (by simpa using And.intro hx (And.intro hy hpair))

theorem productPairFormula_realizesBounded (Z : ZFCModel) (domain pair : Z.1.Carrier) :
    Z.1.realizesBounded (NameRankFormula.asBounded productPairFormula)
      (Fin.snoc ![domain] pair) ↔
      ∃ x y, Z.1.mem x domain ∧ Z.1.mem y domain ∧
        IsKuratowskiPair Z.1 x y pair := by
  have hindex : Fin.snoc ![domain] pair = ![domain, pair] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
  change (NameRankFormula.asBounded productPairFormula).Realize (fun e => nomatch e)
    (Fin.snoc ![domain] pair) ↔ _
  exact (NameRankFormula.realize_asBounded productPairFormula Z.1
    (Fin.snoc ![domain] pair)).trans (by
      rw [hindex]
      exact productPairFormula_realizes Z.1 domain pair)

/-- Pairing and two Power Set applications put every ordered pair of domain elements inside
`𝒫(𝒫(domain))`, the standard ambient set for a Kuratowski-coded Cartesian square. -/
theorem zfcModel_kuratowskiPair_mem_doublePowerSet (Z : ZFCModel)
    (domain p pp x y pair : Z.1.Carrier) (hp : Z.1.IsPowerSet domain p)
    (hpp : Z.1.IsPowerSet p pp) (hx : Z.1.mem x domain) (hy : Z.1.mem y domain)
    (hpair : IsKuratowskiPair Z.1 x y pair) : Z.1.mem pair pp := by
  rcases hpair with ⟨singleton, unorderedPair, hsingleton, hunordered, hmembers⟩
  have hsingletonP : Z.1.mem singleton p := by
    apply (hp singleton).2
    intro z hz
    have hzx : z = x := (hsingleton z).1 hz
    simpa [hzx] using hx
  have hunorderedP : Z.1.mem unorderedPair p := by
    apply (hp unorderedPair).2
    intro z hz
    rcases (hunordered z).1 hz with hzx | hzy
    · simpa [hzx] using hx
    · simpa [hzy] using hy
  have hpairPP : Z.1.mem pair pp := by
    apply (hpp pair).2
    intro z hz
    rcases (hmembers z).1 hz with hsingletonEq | hunorderedEq
    · simpa [hsingletonEq] using hsingletonP
    · simpa [hunorderedEq] using hunorderedP
  exact hpairPP

/-- ZFC Separation constructs the coded Cartesian square of any internal set. Every element is
a Kuratowski pair of two members, and every such pair is present. -/
theorem zfcModel_kuratowskiProduct (Z : ZFCModel) (domain : Z.1.Carrier) :
    ∃ product, ∀ pair, Z.1.mem pair product ↔
      ∃ x y, Z.1.mem x domain ∧ Z.1.mem y domain ∧
        IsKuratowskiPair Z.1 x y pair := by
  obtain ⟨p, hp⟩ := Z.2.power_set domain
  obtain ⟨pp, hpp⟩ := Z.2.power_set p
  obtain ⟨product, hproduct⟩ := Z.2.separation
    (φ := NameRankFormula.asBounded productPairFormula) (params := ![domain]) pp
  refine ⟨product, ?_⟩
  intro pair
  constructor
  · intro hmem
    have hsep := (hproduct pair).mp hmem
    exact (productPairFormula_realizesBounded Z domain pair).mp hsep.2
  · rintro ⟨x, y, hx, hy, hpair⟩
    have hmempp := zfcModel_kuratowskiPair_mem_doublePowerSet Z domain p pp x y pair
      hp hpp hx hy hpair
    apply (hproduct pair).2
    refine ⟨hmempp, ?_⟩
    exact (productPairFormula_realizesBounded Z domain pair).mpr
      ⟨x, y, hx, hy, hpair⟩

def membershipEdgePairMap : Fin 3 → Fin 2 ⊕ Fin 2 :=
  ![Sum.inr 0, Sum.inr 1, Sum.inl 1]

noncomputable def membershipEdgeWitness : Formula (Fin 2 ⊕ Fin 2) :=
  mem (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊓
    (mem (Term.var (Sum.inr 1)) (Term.var (Sum.inl 0)) ⊓
      (mem (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) ⊓
        Formula.relabel membershipEdgePairMap NameFormula.kuratowskiPair))

noncomputable def membershipEdgeFormula : Formula (Fin 2) :=
  Formula.iExs (Fin 2) membershipEdgeWitness

theorem membershipEdgeWitness_realizes (M : MembershipModel) (domain pair : M.Carrier)
    (values : Fin 2 → M.Carrier) :
    membershipEdgeWitness.Realize (Sum.elim ![domain, pair] values) ↔
      M.mem (values 0) domain ∧ M.mem (values 1) domain ∧
        M.mem (values 0) (values 1) ∧
          IsKuratowskiPair M (values 0) (values 1) pair := by
  have hmap : Sum.elim ![domain, pair] values ∘ membershipEdgePairMap =
      ![values 0, values 1, pair] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  simp only [membershipEdgeWitness, Formula.realize_inf, Formula.realize_relabel]
  rw [hmap, NameFormula.kuratowskiPair_realizes]
  simp [mem, MembershipModel.relMap_membership]

theorem membershipEdgeFormula_realizes (M : MembershipModel) (domain pair : M.Carrier) :
    membershipEdgeFormula.Realize ![domain, pair] ↔
      ∃ x y, M.mem x domain ∧ M.mem y domain ∧ M.mem x y ∧
        IsKuratowskiPair M x y pair := by
  rw [membershipEdgeFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨values, hvalues⟩
    exact ⟨values 0, values 1,
      (membershipEdgeWitness_realizes M domain pair values).mp hvalues⟩
  · rintro ⟨x, y, hx, hy, hxy, hpair⟩
    refine ⟨![x, y], ?_⟩
    exact (membershipEdgeWitness_realizes M domain pair ![x, y]).mpr
      (by simpa using And.intro hx (And.intro hy (And.intro hxy hpair)))

theorem membershipEdgeFormula_realizesBounded (Z : ZFCModel)
    (domain pair : Z.1.Carrier) :
    Z.1.realizesBounded (NameRankFormula.asBounded membershipEdgeFormula)
      (Fin.snoc ![domain] pair) ↔
      ∃ x y, Z.1.mem x domain ∧ Z.1.mem y domain ∧ Z.1.mem x y ∧
        IsKuratowskiPair Z.1 x y pair := by
  have hindex : Fin.snoc ![domain] pair = ![domain, pair] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
  change (NameRankFormula.asBounded membershipEdgeFormula).Realize
    (fun e => nomatch e) (Fin.snoc ![domain] pair) ↔ _
  exact (NameRankFormula.realize_asBounded membershipEdgeFormula Z.1
    (Fin.snoc ![domain] pair)).trans (by
      rw [hindex]
      exact membershipEdgeFormula_realizes Z.1 domain pair)

/-- The strict multiset extension on two ordinal coordinates: the left pair can be matched to
the right pair (in either order), every matched coordinate is equal or lower by membership, and
at least one matched coordinate is strictly lower. -/
def IsPairRankBelow (M : MembershipModel) (α β γ δ : M.Carrier) : Prop :=
  (((α = γ ∨ M.mem α γ) ∧ (β = δ ∨ M.mem β δ)) ∧
      (M.mem α γ ∨ M.mem β δ)) ∨
    (((α = δ ∨ M.mem α δ) ∧ (β = γ ∨ M.mem β γ)) ∧
      (M.mem α δ ∨ M.mem β γ))

def ordinalWeakLeFormula (α β : Term (Fin 4)) : Formula (Fin 4) :=
  Term.equal α β ⊔ mem α β

noncomputable def pairRankBelowFormula : Formula (Fin 4) :=
  ((ordinalWeakLeFormula (Term.var 0) (Term.var 2) ⊓
      ordinalWeakLeFormula (Term.var 1) (Term.var 3)) ⊓
      (mem (Term.var 0) (Term.var 2) ⊔ mem (Term.var 1) (Term.var 3))) ⊔
    ((ordinalWeakLeFormula (Term.var 0) (Term.var 3) ⊓
      ordinalWeakLeFormula (Term.var 1) (Term.var 2)) ⊓
      (mem (Term.var 0) (Term.var 3) ⊔ mem (Term.var 1) (Term.var 2)))

theorem pairRankBelowFormula_realizes (M : MembershipModel)
    (α β γ δ : M.Carrier) :
    pairRankBelowFormula.Realize ![α, β, γ, δ] ↔ IsPairRankBelow M α β γ δ := by
  simp [pairRankBelowFormula, ordinalWeakLeFormula, IsPairRankBelow, mem,
    MembershipModel.relMap_membership]

def pairRankLeftMap : Fin 3 → Fin 2 ⊕ Fin 4 :=
  ![Sum.inr 0, Sum.inr 1, Sum.inl 0]

def pairRankRightMap : Fin 3 → Fin 2 ⊕ Fin 4 :=
  ![Sum.inr 2, Sum.inr 3, Sum.inl 1]

def pairRankOrderMap : Fin 4 → Fin 2 ⊕ Fin 4 :=
  ![Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]

noncomputable def pairRankCodeWitness : Formula (Fin 2 ⊕ Fin 4) :=
  Formula.relabel pairRankLeftMap NameFormula.kuratowskiPair ⊓
    (Formula.relabel pairRankRightMap NameFormula.kuratowskiPair ⊓
      Formula.relabel pairRankOrderMap pairRankBelowFormula)

noncomputable def pairRankCodeFormula : Formula (Fin 2) :=
  Formula.iExs (Fin 4) pairRankCodeWitness

theorem pairRankCodeWitness_realizes (M : MembershipModel) (source target : M.Carrier)
    (ranks : Fin 4 → M.Carrier) :
    pairRankCodeWitness.Realize (Sum.elim ![source, target] ranks) ↔
      IsKuratowskiPair M (ranks 0) (ranks 1) source ∧
        IsKuratowskiPair M (ranks 2) (ranks 3) target ∧
          IsPairRankBelow M (ranks 0) (ranks 1) (ranks 2) (ranks 3) := by
  have hleft : Sum.elim ![source, target] ranks ∘ pairRankLeftMap =
      ![ranks 0, ranks 1, source] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  have hright : Sum.elim ![source, target] ranks ∘ pairRankRightMap =
      ![ranks 2, ranks 3, target] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  have horder : Sum.elim ![source, target] ranks ∘ pairRankOrderMap =
      ![ranks 0, ranks 1, ranks 2, ranks 3] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i => exact Fin.elim0 i
  simp only [pairRankCodeWitness, Formula.realize_inf, Formula.realize_relabel]
  rw [hleft, hright, horder, NameFormula.kuratowskiPair_realizes,
    NameFormula.kuratowskiPair_realizes, pairRankBelowFormula_realizes]

def PairRankBelowCode (M : MembershipModel) (source target : M.Carrier) : Prop :=
  ∃ α β γ δ, IsKuratowskiPair M α β source ∧
    IsKuratowskiPair M γ δ target ∧ IsPairRankBelow M α β γ δ

def IsPairRankRelationCode (M : MembershipModel) (P R : M.Carrier) : Prop :=
  ∀ source target, M.mem source P → M.mem target P →
    (InternalRelation M R source target ↔ PairRankBelowCode M source target)

theorem pairRankCodeFormula_realizes (M : MembershipModel) (source target : M.Carrier) :
    pairRankCodeFormula.Realize ![source, target] ↔
      PairRankBelowCode M source target := by
  rw [pairRankCodeFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨ranks, hranks⟩
    exact ⟨ranks 0, ranks 1, ranks 2, ranks 3,
      (pairRankCodeWitness_realizes M source target ranks).mp hranks⟩
  · rintro ⟨α, β, γ, δ, hsource, htarget, hbelow⟩
    refine ⟨![α, β, γ, δ], ?_⟩
    exact (pairRankCodeWitness_realizes M source target ![α, β, γ, δ]).mpr
      ⟨hsource, htarget, hbelow⟩

def pairRankEdgePairMap : Fin 3 → Fin 2 ⊕ Fin 2 :=
  ![Sum.inr 0, Sum.inr 1, Sum.inl 1]

def pairRankEdgeCoordinatesMap : Fin 2 → Fin 2 ⊕ Fin 2 :=
  ![Sum.inr 0, Sum.inr 1]

noncomputable def pairRankEdgeWitness : Formula (Fin 2 ⊕ Fin 2) :=
  mem (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊓
    (mem (Term.var (Sum.inr 1)) (Term.var (Sum.inl 0)) ⊓
      (Formula.relabel pairRankEdgePairMap NameFormula.kuratowskiPair ⊓
        Formula.relabel pairRankEdgeCoordinatesMap pairRankCodeFormula))

noncomputable def pairRankEdgeFormula : Formula (Fin 2) :=
  Formula.iExs (Fin 2) pairRankEdgeWitness

theorem pairRankEdgeWitness_realizes (M : MembershipModel) (domain entry : M.Carrier)
    (values : Fin 2 → M.Carrier) :
    pairRankEdgeWitness.Realize (Sum.elim ![domain, entry] values) ↔
      M.mem (values 0) domain ∧ M.mem (values 1) domain ∧
        IsKuratowskiPair M (values 0) (values 1) entry ∧
          PairRankBelowCode M (values 0) (values 1) := by
  have hpair : Sum.elim ![domain, entry] values ∘ pairRankEdgePairMap =
      ![values 0, values 1, entry] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  have hcoords : Sum.elim ![domain, entry] values ∘ pairRankEdgeCoordinatesMap =
      ![values 0, values 1] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
  simp only [pairRankEdgeWitness, Formula.realize_inf, Formula.realize_relabel]
  rw [hpair, NameFormula.kuratowskiPair_realizes, hcoords, pairRankCodeFormula_realizes]
  simp [mem, MembershipModel.relMap_membership]

theorem pairRankEdgeFormula_realizes (M : MembershipModel) (domain entry : M.Carrier) :
    pairRankEdgeFormula.Realize ![domain, entry] ↔
      ∃ source target, M.mem source domain ∧ M.mem target domain ∧
        IsKuratowskiPair M source target entry ∧ PairRankBelowCode M source target := by
  rw [pairRankEdgeFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨values, hvalues⟩
    exact ⟨values 0, values 1,
      (pairRankEdgeWitness_realizes M domain entry values).mp hvalues⟩
  · rintro ⟨source, target, hs, ht, hpair, hbelow⟩
    refine ⟨![source, target], ?_⟩
    exact (pairRankEdgeWitness_realizes M domain entry ![source, target]).mpr
      (by simpa using And.intro hs (And.intro ht (And.intro hpair hbelow)))

theorem pairRankEdgeFormula_realizesBounded (Z : ZFCModel)
    (domain entry : Z.1.Carrier) :
    Z.1.realizesBounded (NameRankFormula.asBounded pairRankEdgeFormula)
      (Fin.snoc ![domain] entry) ↔
      ∃ source target, Z.1.mem source domain ∧ Z.1.mem target domain ∧
        IsKuratowskiPair Z.1 source target entry ∧ PairRankBelowCode Z.1 source target := by
  have hindex : Fin.snoc ![domain] entry = ![domain, entry] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
  change (NameRankFormula.asBounded pairRankEdgeFormula).Realize
    (fun e => nomatch e) (Fin.snoc ![domain] entry) ↔ _
  exact (NameRankFormula.realize_asBounded pairRankEdgeFormula Z.1
    (Fin.snoc ![domain] entry)).trans (by
      rw [hindex]
      exact pairRankEdgeFormula_realizes Z.1 domain entry)

/-- Separation codes the multiset rank-decrease relation on a set of Kuratowski-coded rank
pairs. Internal well-foundedness of this specific relation is a separate proof obligation. -/
theorem zfcModel_pairRankRelationCode (Z : ZFCModel) (P : Z.1.Carrier) :
    ∃ R, IsPairRankRelationCode Z.1 P R := by
  obtain ⟨product, hproduct⟩ := zfcModel_kuratowskiProduct Z P
  obtain ⟨R, hR⟩ := Z.2.separation
    (φ := NameRankFormula.asBounded pairRankEdgeFormula) (params := ![P]) product
  refine ⟨R, ?_⟩
  intro source target hsource htarget
  change (∃ entry, Z.1.mem entry R ∧ IsKuratowskiPair Z.1 source target entry) ↔
    PairRankBelowCode Z.1 source target
  constructor
  · rintro ⟨entry, hentry, hpair⟩
    obtain ⟨source', target', hs', ht', hpair', hbelow⟩ :=
      (pairRankEdgeFormula_realizesBounded Z P entry).mp ((hR entry).mp hentry).2
    obtain ⟨hsourceEq, htargetEq⟩ :=
      NameRankFormula.zfcModel_kuratowskiPair_injective Z hpair' hpair
    subst source'
    subst target'
    exact hbelow
  · intro hbelow
    obtain ⟨entry, hpair⟩ :=
      NameRankFormula.zfcModel_kuratowskiPair_exists Z source target
    have hentryProduct : Z.1.mem entry product :=
      (hproduct entry).2 ⟨source, target, hsource, htarget, hpair⟩
    have hentry : Z.1.mem entry R := (hR entry).2
      ⟨hentryProduct,
        (pairRankEdgeFormula_realizesBounded Z P entry).mpr
          ⟨source, target, hsource, htarget, hpair, hbelow⟩⟩
    exact ⟨entry, hentry, hpair⟩

theorem pairRankBelowCode_coordinates (Z : ZFCModel)
    {source target α β γ δ : Z.1.Carrier}
    (hsource : IsKuratowskiPair Z.1 α β source)
    (htarget : IsKuratowskiPair Z.1 γ δ target)
    (hbelow : PairRankBelowCode Z.1 source target) :
    IsPairRankBelow Z.1 α β γ δ := by
  rcases hbelow with ⟨α', β', γ', δ', hsource', htarget', horder⟩
  obtain ⟨hα, hβ⟩ :=
    NameRankFormula.zfcModel_kuratowskiPair_injective Z hsource' hsource
  obtain ⟨hγ, hδ⟩ :=
    NameRankFormula.zfcModel_kuratowskiPair_injective Z htarget' htarget
  subst α'
  subst β'
  subst γ'
  subst δ'
  exact horder

theorem pairRankBelow_swapTarget {M : MembershipModel} {α β γ δ : M.Carrier}
    (hbelow : IsPairRankBelow M α β γ δ) : IsPairRankBelow M α β δ γ := by
  rcases hbelow with hdirect | hswap
  · exact Or.inr hdirect
  · exact Or.inl hswap

/-- `R` is well-founded as seen by `M`: every nonempty subset of `P` represented by an element
of `M` has an `R`-minimal member. This does not assert external well-foundedness of `M.mem` or
of the relation decoded from `R`. -/
def IsInternallyWellFounded (M : MembershipModel) (P R : M.Carrier) : Prop :=
  ∀ D, (∀ x, M.mem x D → M.mem x P) →
    (∃ x, M.mem x D) →
    ∃ x, M.mem x D ∧ ∀ y, M.mem y D → ¬ InternalRelation M R y x
/-- Internal well-foundedness transfers to a subrelation on the same coded domain. -/
theorem isInternallyWellFounded_of_subrelation {M : MembershipModel} {P R S : M.Carrier}
    (hS : IsInternallyWellFounded M P S)
    (hSub : ∀ x y, InternalRelation M R x y → InternalRelation M S x y) :
    IsInternallyWellFounded M P R := by
  intro D hDP hD
  obtain ⟨x, hx, hMinimal⟩ := hS D hDP hD
  refine ⟨x, hx, ?_⟩
  intro y hy hR
  exact hMinimal y hy (hSub y x hR)

/-- `R` codes membership on the set `P` using Kuratowski pair entries. -/
def IsMembershipRelationCode (M : MembershipModel) (P R : M.Carrier) : Prop :=
  ∀ x y, M.mem x P → M.mem y P →
    (InternalRelation M R x y ↔ M.mem x y)

/-- Separation constructs the membership relation restricted to any carrier set. -/
theorem zfcModel_membershipRelationCode (Z : ZFCModel) (P : Z.1.Carrier) :
    ∃ R, IsMembershipRelationCode Z.1 P R := by
  obtain ⟨product, hproduct⟩ := zfcModel_kuratowskiProduct Z P
  obtain ⟨R, hR⟩ := Z.2.separation
    (φ := NameRankFormula.asBounded membershipEdgeFormula) (params := ![P]) product
  refine ⟨R, ?_⟩
  intro x y hxP hyP
  change (∃ entry, Z.1.mem entry R ∧ IsKuratowskiPair Z.1 x y entry) ↔ Z.1.mem x y
  constructor
  · rintro ⟨entry, hentry, hpair⟩
    have hsep := (hR entry).mp hentry
    obtain ⟨x', y', hx', hy', hxy', hpair'⟩ :=
      (membershipEdgeFormula_realizesBounded Z P entry).mp hsep.2
    obtain ⟨hxEq, hyEq⟩ := NameRankFormula.zfcModel_kuratowskiPair_injective Z hpair' hpair
    simpa [hxEq, hyEq] using hxy'
  · intro hxy
    obtain ⟨entry, hpair⟩ := NameRankFormula.zfcModel_kuratowskiPair_exists Z x y
    have hentryProduct : Z.1.mem entry product :=
      (hproduct entry).2 ⟨x, y, hxP, hyP, hpair⟩
    have hentry : Z.1.mem entry R := (hR entry).2
      ⟨hentryProduct,
        (membershipEdgeFormula_realizesBounded Z P entry).mpr ⟨x, y, hxP, hyP, hxy, hpair⟩⟩
    exact ⟨entry, hentry, hpair⟩

/-- Foundation proves internal well-foundedness of the membership relation on every coded set.
The conclusion uses only subsets represented in the model and makes no external well-foundedness
claim about the membership structure. -/
theorem zfcModel_membershipRelation_internallyWellFounded (Z : ZFCModel)
    (P R : Z.1.Carrier) (hR : IsMembershipRelationCode Z.1 P R) :
    IsInternallyWellFounded Z.1 P R := by
  intro D hDP hD
  obtain ⟨x, hxD, hminimal⟩ := Z.2.foundation D hD
  refine ⟨x, hxD, ?_⟩
  intro y hyD hrel
  have hyx : Z.1.mem y x :=
    (hR y x (hDP y hyD) (hDP x hxD)).mp hrel
  exact hminimal y hyx hyD

/-- A pair code contains the coordinate `x` in either position. -/
def pairContainsCoordinateMapLeft : Fin 3 → Fin 2 ⊕ Fin 1 :=
  ![Sum.inl 0, Sum.inr 0, Sum.inl 1]

def pairContainsCoordinateMapRight : Fin 3 → Fin 2 ⊕ Fin 1 :=
  ![Sum.inr 0, Sum.inl 0, Sum.inl 1]

noncomputable def pairContainsCoordinateBody : Formula (Fin 2 ⊕ Fin 1) :=
  Formula.relabel pairContainsCoordinateMapLeft NameFormula.kuratowskiPair ⊔
    Formula.relabel pairContainsCoordinateMapRight NameFormula.kuratowskiPair

noncomputable def pairContainsCoordinateFormula : Formula (Fin 2) :=
  Formula.iExs (Fin 1) pairContainsCoordinateBody

def PairContainsCoordinate (M : MembershipModel) (α pair : M.Carrier) : Prop :=
  ∃ β, IsKuratowskiPair M α β pair ∨ IsKuratowskiPair M β α pair

theorem pairContainsCoordinateBody_realizes (M : MembershipModel) (α pair β : M.Carrier) :
    pairContainsCoordinateBody.Realize (Sum.elim ![α, pair] ![β]) ↔
      (IsKuratowskiPair M α β pair ∨ IsKuratowskiPair M β α pair) := by
  have hleft : Sum.elim ![α, pair] ![β] ∘ pairContainsCoordinateMapLeft =
      ![α, β, pair] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  have hright : Sum.elim ![α, pair] ![β] ∘ pairContainsCoordinateMapRight =
      ![β, α, pair] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  simp only [pairContainsCoordinateBody, Formula.realize_sup, Formula.realize_relabel]
  rw [hleft, hright, NameFormula.kuratowskiPair_realizes,
    NameFormula.kuratowskiPair_realizes]

theorem pairContainsCoordinateFormula_realizes (M : MembershipModel)
    (α pair : M.Carrier) :
    pairContainsCoordinateFormula.Realize ![α, pair] ↔ PairContainsCoordinate M α pair := by
  rw [pairContainsCoordinateFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨values, hvalues⟩
    have hindex : values = ![values 0] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
    rw [hindex] at hvalues
    exact ⟨values 0, (pairContainsCoordinateBody_realizes M α pair (values 0)).mp hvalues⟩
  · rintro ⟨β, hβ⟩
    refine ⟨![β], ?_⟩
    exact (pairContainsCoordinateBody_realizes M α pair β).mpr hβ

theorem pairContainsCoordinateFormula_realizesBounded (Z : ZFCModel)
    (α pair : Z.1.Carrier) :
    Z.1.realizesBounded (NameRankFormula.asBounded pairContainsCoordinateFormula)
      (Fin.snoc ![α] pair) ↔ PairContainsCoordinate Z.1 α pair := by
  have hindex : Fin.snoc ![α] pair = ![α, pair] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
  change (NameRankFormula.asBounded pairContainsCoordinateFormula).Realize
    (fun e => nomatch e) (Fin.snoc ![α] pair) ↔ _
  exact (NameRankFormula.realize_asBounded pairContainsCoordinateFormula Z.1
    (Fin.snoc ![α] pair)).trans (by
      rw [hindex]
      exact pairContainsCoordinateFormula_realizes Z.1 α pair)

/-- Separation selects the members of a set-coded pair domain which contain a chosen
coordinate. -/
theorem zfcModel_pairContainsCoordinateSubset (Z : ZFCModel)
    (D α : Z.1.Carrier) :
    ∃ F, ∀ pair, Z.1.mem pair F ↔
      Z.1.mem pair D ∧ PairContainsCoordinate Z.1 α pair := by
  obtain ⟨F, hF⟩ := Z.2.separation
    (φ := NameRankFormula.asBounded pairContainsCoordinateFormula) (params := ![α]) D
  refine ⟨F, ?_⟩
  intro pair
  constructor
  · intro hmem
    have hsep := (hF pair).mp hmem
    exact ⟨hsep.1, (pairContainsCoordinateFormula_realizesBounded Z α pair).mp hsep.2⟩
  · rintro ⟨hD, hcoordinate⟩
    exact (hF pair).2 ⟨hD,
      (pairContainsCoordinateFormula_realizesBounded Z α pair).mpr hcoordinate⟩

noncomputable def notEqualFormula : Formula (Fin 2) :=
  (Term.equal (Term.var 0) (Term.var 1)).not

theorem notEqualFormula_realizes (M : MembershipModel) (α x : M.Carrier) :
    notEqualFormula.Realize ![α, x] ↔ x ≠ α := by
  simp [notEqualFormula, eq_comm]

theorem notEqualFormula_realizesBounded (Z : ZFCModel) (α x : Z.1.Carrier) :
    Z.1.realizesBounded (NameRankFormula.asBounded notEqualFormula)
      (Fin.snoc ![α] x) ↔ x ≠ α := by
  have hindex : Fin.snoc ![α] x = ![α, x] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
  change (NameRankFormula.asBounded notEqualFormula).Realize
    (fun e => nomatch e) (Fin.snoc ![α] x) ↔ _
  exact (NameRankFormula.realize_asBounded notEqualFormula Z.1
    (Fin.snoc ![α] x)).trans (by
      rw [hindex]
      exact notEqualFormula_realizes Z.1 α x)

/-- Separation removes a designated coordinate from a coded set. -/
theorem zfcModel_removeCoordinate (Z : ZFCModel) (C α : Z.1.Carrier) :
    ∃ B, ∀ x, Z.1.mem x B ↔ Z.1.mem x C ∧ x ≠ α := by
  obtain ⟨B, hB⟩ := Z.2.separation
    (φ := NameRankFormula.asBounded notEqualFormula) (params := ![α]) C
  refine ⟨B, ?_⟩
  intro x
  constructor
  · intro h
    obtain ⟨hC, hformula⟩ := (hB x).mp h
    exact ⟨hC, (notEqualFormula_realizesBounded Z α x).mp hformula⟩
  · rintro ⟨hC, hne⟩
    exact (hB x).2 ⟨hC, (notEqualFormula_realizesBounded Z α x).mpr hne⟩

theorem kuratowskiPair_doubleUnionCoordinates (M : MembershipModel)
    (a b pair x : M.Carrier) (hpair : IsKuratowskiPair M a b pair) :
    (∃ sub, M.mem sub pair ∧ M.mem x sub) ↔ x = a ∨ x = b := by
  rcases hpair with ⟨singleton, unorderedPair, hsingleton, hunordered, hmembers⟩
  constructor
  · rintro ⟨sub, hsub, hx⟩
    rcases (hmembers sub).1 hsub with hs | hu
    · subst sub
      exact Or.inl ((hsingleton x).1 hx)
    · subst sub
      exact (hunordered x).1 hx
  · intro hx
    rcases hx with hxa | hxb
    · rw [hxa]
      exact ⟨singleton, (hmembers singleton).2 (Or.inl rfl),
        (hsingleton a).2 rfl⟩
    · rw [hxb]
      exact ⟨unorderedPair, (hmembers unorderedPair).2 (Or.inr rfl),
        (hunordered b).2 (Or.inr rfl)⟩

/-- The union of the union of a set of ordered-pair codes contains exactly the coordinates of
those pairs. -/
theorem zfcModel_doubleUnion_pairCoordinates (Z : ZFCModel) (D : Z.1.Carrier)
    (pairEntry : ∀ pair, Z.1.mem pair D →
      ∃ α β, IsKuratowskiPair Z.1 α β pair) :
    ∃ C, ∀ x, Z.1.mem x C ↔
      ∃ pair α β, Z.1.mem pair D ∧ IsKuratowskiPair Z.1 α β pair ∧
        (x = α ∨ x = β) := by
  obtain ⟨u, hu⟩ := Z.2.union D
  obtain ⟨C, hC⟩ := Z.2.union u
  have hdouble : ∀ x, Z.1.mem x C ↔
      ∃ pair sub, Z.1.mem pair D ∧ Z.1.mem sub pair ∧ Z.1.mem x sub := by
    intro x
    rw [hC x]
    constructor
    · rintro ⟨sub, hsubU, hxSub⟩
      obtain ⟨pair, hpD, hsub⟩ := (hu sub).mp hsubU
      exact ⟨pair, sub, hpD, hsub, hxSub⟩
    · rintro ⟨pair, sub, hpD, hsub, hxSub⟩
      exact ⟨sub, (hu sub).2 ⟨pair, hpD, hsub⟩, hxSub⟩
  refine ⟨C, ?_⟩
  intro x
  rw [hdouble x]
  constructor
  · rintro ⟨pair, sub, hpD, hsub, hxSub⟩
    obtain ⟨α, β, hpair⟩ := pairEntry pair hpD
    exact ⟨pair, α, β, hpD, hpair,
      (kuratowskiPair_doubleUnionCoordinates Z.1 α β pair x hpair).mp
        ⟨sub, hsub, hxSub⟩⟩
  · rintro ⟨pair, α, β, hpD, hpair, hx⟩
    obtain ⟨sub, hsub, hxSub⟩ :=
      (kuratowskiPair_doubleUnionCoordinates Z.1 α β pair x hpair).mpr hx
    exact ⟨pair, sub, hpD, hsub, hxSub⟩

/-- The multiset extension on two coordinates is internally well-founded on any set of
Kuratowski-coded pairs. The proof uses a Foundation minimum among all coordinates and then a
Foundation minimum in the fiber over that coordinate. It is independent of external
well-foundedness of the membership structure. -/
theorem zfcModel_pairRankRelation_internallyWellFounded (Z : ZFCModel)
    (P R : Z.1.Carrier) (hR : IsPairRankRelationCode Z.1 P R)
    (hPairDomain : ∀ pair, Z.1.mem pair P →
      ∃ α β, IsKuratowskiPair Z.1 α β pair) :
    IsInternallyWellFounded Z.1 P R := by
  classical
  intro D hDP hD
  have hPairD : ∀ pair, Z.1.mem pair D →
      ∃ α β, IsKuratowskiPair Z.1 α β pair := by
    intro pair hpair
    exact hPairDomain pair (hDP pair hpair)
  obtain ⟨coordinates, hcoordinates⟩ :=
    zfcModel_doubleUnion_pairCoordinates Z D hPairD
  obtain ⟨p0, hp0D⟩ := hD
  obtain ⟨a0, b0, hp0Pair⟩ := hPairD p0 hp0D
  have ha0Coordinates : Z.1.mem a0 coordinates :=
    (hcoordinates a0).2 ⟨p0, a0, b0, hp0D, hp0Pair, Or.inl rfl⟩
  obtain ⟨α, hαCoordinates, hαMinimal⟩ :=
    Z.2.foundation coordinates ⟨a0, ha0Coordinates⟩
  obtain ⟨alphaPair, hAlphaPair⟩ :=
    NameRankFormula.zfcModel_kuratowskiPair_exists Z α α
  have hWeakMinimal : ∀ z, Z.1.mem z coordinates →
      (z = α ∨ Z.1.mem z α) → z = α := by
    intro z hz hle
    rcases hle with heq | hmem
    · exact heq
    · exact False.elim (hαMinimal z hmem hz)
  by_cases hDiagonal : Z.1.mem alphaPair D
  · refine ⟨alphaPair, hDiagonal, ?_⟩
    intro q hqD hrel
    obtain ⟨c, d, hqPair⟩ := hPairD q hqD
    have hcCoordinates : Z.1.mem c coordinates :=
      (hcoordinates c).2 ⟨q, c, d, hqD, hqPair, Or.inl rfl⟩
    have hdCoordinates : Z.1.mem d coordinates :=
      (hcoordinates d).2 ⟨q, c, d, hqD, hqPair, Or.inr rfl⟩
    have hBelowCode := (hR q alphaPair (hDP q hqD)
      (hDP alphaPair hDiagonal)).mp hrel
    have hBelow := pairRankBelowCode_coordinates Z hqPair hAlphaPair hBelowCode
    rcases hBelow with hdirect | hswap
    · rcases hdirect with ⟨⟨hcLe, hdLe⟩, hstrict⟩
      rcases hstrict with hcStrict | hdStrict
      · exact hαMinimal c hcStrict hcCoordinates
      · exact hαMinimal d hdStrict hdCoordinates
    · rcases hswap with ⟨⟨hcLe, hdLe⟩, hstrict⟩
      rcases hstrict with hcStrict | hdStrict
      · exact hαMinimal c hcStrict hcCoordinates
      · exact hαMinimal d hdStrict hdCoordinates
  · obtain ⟨pα, aα, bα, hpαD, hpαPair, hαCoordinate⟩ :=
      (hcoordinates α).mp hαCoordinates
    obtain ⟨fiber, hfiber⟩ := zfcModel_pairContainsCoordinateSubset Z D α
    have hpαFiber : Z.1.mem pα fiber :=
      (hfiber pα).2 ⟨hpαD, by
        rcases hαCoordinate with hαa | hαb
        · refine ⟨bα, Or.inl ?_⟩
          rw [hαa]
          exact hpαPair
        · refine ⟨aα, Or.inr ?_⟩
          rw [hαb]
          exact hpαPair⟩
    have hPairFiber : ∀ pair, Z.1.mem pair fiber →
        ∃ a b, IsKuratowskiPair Z.1 a b pair := by
      intro pair hpair
      exact hPairD pair ((hfiber pair).mp hpair).1
    obtain ⟨fiberCoordinates, hfiberCoordinates⟩ :=
      zfcModel_doubleUnion_pairCoordinates Z fiber hPairFiber
    obtain ⟨partners, hpartners⟩ := zfcModel_removeCoordinate Z fiberCoordinates α
    have hNotDiagonal : ¬ (aα = α ∧ bα = α) := by
      intro hcoordsEq
      have hpαDiagonal : IsKuratowskiPair Z.1 α α pα := by
        simpa [hcoordsEq.1, hcoordsEq.2] using hpαPair
      have hpαEq :=
        NameRankFormula.zfcModel_kuratowskiPair_unique Z hpαDiagonal hAlphaPair
      subst pα
      exact hDiagonal hpαD
    let β₀ : Z.1.Carrier := if aα = α then bα else aα
    have hβ₀Ne : β₀ ≠ α := by
      by_cases ha : aα = α
      · simp [β₀, ha]
        intro hb
        exact hNotDiagonal ⟨ha, hb⟩
      · simpa [β₀, ha] using ha
    have hβ₀FiberCoordinates : Z.1.mem β₀ fiberCoordinates := by
      by_cases ha : aα = α
      · have hmem := (hfiberCoordinates bα).2
          ⟨pα, aα, bα, hpαFiber, hpαPair, Or.inr rfl⟩
        simpa [β₀, ha] using hmem
      · have hmem := (hfiberCoordinates aα).2
          ⟨pα, aα, bα, hpαFiber, hpαPair, Or.inl rfl⟩
        simpa [β₀, ha] using hmem
    have hβ₀Partners : Z.1.mem β₀ partners :=
      (hpartners β₀).2 ⟨hβ₀FiberCoordinates, hβ₀Ne⟩
    obtain ⟨β, hβPartners, hβMinimal⟩ :=
      Z.2.foundation partners ⟨β₀, hβ₀Partners⟩
    have hβNe : β ≠ α := (hpartners β).mp hβPartners |>.2
    have hβFiberCoordinates := (hpartners β).mp hβPartners |>.1
    obtain ⟨pβ, aβ, bβ, hpβFiber, hpβPair, hβCoordinate⟩ :=
      (hfiberCoordinates β).mp hβFiberCoordinates
    have hpβData := (hfiber pβ).mp hpβFiber
    have hContainsAlpha := hpβData.2
    have hTargetOrientation :
        (aβ = α ∧ bβ = β) ∨ (aβ = β ∧ bβ = α) := by
      rcases hContainsAlpha with ⟨w, hw⟩
      · rcases hw with hLeft | hRight
        · obtain ⟨ha, hb⟩ :=
            NameRankFormula.zfcModel_kuratowskiPair_injective Z hLeft hpβPair
          have hβcase : β = aβ ∨ β = bβ := hβCoordinate
          rcases hβcase with hβa | hβb
          · exact False.elim (hβNe (hβa.trans ha.symm))
          · exact Or.inl ⟨ha.symm, hβb.symm⟩
        · obtain ⟨ha, hb⟩ :=
            NameRankFormula.zfcModel_kuratowskiPair_injective Z hRight hpβPair
          rcases hβCoordinate with hβa | hβb
          · exact Or.inr ⟨hβa.symm, hb.symm⟩
          · exact False.elim (hβNe (hβb.trans hb.symm))
    have hpβD : Z.1.mem pβ D := hpβData.1
    have hpβP : Z.1.mem pβ P := hDP pβ hpβD
    refine ⟨pβ, hpβD, ?_⟩
    intro q hqD hrel
    obtain ⟨c, d, hqPair⟩ := hPairD q hqD
    have hcCoordinates : Z.1.mem c coordinates :=
      (hcoordinates c).2 ⟨q, c, d, hqD, hqPair, Or.inl rfl⟩
    have hdCoordinates : Z.1.mem d coordinates :=
      (hcoordinates d).2 ⟨q, c, d, hqD, hqPair, Or.inr rfl⟩
    have hBelowCode := (hR q pβ (hDP q hqD) hpβP).mp hrel
    have hBelowRaw := pairRankBelowCode_coordinates Z hqPair hpβPair hBelowCode
    have hBelow : IsPairRankBelow Z.1 c d α β := by
      rcases hTargetOrientation with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · simpa [ha, hb] using hBelowRaw
      · simpa [ha, hb] using pairRankBelow_swapTarget hBelowRaw
    rcases hBelow with hdirect | hswap
    · rcases hdirect with ⟨⟨hcLe, hdLe⟩, hstrict⟩
      have hcEq := hWeakMinimal c hcCoordinates hcLe
      rcases hstrict with hcStrict | hdStrict
      · exact hαMinimal c hcStrict hcCoordinates
      · by_cases hdEq : d = α
        · have hqDiagonal : IsKuratowskiPair Z.1 α α q := by
            simpa [hcEq, hdEq] using hqPair
          have hqEq :=
            NameRankFormula.zfcModel_kuratowskiPair_unique Z hqDiagonal hAlphaPair
          subst q
          exact hDiagonal hqD
        · have hqContains : PairContainsCoordinate Z.1 α q :=
            ⟨d, Or.inl (by simpa [hcEq] using hqPair)⟩
          have hqFiber : Z.1.mem q fiber :=
            (hfiber q).2 ⟨hqD, hqContains⟩
          have hdFiberCoordinates : Z.1.mem d fiberCoordinates :=
            (hfiberCoordinates d).2 ⟨q, c, d, hqFiber, hqPair, Or.inr rfl⟩
          have hdPartners : Z.1.mem d partners :=
            (hpartners d).2 ⟨hdFiberCoordinates, hdEq⟩
          exact hβMinimal d hdStrict hdPartners
    · rcases hswap with ⟨⟨hcLe, hdLe⟩, hstrict⟩
      have hdEq := hWeakMinimal d hdCoordinates hdLe
      rcases hstrict with hcStrict | hdStrict
      · by_cases hcEq : c = α
        · have hqDiagonal : IsKuratowskiPair Z.1 α α q := by
            simpa [hcEq, hdEq] using hqPair
          have hqEq :=
            NameRankFormula.zfcModel_kuratowskiPair_unique Z hqDiagonal hAlphaPair
          subst q
          exact hDiagonal hqD
        · have hqContains : PairContainsCoordinate Z.1 α q :=
            ⟨c, Or.inr (by simpa [hdEq] using hqPair)⟩
          have hqFiber : Z.1.mem q fiber :=
            (hfiber q).2 ⟨hqD, hqContains⟩
          have hcFiberCoordinates : Z.1.mem c fiberCoordinates :=
            (hfiberCoordinates c).2 ⟨q, c, d, hqFiber, hqPair, Or.inl rfl⟩
          have hcPartners : Z.1.mem c partners :=
            (hpartners c).2 ⟨hcFiberCoordinates, hcEq⟩
          exact hβMinimal c hcStrict hcPartners
      · exact hαMinimal d hdStrict hdCoordinates

/-! ### Replacement images of internal name ranks -/

/-- Replacement image for a formula with one fixed model parameter. The input formula has free
variables `(parameter, x, y)` and uniquely assigns an output `y` to each `x` in the domain. -/
theorem zfcModel_replacementImageWithParameter (Z : ZFCModel)
    (φ : Formula (Fin 3)) (parameter domain : Z.1.Carrier)
    (uniqueValue : ∀ x, Z.1.mem x domain →
      ∃! y, φ.Realize ![parameter, x, y]) :
    ∃ image, ∀ y, Z.1.mem y image ↔
      ∃ x, Z.1.mem x domain ∧ φ.Realize ![parameter, x, y] := by
  have hreal : ∀ x y, Z.1.realizesBounded (NameRankFormula.asBounded φ)
      (Fin.snoc (Fin.snoc ![parameter] x) y) ↔ φ.Realize ![parameter, x, y] := by
    intro x y
    change (NameRankFormula.asBounded φ).Realize (fun e => nomatch e)
      (Fin.snoc (Fin.snoc ![parameter] x) y) ↔ _
    have hindex : Fin.snoc (Fin.snoc ![parameter] x) y = ![parameter, x, y] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i => exact Fin.elim0 i
    exact (NameRankFormula.realize_asBounded φ Z.1
      (Fin.snoc (Fin.snoc ![parameter] x) y)).trans (by rw [hindex])
  obtain ⟨image, himage⟩ := Z.2.replacement
    (φ := NameRankFormula.asBounded φ) (params := ![parameter]) domain (by
      intro x hx
      obtain ⟨y, hy, hyUnique⟩ := uniqueValue x hx
      refine ⟨y, (hreal x y).mpr hy, ?_⟩
      intro y' hy'
      exact hyUnique y' ((hreal x y').mp hy'))
  refine ⟨image, ?_⟩
  intro y
  rw [himage y]
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, hx, (hreal x y).mp hy⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, hx, (hreal x y).mpr hy⟩

/-- Replacement collects the unique ranks assigned to the members of a name domain by a supplied
internal rank graph. -/
theorem zfcModel_nameRankRange (Z : ZFCModel) (nameDomain rankGraph : Z.1.Carrier)
    (hRankGraph : IsInternalNameRankGraph Z.1 nameDomain rankGraph) :
    ∃ ranks, ∀ rank, Z.1.mem rank ranks ↔
      ∃ name, Z.1.mem name nameDomain ∧ HasInternalNameRank Z.1 rankGraph name rank := by
  have hUnique : ∀ name, Z.1.mem name nameDomain →
      ∃! rank, NameRankFormula.hasRank.Realize ![rankGraph, name, rank] := by
    intro name hname
    obtain ⟨rank, hrank, hunique⟩ := hRankGraph.2 name hname
    refine ⟨rank, (NameRankFormula.hasRank_realizes Z.1 rankGraph name rank).2 hrank, ?_⟩
    intro rank' hrank'
    exact hunique rank' ((NameRankFormula.hasRank_realizes Z.1 rankGraph name rank').mp hrank')
  obtain ⟨ranks, hranks⟩ := zfcModel_replacementImageWithParameter Z
    NameRankFormula.hasRank rankGraph nameDomain hUnique
  refine ⟨ranks, ?_⟩
  intro rank
  rw [hranks rank]
  constructor
  · rintro ⟨name, hname, hreal⟩
    exact ⟨name, hname,
      (NameRankFormula.hasRank_realizes Z.1 rankGraph name rank).mp hreal⟩
  · rintro ⟨name, hname, hrank⟩
    exact ⟨name, hname,
      (NameRankFormula.hasRank_realizes Z.1 rankGraph name rank).mpr hrank⟩

/-- Replacement image for any finite tuple of fixed parameters. The formula's two last free
variables are the input and output of the uniquely defined value relation. -/
theorem zfcModel_replacementImageWithParams {n : ℕ} (Z : ZFCModel)
    (φ : Formula (Fin (n + 2))) (params : Fin n → Z.1.Carrier)
    (domain : Z.1.Carrier)
    (uniqueValue : ∀ x, Z.1.mem x domain →
      ∃! y, φ.Realize (Fin.snoc (Fin.snoc params x) y)) :
    ∃ image, ∀ y, Z.1.mem y image ↔
      ∃ x, Z.1.mem x domain ∧ φ.Realize (Fin.snoc (Fin.snoc params x) y) := by
  have hreal : ∀ x y, Z.1.realizesBounded (NameRankFormula.asBounded φ)
      (Fin.snoc (Fin.snoc params x) y) ↔
      φ.Realize (Fin.snoc (Fin.snoc params x) y) := by
    intro x y
    change (NameRankFormula.asBounded φ).Realize (fun e => nomatch e)
      (Fin.snoc (Fin.snoc params x) y) ↔ _
    exact NameRankFormula.realize_asBounded φ Z.1 (Fin.snoc (Fin.snoc params x) y)
  obtain ⟨image, himage⟩ := Z.2.replacement
    (φ := NameRankFormula.asBounded φ) (params := params) domain (by
      intro x hx
      obtain ⟨y, hy, hyUnique⟩ := uniqueValue x hx
      refine ⟨y, (hreal x y).mpr hy, ?_⟩
      intro y' hy'
      exact hyUnique y' ((hreal x y').mp hy'))
  refine ⟨image, ?_⟩
  intro y
  rw [himage y]
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, hx, (hreal x y).mp hy⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, hx, (hreal x y).mpr hy⟩

def crossPairMap : Fin 3 → Fin 3 ⊕ Fin 2 :=
  ![Sum.inr 0, Sum.inr 1, Sum.inl 2]

noncomputable def crossPairWitness : Formula (Fin 3 ⊕ Fin 2) :=
  mem (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊓
    (mem (Term.var (Sum.inr 1)) (Term.var (Sum.inl 1)) ⊓
      Formula.relabel crossPairMap NameFormula.kuratowskiPair)

noncomputable def crossPairFormula : Formula (Fin 3) :=
  Formula.iExs (Fin 2) crossPairWitness

theorem crossPairWitness_realizes (M : MembershipModel) (left right pair : M.Carrier)
    (values : Fin 2 → M.Carrier) :
    crossPairWitness.Realize (Sum.elim ![left, right, pair] values) ↔
      M.mem (values 0) left ∧ M.mem (values 1) right ∧
        IsKuratowskiPair M (values 0) (values 1) pair := by
  have hmap : Sum.elim ![left, right, pair] values ∘ crossPairMap =
      ![values 0, values 1, pair] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  simp only [crossPairWitness, Formula.realize_inf, Formula.realize_relabel]
  rw [hmap, NameFormula.kuratowskiPair_realizes]
  simp [mem, MembershipModel.relMap_membership]

theorem crossPairFormula_realizes (M : MembershipModel) (left right pair : M.Carrier) :
    crossPairFormula.Realize ![left, right, pair] ↔
      ∃ x y, M.mem x left ∧ M.mem y right ∧ IsKuratowskiPair M x y pair := by
  rw [crossPairFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨values, hvalues⟩
    exact ⟨values 0, values 1,
      (crossPairWitness_realizes M left right pair values).mp hvalues⟩
  · rintro ⟨x, y, hx, hy, hpair⟩
    refine ⟨![x, y], ?_⟩
    exact (crossPairWitness_realizes M left right pair ![x, y]).mpr
      (by simpa using And.intro hx (And.intro hy hpair))

theorem crossPairFormula_realizesBounded (Z : ZFCModel)
    (left right pair : Z.1.Carrier) :
    Z.1.realizesBounded (NameRankFormula.asBounded crossPairFormula)
      (Fin.snoc ![left, right] pair) ↔
      ∃ x y, Z.1.mem x left ∧ Z.1.mem y right ∧ IsKuratowskiPair Z.1 x y pair := by
  have hindex : Fin.snoc ![left, right] pair = ![left, right, pair] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  change (NameRankFormula.asBounded crossPairFormula).Realize (fun e => nomatch e)
    (Fin.snoc ![left, right] pair) ↔ _
  exact (NameRankFormula.realize_asBounded crossPairFormula Z.1
      (Fin.snoc ![left, right] pair)).trans (by
    rw [hindex]
    exact crossPairFormula_realizes Z.1 left right pair)

/-- Separation constructs the coded Cartesian product of two possibly distinct internal sets.
The union of the two factors supplies the power-set bound for all Kuratowski pairs. -/
theorem zfcModel_kuratowskiCrossProduct (Z : ZFCModel)
    (left right : Z.1.Carrier) :
    ∃ product, ∀ pair, Z.1.mem pair product ↔
      ∃ x y, Z.1.mem x left ∧ Z.1.mem y right ∧
        IsKuratowskiPair Z.1 x y pair := by
  obtain ⟨factors, hFactors⟩ := Z.2.pairing left right
  obtain ⟨bound, hBound⟩ := Z.2.union factors
  have hLeftBound : ∀ x, Z.1.mem x left → Z.1.mem x bound := by
    intro x hx
    exact (hBound x).2 ⟨left, (hFactors left).2 (Or.inl rfl), hx⟩
  have hRightBound : ∀ y, Z.1.mem y right → Z.1.mem y bound := by
    intro y hy
    exact (hBound y).2 ⟨right, (hFactors right).2 (Or.inr rfl), hy⟩
  obtain ⟨square, hSquare⟩ := zfcModel_kuratowskiProduct Z bound
  obtain ⟨product, hProduct⟩ := Z.2.separation
    (φ := NameRankFormula.asBounded crossPairFormula)
    (params := ![left, right]) square
  refine ⟨product, ?_⟩
  intro pair
  constructor
  · intro hmem
    have hsep := (hProduct pair).mp hmem
    exact (crossPairFormula_realizesBounded Z left right pair).mp hsep.2
  · rintro ⟨x, y, hx, hy, hpair⟩
    have hmemSquare := (hSquare pair).2
      ⟨x, y, hLeftBound x hx, hRightBound y hy, hpair⟩
    exact (hProduct pair).2 ⟨hmemSquare,
      (crossPairFormula_realizesBounded Z left right pair).mpr
        ⟨x, y, hx, hy, hpair⟩⟩

def namePairRankInputMap : Fin 3 → Fin 3 ⊕ Fin 4 :=
  ![Sum.inr 0, Sum.inr 1, Sum.inl 1]

def namePairRankOutputMap : Fin 3 → Fin 3 ⊕ Fin 4 :=
  ![Sum.inr 2, Sum.inr 3, Sum.inl 2]

def namePairRankLeftMap : Fin 3 → Fin 3 ⊕ Fin 4 :=
  ![Sum.inl 0, Sum.inr 0, Sum.inr 2]

def namePairRankRightMap : Fin 3 → Fin 3 ⊕ Fin 4 :=
  ![Sum.inl 0, Sum.inr 1, Sum.inr 3]

/-- With free variables `(rankGraph, namePair, rankPair)`, this formula says the output pair
contains the unique ranks of the two names coded by the input pair. -/
noncomputable def namePairRankWitness : Formula (Fin 3 ⊕ Fin 4) :=
  Formula.relabel namePairRankInputMap NameFormula.kuratowskiPair ⊓
    (Formula.relabel namePairRankOutputMap NameFormula.kuratowskiPair ⊓
      ((NameRankFormula.hasRank.relabel namePairRankLeftMap) ⊓
        NameRankFormula.hasRank.relabel namePairRankRightMap))

noncomputable def namePairRankFormula : Formula (Fin 3) :=
  Formula.iExs (Fin 4) namePairRankWitness

theorem namePairRankWitness_realizes (M : MembershipModel)
    (rankGraph namePair rankPair : M.Carrier) (values : Fin 4 → M.Carrier) :
    namePairRankWitness.Realize (Sum.elim ![rankGraph, namePair, rankPair] values) ↔
      IsKuratowskiPair M (values 0) (values 1) namePair ∧
      IsKuratowskiPair M (values 2) (values 3) rankPair ∧
      HasInternalNameRank M rankGraph (values 0) (values 2) ∧
      HasInternalNameRank M rankGraph (values 1) (values 3) := by
  let assignment := Sum.elim ![rankGraph, namePair, rankPair] values
  have hinput : (NameFormula.kuratowskiPair.relabel namePairRankInputMap).Realize
      assignment ↔ IsKuratowskiPair M (values 0) (values 1) namePair := by
    rw [Formula.realize_relabel]
    have hmap : assignment ∘ namePairRankInputMap = ![values 0, values 1, namePair] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i => exact Fin.elim0 i
    rw [hmap, NameFormula.kuratowskiPair_realizes]
  have houtput : (NameFormula.kuratowskiPair.relabel namePairRankOutputMap).Realize
      assignment ↔ IsKuratowskiPair M (values 2) (values 3) rankPair := by
    rw [Formula.realize_relabel]
    have hmap : assignment ∘ namePairRankOutputMap = ![values 2, values 3, rankPair] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i => exact Fin.elim0 i
    rw [hmap, NameFormula.kuratowskiPair_realizes]
  have hleft : (NameRankFormula.hasRank.relabel namePairRankLeftMap).Realize
      assignment ↔ HasInternalNameRank M rankGraph (values 0) (values 2) := by
    rw [Formula.realize_relabel]
    have hmap : assignment ∘ namePairRankLeftMap = ![rankGraph, values 0, values 2] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i => exact Fin.elim0 i
    rw [hmap, NameRankFormula.hasRank_realizes]
  have hright : (NameRankFormula.hasRank.relabel namePairRankRightMap).Realize
      assignment ↔ HasInternalNameRank M rankGraph (values 1) (values 3) := by
    rw [Formula.realize_relabel]
    have hmap : assignment ∘ namePairRankRightMap = ![rankGraph, values 1, values 3] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i => exact Fin.elim0 i
    rw [hmap, NameRankFormula.hasRank_realizes]
  simp only [namePairRankWitness, Formula.realize_inf]
  rw [hinput, houtput, hleft, hright]

theorem namePairRankFormula_realizes (M : MembershipModel)
    (rankGraph namePair rankPair : M.Carrier) :
    namePairRankFormula.Realize ![rankGraph, namePair, rankPair] ↔
      ∃ leftName rightName leftRank rightRank,
        IsKuratowskiPair M leftName rightName namePair ∧
        IsKuratowskiPair M leftRank rightRank rankPair ∧
        HasInternalNameRank M rankGraph leftName leftRank ∧
        HasInternalNameRank M rankGraph rightName rightRank := by
  rw [namePairRankFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨values, hvalues⟩
    exact ⟨values 0, values 1, values 2, values 3,
      (namePairRankWitness_realizes M rankGraph namePair rankPair values).mp hvalues⟩
  · rintro ⟨leftName, rightName, leftRank, rightRank,
      hnamePair, hrankPair, hleftRank, hrightRank⟩
    refine ⟨![leftName, rightName, leftRank, rightRank], ?_⟩
    exact (namePairRankWitness_realizes M rankGraph namePair rankPair
      ![leftName, rightName, leftRank, rightRank]).mpr
      ⟨hnamePair, hrankPair, hleftRank, hrightRank⟩

/-- A fixed internal rank graph assigns a unique rank-pair code to each coded pair of names. -/
theorem namePairRankFormula_unique (Z : ZFCModel)
    (nameDomain rankGraph namePair ranks ranks' : Z.1.Carrier)
    (hRankGraph : IsInternalNameRankGraph Z.1 nameDomain rankGraph)
    (hNamePair : ∃ leftName rightName,
      Z.1.mem leftName nameDomain ∧ Z.1.mem rightName nameDomain ∧
        IsKuratowskiPair Z.1 leftName rightName namePair)
    (hRanks : namePairRankFormula.Realize ![rankGraph, namePair, ranks])
    (hRanks' : namePairRankFormula.Realize ![rankGraph, namePair, ranks']) :
    ranks = ranks' := by
  obtain ⟨leftName, rightName, hleftName, hrightName, hnamePair⟩ := hNamePair
  obtain ⟨leftName₁, rightName₁, leftRank₁, rightRank₁,
    hnamePair₁, hrankPair₁, hleftRank₁, hrightRank₁⟩ :=
    (namePairRankFormula_realizes Z.1 rankGraph namePair ranks).mp hRanks
  obtain ⟨leftName₂, rightName₂, leftRank₂, rightRank₂,
    hnamePair₂, hrankPair₂, hleftRank₂, hrightRank₂⟩ :=
    (namePairRankFormula_realizes Z.1 rankGraph namePair ranks').mp hRanks'
  obtain ⟨hleftName₁, hrightName₁⟩ :=
    NameRankFormula.zfcModel_kuratowskiPair_injective Z hnamePair₁ hnamePair
  obtain ⟨hleftName₂, hrightName₂⟩ :=
    NameRankFormula.zfcModel_kuratowskiPair_injective Z hnamePair₂ hnamePair
  subst leftName₁
  subst rightName₁
  subst leftName₂
  subst rightName₂
  obtain ⟨_, _, hleftUnique⟩ := hRankGraph.2 leftName hleftName
  obtain ⟨_, _, hrightUnique⟩ := hRankGraph.2 rightName hrightName
  have hleftRankEq : leftRank₁ = leftRank₂ :=
    (hleftUnique leftRank₁ hleftRank₁).trans (hleftUnique leftRank₂ hleftRank₂).symm
  have hrightRankEq : rightRank₁ = rightRank₂ :=
    (hrightUnique rightRank₁ hrightRank₁).trans (hrightUnique rightRank₂ hrightRank₂).symm
  subst leftRank₂
  subst rightRank₂
  exact NameRankFormula.zfcModel_kuratowskiPair_unique Z hrankPair₁ hrankPair₂

/-- Replacement maps any coded set of name pairs to the corresponding set of rank-pair codes.
The graph is supplied; it is not constructed by this image theorem. -/
theorem zfcModel_namePairRankImage (Z : ZFCModel)
    (nameDomain rankGraph namePairs : Z.1.Carrier)
    (hRankGraph : IsInternalNameRankGraph Z.1 nameDomain rankGraph)
    (hNamePairs : ∀ pair, Z.1.mem pair namePairs →
      ∃ leftName rightName, Z.1.mem leftName nameDomain ∧
        Z.1.mem rightName nameDomain ∧ IsKuratowskiPair Z.1 leftName rightName pair) :
    ∃ rankPairs, ∀ rankPair, Z.1.mem rankPair rankPairs ↔
      ∃ namePair, Z.1.mem namePair namePairs ∧
        namePairRankFormula.Realize ![rankGraph, namePair, rankPair] := by
  have hUnique : ∀ namePair, Z.1.mem namePair namePairs →
      ∃! rankPair, namePairRankFormula.Realize ![rankGraph, namePair, rankPair] := by
    intro namePair hnamePair
    obtain ⟨leftName, rightName, hleftName, hrightName, hpair⟩ :=
      hNamePairs namePair hnamePair
    obtain ⟨leftRank, hleftRank, hleftUnique⟩ := hRankGraph.2 leftName hleftName
    obtain ⟨rightRank, hrightRank, hrightUnique⟩ := hRankGraph.2 rightName hrightName
    obtain ⟨rankPair, hrankPair⟩ :=
      NameRankFormula.zfcModel_kuratowskiPair_exists Z leftRank rightRank
    refine ⟨rankPair,
      (namePairRankFormula_realizes Z.1 rankGraph namePair rankPair).mpr
        ⟨leftName, rightName, leftRank, rightRank,
          hpair, hrankPair, hleftRank, hrightRank⟩, ?_⟩
    intro rankPair' hRankPair'
    obtain ⟨leftName', rightName', leftRank', rightRank', hpair', hrankPair',
      hleftRank', hrightRank'⟩ :=
      (namePairRankFormula_realizes Z.1 rankGraph namePair rankPair').mp hRankPair'
    obtain ⟨hleftNameEq, hrightNameEq⟩ :=
      NameRankFormula.zfcModel_kuratowskiPair_injective Z hpair' hpair
    subst leftName'
    subst rightName'
    have hleftRankEq := hleftUnique leftRank' hleftRank'
    have hrightRankEq := hrightUnique rightRank' hrightRank'
    subst leftRank'
    subst rightRank'
    exact NameRankFormula.zfcModel_kuratowskiPair_unique Z hrankPair' hrankPair
  obtain ⟨rankPairs, hRankPairs⟩ := zfcModel_replacementImageWithParameter Z
    namePairRankFormula rankGraph namePairs hUnique
  refine ⟨rankPairs, ?_⟩
  intro rankPair
  rw [hRankPairs rankPair]

/-- The relation on name-pair nodes obtained by comparing their unique image rank pairs. -/
def NamePairRankBelow (M : MembershipModel) (rankGraph source target : M.Carrier) : Prop :=
  ∃ sourceRanks targetRanks,
    namePairRankFormula.Realize ![rankGraph, source, sourceRanks] ∧
    namePairRankFormula.Realize ![rankGraph, target, targetRanks] ∧
    PairRankBelowCode M sourceRanks targetRanks

/-- A set code for the pullback of the rank-pair comparison to name-pair nodes. -/
def IsNamePairRankRelationCode (M : MembershipModel) (rankGraph namePairs R : M.Carrier) : Prop :=
  ∀ source target, M.mem source namePairs → M.mem target namePairs →
    (InternalRelation M R source target ↔ NamePairRankBelow M rankGraph source target)

def namePairRankEdgePairMap : Fin 3 → Fin 3 ⊕ Fin 4 :=
  ![Sum.inr 0, Sum.inr 1, Sum.inl 2]

def namePairRankEdgeSourceMap : Fin 3 → Fin 3 ⊕ Fin 4 :=
  ![Sum.inl 0, Sum.inr 0, Sum.inr 2]

def namePairRankEdgeTargetMap : Fin 3 → Fin 3 ⊕ Fin 4 :=
  ![Sum.inl 0, Sum.inr 1, Sum.inr 3]

def namePairRankEdgeOrderMap : Fin 2 → Fin 3 ⊕ Fin 4 :=
  ![Sum.inr 2, Sum.inr 3]

/-- Witness formula for a coded relation edge between two name-pair nodes. Free variables are
`(rankGraph, namePairs, edge)` and bound variables are source, target, and their rank pairs. -/
noncomputable def namePairRankEdgeWitness : Formula (Fin 3 ⊕ Fin 4) :=
  mem (Term.var (Sum.inr 0)) (Term.var (Sum.inl 1)) ⊓
    (mem (Term.var (Sum.inr 1)) (Term.var (Sum.inl 1)) ⊓
      (Formula.relabel namePairRankEdgePairMap NameFormula.kuratowskiPair ⊓
        ((namePairRankFormula.relabel namePairRankEdgeSourceMap) ⊓
          ((namePairRankFormula.relabel namePairRankEdgeTargetMap) ⊓
            Formula.relabel namePairRankEdgeOrderMap pairRankCodeFormula))))

noncomputable def namePairRankEdgeFormula : Formula (Fin 3) :=
  Formula.iExs (Fin 4) namePairRankEdgeWitness

theorem namePairRankEdgeWitness_realizes (M : MembershipModel)
    (rankGraph namePairs edge : M.Carrier) (values : Fin 4 → M.Carrier) :
    namePairRankEdgeWitness.Realize (Sum.elim ![rankGraph, namePairs, edge] values) ↔
      M.mem (values 0) namePairs ∧ M.mem (values 1) namePairs ∧
      IsKuratowskiPair M (values 0) (values 1) edge ∧
      namePairRankFormula.Realize ![rankGraph, values 0, values 2] ∧
      namePairRankFormula.Realize ![rankGraph, values 1, values 3] ∧
      pairRankCodeFormula.Realize ![values 2, values 3] := by
  let assignment := Sum.elim ![rankGraph, namePairs, edge] values
  have hsourceMem :
      (mem (Term.var (Sum.inr 0)) (Term.var (Sum.inl 1))).Realize assignment ↔
        M.mem (values 0) namePairs := by
    simp [mem, assignment, MembershipModel.relMap_membership]
  have htargetMem :
      (mem (Term.var (Sum.inr 1)) (Term.var (Sum.inl 1))).Realize assignment ↔
        M.mem (values 1) namePairs := by
    simp [mem, assignment, MembershipModel.relMap_membership]
  have hpair : (NameFormula.kuratowskiPair.relabel namePairRankEdgePairMap).Realize
      assignment ↔ IsKuratowskiPair M (values 0) (values 1) edge := by
    rw [Formula.realize_relabel]
    have hmap : assignment ∘ namePairRankEdgePairMap = ![values 0, values 1, edge] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i => exact Fin.elim0 i
    rw [hmap, NameFormula.kuratowskiPair_realizes]
  have hsourceRank : (namePairRankFormula.relabel namePairRankEdgeSourceMap).Realize
      assignment ↔ namePairRankFormula.Realize ![rankGraph, values 0, values 2] := by
    rw [Formula.realize_relabel]
    have hmap : assignment ∘ namePairRankEdgeSourceMap = ![rankGraph, values 0, values 2] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i => exact Fin.elim0 i
    rw [hmap]
  have htargetRank : (namePairRankFormula.relabel namePairRankEdgeTargetMap).Realize
      assignment ↔ namePairRankFormula.Realize ![rankGraph, values 1, values 3] := by
    rw [Formula.realize_relabel]
    have hmap : assignment ∘ namePairRankEdgeTargetMap = ![rankGraph, values 1, values 3] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i => exact Fin.elim0 i
    rw [hmap]
  have horder : (pairRankCodeFormula.relabel namePairRankEdgeOrderMap).Realize
      assignment ↔ pairRankCodeFormula.Realize ![values 2, values 3] := by
    rw [Formula.realize_relabel]
    have hmap : assignment ∘ namePairRankEdgeOrderMap = ![values 2, values 3] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
    rw [hmap]
  simp only [namePairRankEdgeWitness, Formula.realize_inf]
  rw [hsourceMem, htargetMem, hpair, hsourceRank, htargetRank, horder]

theorem namePairRankEdgeFormula_realizes (M : MembershipModel)
    (rankGraph namePairs edge : M.Carrier) :
    namePairRankEdgeFormula.Realize ![rankGraph, namePairs, edge] ↔
      ∃ source target sourceRanks targetRanks,
        M.mem source namePairs ∧ M.mem target namePairs ∧
        IsKuratowskiPair M source target edge ∧
        namePairRankFormula.Realize ![rankGraph, source, sourceRanks] ∧
        namePairRankFormula.Realize ![rankGraph, target, targetRanks] ∧
        PairRankBelowCode M sourceRanks targetRanks := by
  rw [namePairRankEdgeFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨values, hvalues⟩
    obtain ⟨hsourceMem, htargetMem, hpair, hsourceRank, htargetRank, horder⟩ :=
      (namePairRankEdgeWitness_realizes M rankGraph namePairs edge values).mp hvalues
    exact ⟨values 0, values 1, values 2, values 3,
      hsourceMem, htargetMem, hpair, hsourceRank, htargetRank,
      (pairRankCodeFormula_realizes M (values 2) (values 3)).mp horder⟩
  · rintro ⟨source, target, sourceRanks, targetRanks,
      hsourceMem, htargetMem, hpair, hsourceRank, htargetRank, hbelow⟩
    refine ⟨![source, target, sourceRanks, targetRanks], ?_⟩
    exact (namePairRankEdgeWitness_realizes M rankGraph namePairs edge
      ![source, target, sourceRanks, targetRanks]).mpr
      ⟨hsourceMem, htargetMem, hpair, hsourceRank, htargetRank,
        (pairRankCodeFormula_realizes M sourceRanks targetRanks).mpr hbelow⟩

/-- Bounded-assignment bridge for the name-pair rank-relation edge formula. -/
theorem namePairRankEdgeFormula_realizesBounded (Z : ZFCModel)
    (rankGraph namePairs edge : Z.1.Carrier) :
    Z.1.realizesBounded (NameRankFormula.asBounded namePairRankEdgeFormula)
      (Fin.snoc ![rankGraph, namePairs] edge) ↔
      namePairRankEdgeFormula.Realize ![rankGraph, namePairs, edge] := by
  have hindex : Fin.snoc ![rankGraph, namePairs] edge = ![rankGraph, namePairs, edge] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  change (NameRankFormula.asBounded namePairRankEdgeFormula).Realize (fun e => nomatch e)
    (Fin.snoc ![rankGraph, namePairs] edge) ↔ _
  exact (NameRankFormula.realize_asBounded namePairRankEdgeFormula Z.1
      (Fin.snoc ![rankGraph, namePairs] edge)).trans (by
    rw [hindex])

/-- Separation codes the pullback relation on a set of name-pair nodes and records that all
relation entries have endpoints in the coded domain. -/
theorem zfcModel_namePairRankRelationCode_with_relationOn (Z : ZFCModel)
    (rankGraph namePairs : Z.1.Carrier) :
    ∃ R, IsNamePairRankRelationCode Z.1 rankGraph namePairs R ∧
      IsRelationCodeOn Z.1 namePairs R := by
  obtain ⟨square, hSquare⟩ := zfcModel_kuratowskiProduct Z namePairs
  obtain ⟨R, hR⟩ := Z.2.separation
    (φ := NameRankFormula.asBounded namePairRankEdgeFormula)
    (params := ![rankGraph, namePairs]) square
  refine ⟨R, ?_, ?_⟩
  · intro source target hsource htarget
    change (∃ entry, Z.1.mem entry R ∧ IsKuratowskiPair Z.1 source target entry) ↔
      NamePairRankBelow Z.1 rankGraph source target
    constructor
    · rintro ⟨entry, hentry, hpair⟩
      have hformulaBounded := ((hR entry).mp hentry).2
      have hformula : namePairRankEdgeFormula.Realize ![rankGraph, namePairs, entry] :=
        (namePairRankEdgeFormula_realizesBounded Z rankGraph namePairs entry).mp
          hformulaBounded
      obtain ⟨source', target', sourceRanks, targetRanks, hsource', htarget', hpair',
        hsourceRank, htargetRank, hbelow⟩ :=
        (namePairRankEdgeFormula_realizes Z.1 rankGraph namePairs entry).mp hformula
      obtain ⟨hsourceEq, htargetEq⟩ :=
        NameRankFormula.zfcModel_kuratowskiPair_injective Z hpair' hpair
      subst source'
      subst target'
      exact ⟨sourceRanks, targetRanks, hsourceRank, htargetRank, hbelow⟩
    · rintro ⟨sourceRanks, targetRanks, hsourceRank, htargetRank, hbelow⟩
      obtain ⟨entry, hpair⟩ :=
        NameRankFormula.zfcModel_kuratowskiPair_exists Z source target
      have hentrySquare : Z.1.mem entry square :=
        (hSquare entry).2 ⟨source, target, hsource, htarget, hpair⟩
      have hformula : namePairRankEdgeFormula.Realize ![rankGraph, namePairs, entry] :=
        (namePairRankEdgeFormula_realizes Z.1 rankGraph namePairs entry).mpr
          ⟨source, target, sourceRanks, targetRanks, hsource, htarget, hpair,
            hsourceRank, htargetRank, hbelow⟩
      have hformulaBounded := (namePairRankEdgeFormula_realizesBounded Z rankGraph namePairs entry).mpr
        hformula
      have hentry : Z.1.mem entry R := (hR entry).2
        ⟨hentrySquare, hformulaBounded⟩
      exact ⟨entry, hentry, hpair⟩
  · intro entry hentry
    have hentrySquare := ((hR entry).mp hentry).1
    obtain ⟨source, target, hsource, htarget, hpair⟩ :=
      (hSquare entry).mp hentrySquare
    exact ⟨source, target, hsource, htarget, hpair⟩

/-- Compatibility wrapper returning only the rank-relation characterization. -/
theorem zfcModel_namePairRankRelationCode (Z : ZFCModel)
    (rankGraph namePairs : Z.1.Carrier) :
    ∃ R, IsNamePairRankRelationCode Z.1 rankGraph namePairs R := by
  obtain ⟨R, hRelation, _⟩ :=
    zfcModel_namePairRankRelationCode_with_relationOn Z rankGraph namePairs
  exact ⟨R, hRelation⟩
/-- Transfer internal well-foundedness from rank-pair codes to name-pair nodes. For any
model-coded nonempty subset of name pairs, Replacement forms its rank-pair image; a minimal image
has a name-pair preimage, and every name-pair predecessor would give a forbidden image predecessor.
-/
theorem zfcModel_namePairRankRelation_internallyWellFounded (Z : ZFCModel)
    (nameDomain rankGraph namePairs nameRelation rankPairs rankRelation : Z.1.Carrier)
    (hRankGraph : IsInternalNameRankGraph Z.1 nameDomain rankGraph)
    (hNamePairs : ∀ pair, Z.1.mem pair namePairs ↔
      ∃ leftName rightName, Z.1.mem leftName nameDomain ∧
        Z.1.mem rightName nameDomain ∧ IsKuratowskiPair Z.1 leftName rightName pair)
    (hNameRelation : IsNamePairRankRelationCode Z.1 rankGraph namePairs nameRelation)
    (hRankPairs : ∀ rankPair, Z.1.mem rankPair rankPairs ↔
      ∃ leftName rightName leftRank rightRank,
        Z.1.mem leftName nameDomain ∧ Z.1.mem rightName nameDomain ∧
        HasInternalNameRank Z.1 rankGraph leftName leftRank ∧
        HasInternalNameRank Z.1 rankGraph rightName rightRank ∧
        IsKuratowskiPair Z.1 leftRank rightRank rankPair)
    (hRankRelation : IsPairRankRelationCode Z.1 rankPairs rankRelation)
    (hRankWellFounded : IsInternallyWellFounded Z.1 rankPairs rankRelation) :
    IsInternallyWellFounded Z.1 namePairs nameRelation := by
  intro D hDP hD
  have hPairD : ∀ pair, Z.1.mem pair D →
      ∃ leftName rightName, Z.1.mem leftName nameDomain ∧
        Z.1.mem rightName nameDomain ∧ IsKuratowskiPair Z.1 leftName rightName pair := by
    intro pair hpair
    exact (hNamePairs pair).mp (hDP pair hpair)
  obtain ⟨rankImage, hRankImage⟩ :=
    zfcModel_namePairRankImage Z nameDomain rankGraph D hRankGraph hPairD
  have hRankImageSubset : ∀ rankPair, Z.1.mem rankPair rankImage →
      Z.1.mem rankPair rankPairs := by
    intro rankPair hrankPair
    obtain ⟨namePair, hnamePair, hformula⟩ := (hRankImage rankPair).mp hrankPair
    obtain ⟨leftName, rightName, leftRank, rightRank, hnamePairCode,
      hrankPairCode, hleftRank, hrightRank⟩ :=
      (namePairRankFormula_realizes Z.1 rankGraph namePair rankPair).mp hformula
    obtain ⟨leftName', rightName', hleftName', hrightName', hnamePairCode'⟩ :=
      hPairD namePair hnamePair
    obtain ⟨hleftNameEq, hrightNameEq⟩ :=
      NameRankFormula.zfcModel_kuratowskiPair_injective Z hnamePairCode hnamePairCode'
    subst leftName'
    subst rightName'
    exact (hRankPairs rankPair).2
      ⟨leftName, rightName, leftRank, rightRank,
        hleftName', hrightName', hleftRank, hrightRank, hrankPairCode⟩
  have hRankImageNonempty : ∃ rankPair, Z.1.mem rankPair rankImage := by
    obtain ⟨namePair, hnamePair⟩ := hD
    obtain ⟨leftName, rightName, hleftName, hrightName, hnamePairCode⟩ :=
      hPairD namePair hnamePair
    obtain ⟨leftRank, hleftRank, _⟩ := hRankGraph.2 leftName hleftName
    obtain ⟨rightRank, hrightRank, _⟩ := hRankGraph.2 rightName hrightName
    obtain ⟨rankPair, hrankPairCode⟩ :=
      NameRankFormula.zfcModel_kuratowskiPair_exists Z leftRank rightRank
    have hformula := (namePairRankFormula_realizes Z.1 rankGraph namePair rankPair).mpr
      ⟨leftName, rightName, leftRank, rightRank,
        hnamePairCode, hrankPairCode, hleftRank, hrightRank⟩
    exact ⟨rankPair, (hRankImage rankPair).2 ⟨namePair, hnamePair, hformula⟩⟩
  obtain ⟨minimalRanks, hminimalRanks, hminimal⟩ :=
    hRankWellFounded rankImage hRankImageSubset hRankImageNonempty
  obtain ⟨minimalNamePair, hminimalNamePair, hminimalNamePairRanks⟩ :=
    (hRankImage minimalRanks).mp hminimalRanks
  refine ⟨minimalNamePair, hminimalNamePair, ?_⟩
  intro otherNamePair hotherNamePair hNameEdge
  have hNameEdge' := (hNameRelation otherNamePair minimalNamePair
    (hDP otherNamePair hotherNamePair) (hDP minimalNamePair hminimalNamePair)).mp hNameEdge
  obtain ⟨otherRanks, minimalRanks', hOtherRanks, hMinimalRanks', hRankEdge⟩ := hNameEdge'
  have hMinimalPairDecomposition := hPairD minimalNamePair hminimalNamePair
  have hMinimalRanksEq := namePairRankFormula_unique Z nameDomain rankGraph
    minimalNamePair minimalRanks' minimalRanks hRankGraph hMinimalPairDecomposition
    hMinimalRanks' hminimalNamePairRanks
  subst minimalRanks'
  have hOtherImage : Z.1.mem otherRanks rankImage :=
    (hRankImage otherRanks).2 ⟨otherNamePair, hotherNamePair, hOtherRanks⟩
  have hRankEdge' : InternalRelation Z.1 rankRelation otherRanks minimalRanks :=
    (hRankRelation otherRanks minimalRanks
      (hRankImageSubset otherRanks hOtherImage)
      (hRankImageSubset minimalRanks hminimalRanks)).mpr hRankEdge
  exact hminimal otherRanks hOtherImage hRankEdge'

/-- ZFC Pairing and Union form the union of two internally represented sets. -/
theorem zfcModel_binaryUnion (Z : ZFCModel) (left right : Z.1.Carrier) :
    ∃ union, ∀ x, Z.1.mem x union ↔ Z.1.mem x left ∨ Z.1.mem x right := by
  obtain ⟨factors, hFactors⟩ := Z.2.pairing left right
  obtain ⟨union, hUnion⟩ := Z.2.union factors
  refine ⟨union, ?_⟩
  intro x
  rw [hUnion x]
  constructor
  · rintro ⟨factor, hfactor, hx⟩
    rcases (hFactors factor).mp hfactor with hleft | hright
    · exact Or.inl (hleft ▸ hx)
    · exact Or.inr (hright ▸ hx)
  · intro hx
    rcases hx with hx | hx
    · exact ⟨left, (hFactors left).2 (Or.inl rfl), hx⟩
    · exact ⟨right, (hFactors right).2 (Or.inr rfl), hx⟩

/-- A common closure for two internal forcing names, closed under all subname steps required by
the paper's atomic equality and membership recursion. -/
def IsForcingNameClosure (P : InternalPreorder M) (domain : M.Carrier) : Prop :=
  ∀ name, M.mem name domain → ∀ pair, M.mem pair name →
    ∃ subname condition,
      IsKuratowskiPair M subname condition pair ∧
      M.mem subname domain ∧ M.mem condition P.conditions

/-- The binary union of two internally represented closed name domains is itself closed. -/
theorem zfcModel_binaryUnionOfForcingNameClosures (Z : ZFCModel)
    (P : InternalPreorder Z.1) (leftDomain rightDomain : Z.1.Carrier)
    (hLeftClosure : IsForcingNameClosure P leftDomain)
    (hRightClosure : IsForcingNameClosure P rightDomain) :
    ∃ domain, (∀ name, Z.1.mem name domain ↔
      Z.1.mem name leftDomain ∨ Z.1.mem name rightDomain) ∧
      IsForcingNameClosure P domain := by
  obtain ⟨domain, hUnion⟩ := zfcModel_binaryUnion Z leftDomain rightDomain
  refine ⟨domain, hUnion, ?_⟩
  intro name hName pair hPair
  rcases (hUnion name).mp hName with hLeft | hRight
  · obtain ⟨subname, condition, hCode, hSubname, hCondition⟩ :=
      hLeftClosure name hLeft pair hPair
    exact ⟨subname, condition, hCode, (hUnion subname).2 (Or.inl hSubname), hCondition⟩
  · obtain ⟨subname, condition, hCode, hSubname, hCondition⟩ :=
      hRightClosure name hRight pair hPair
    exact ⟨subname, condition, hCode, (hUnion subname).2 (Or.inr hSubname), hCondition⟩
/-- The union of two internal-name closures is again a closure and contains both names. -/
theorem zfcModel_unionNameClosures (Z : ZFCModel) (P : InternalPreorder Z.1)
    (leftName rightName : Z.1.Carrier)
    (hLeftName : IsInternalName P leftName) (hRightName : IsInternalName P rightName) :
    ∃ domain, Z.1.mem leftName domain ∧ Z.1.mem rightName domain ∧
      IsForcingNameClosure P domain := by
  obtain ⟨leftDomain, hLeftMember, hLeftClosure⟩ := hLeftName
  obtain ⟨rightDomain, hRightMember, hRightClosure⟩ := hRightName
  obtain ⟨domain, hDomain⟩ := zfcModel_binaryUnion Z leftDomain rightDomain
  refine ⟨domain, (hDomain leftName).2 (Or.inl hLeftMember),
    (hDomain rightName).2 (Or.inr hRightMember), ?_⟩
  intro name hname pair hpair
  rcases (hDomain name).mp hname with hleft | hright
  · obtain ⟨subname, condition, hcode, hsubname, hcondition⟩ :=
      hLeftClosure name hleft pair hpair
    exact ⟨subname, condition, hcode, (hDomain subname).2 (Or.inl hsubname), hcondition⟩
  · obtain ⟨subname, condition, hcode, hsubname, hcondition⟩ :=
      hRightClosure name hright pair hpair
    exact ⟨subname, condition, hcode, (hDomain subname).2 (Or.inr hsubname), hcondition⟩

/-- Given two internal names, use their common symmetric subname closure and one uniform Jech
rank graph to construct the name-pair node set U×U. The rank graph invokes the separately named
Jech 6.3 definable-rank source gate; no forcing recursion result is assumed. -/
theorem zfcModel_commonNamePairContext (Z : ZFCModel) (P : InternalPreorder Z.1)
    (leftName rightName : Z.1.Carrier)
    (hLeftName : IsInternalName P leftName) (hRightName : IsInternalName P rightName) :
    ∃ domain rankGraph namePairs,
      Z.1.mem leftName domain ∧ Z.1.mem rightName domain ∧
      IsForcingNameClosure P domain ∧
      IsInternalNameRankGraph Z.1 domain rankGraph ∧
      (∀ pair, Z.1.mem pair namePairs ↔
        ∃ left right, Z.1.mem left domain ∧ Z.1.mem right domain ∧
          IsKuratowskiPair Z.1 left right pair) := by
  obtain ⟨domain, hLeftMember, hRightMember, hClosure⟩ :=
    zfcModel_unionNameClosures Z P leftName rightName hLeftName hRightName
  let J : Toolkit.Foundations.SetTheory.JechRank.DefinableRank :=
    Toolkit.Foundations.SetTheory.JechRank.jech_ch6_lemma6_3_definable_rank
  obtain ⟨rankGraph, hRankGraph, _⟩ :=
    NameRankFormula.zfcModel_definableRankGraphOn Z J domain
  obtain ⟨namePairs, hNamePairs⟩ := zfcModel_kuratowskiProduct Z domain
  exact ⟨domain, rankGraph, namePairs, hLeftMember, hRightMember, hClosure,
    hRankGraph, hNamePairs⟩

/-- The common name-pair context together with the exact formula provenance of its rank graph.
This is generic in the definable rank formula, so lower-level recursion code does not depend on
Corazza-specific wrappers. -/
theorem zfcModel_commonNamePairContextWithRankFormula (Z : ZFCModel.{u})
    (J : Toolkit.Foundations.SetTheory.JechRank.DefinableRank.{u})
    (P : InternalPreorder Z.1) (leftName rightName : Z.1.Carrier)
    (hLeftName : IsInternalName P leftName) (hRightName : IsInternalName P rightName) :
    ∃ domain rankGraph namePairs,
      Z.1.mem leftName domain ∧ Z.1.mem rightName domain ∧
      IsForcingNameClosure P domain ∧
      IsInternalNameRankGraph Z.1 domain rankGraph ∧
      (∀ entry, Z.1.mem entry rankGraph ↔
        ∃ name rank, Z.1.mem name domain ∧
          J.formula.Realize ![name, rank] ∧
          IsKuratowskiPair Z.1 name rank entry) ∧
      (∀ pair, Z.1.mem pair namePairs ↔
        ∃ left right, Z.1.mem left domain ∧ Z.1.mem right domain ∧
          IsKuratowskiPair Z.1 left right pair) := by
  obtain ⟨domain, hLeftMember, hRightMember, hClosure⟩ :=
    zfcModel_unionNameClosures Z P leftName rightName hLeftName hRightName
  obtain ⟨rankGraph, hRankGraph, hRankFormula⟩ :=
    NameRankFormula.zfcModel_definableRankGraphOn Z J domain
  obtain ⟨namePairs, hNamePairs⟩ := zfcModel_kuratowskiProduct Z domain
  exact ⟨domain, rankGraph, namePairs, hLeftMember, hRightMember, hClosure,
    hRankGraph, hRankFormula, hNamePairs⟩
/-- Replacement rank ranges followed by the coded cross product form the set of rank pairs
arising from two fixed internally ranked name domains. -/
theorem zfcModel_rankPairDomain (Z : ZFCModel)
    (leftDomain leftGraph rightDomain rightGraph : Z.1.Carrier)
    (hLeft : IsInternalNameRankGraph Z.1 leftDomain leftGraph)
    (hRight : IsInternalNameRankGraph Z.1 rightDomain rightGraph) :
    ∃ rankPairs, ∀ pair, Z.1.mem pair rankPairs ↔
      ∃ leftName rightName leftRank rightRank,
        Z.1.mem leftName leftDomain ∧ Z.1.mem rightName rightDomain ∧
        HasInternalNameRank Z.1 leftGraph leftName leftRank ∧
        HasInternalNameRank Z.1 rightGraph rightName rightRank ∧
        IsKuratowskiPair Z.1 leftRank rightRank pair := by
  obtain ⟨leftRanks, hLeftRanks⟩ := zfcModel_nameRankRange Z leftDomain leftGraph hLeft
  obtain ⟨rightRanks, hRightRanks⟩ := zfcModel_nameRankRange Z rightDomain rightGraph hRight
  obtain ⟨rankPairs, hProduct⟩ := zfcModel_kuratowskiCrossProduct Z leftRanks rightRanks
  refine ⟨rankPairs, ?_⟩
  intro pair
  rw [hProduct pair]
  constructor
  · rintro ⟨leftRank, rightRank, hleftRank, hrightRank, hpair⟩
    obtain ⟨leftName, hleftName, hleftGraph⟩ := (hLeftRanks leftRank).mp hleftRank
    obtain ⟨rightName, hrightName, hrightGraph⟩ := (hRightRanks rightRank).mp hrightRank
    exact ⟨leftName, rightName, leftRank, rightRank,
      hleftName, hrightName, hleftGraph, hrightGraph, hpair⟩
  · rintro ⟨leftName, rightName, leftRank, rightRank,
      hleftName, hrightName, hleftGraph, hrightGraph, hpair⟩
    exact ⟨leftRank, rightRank,
      (hLeftRanks leftRank).2 ⟨leftName, hleftName, hleftGraph⟩,
      (hRightRanks rightRank).2 ⟨rightName, hrightName, hrightGraph⟩, hpair⟩

/-- The rank-pair domain from two name-rank graphs carries the Separation-coded multiset relation,
and that relation is internally well-founded by Foundation. -/
theorem zfcModel_rankPairDomain_internallyWellFounded (Z : ZFCModel)
    (leftDomain leftGraph rightDomain rightGraph : Z.1.Carrier)
    (hLeft : IsInternalNameRankGraph Z.1 leftDomain leftGraph)
    (hRight : IsInternalNameRankGraph Z.1 rightDomain rightGraph) :
    ∃ rankPairs relation,
      (∀ pair, Z.1.mem pair rankPairs ↔
        ∃ leftName rightName leftRank rightRank,
          Z.1.mem leftName leftDomain ∧ Z.1.mem rightName rightDomain ∧
          HasInternalNameRank Z.1 leftGraph leftName leftRank ∧
          HasInternalNameRank Z.1 rightGraph rightName rightRank ∧
          IsKuratowskiPair Z.1 leftRank rightRank pair) ∧
      (∀ pair, Z.1.mem pair rankPairs →
        ∃ α β, IsKuratowskiPair Z.1 α β pair) ∧
      IsPairRankRelationCode Z.1 rankPairs relation ∧
      IsInternallyWellFounded Z.1 rankPairs relation := by
  obtain ⟨rankPairs, hRankPairs⟩ :=
    zfcModel_rankPairDomain Z leftDomain leftGraph rightDomain rightGraph hLeft hRight
  obtain ⟨relation, hRelation⟩ := zfcModel_pairRankRelationCode Z rankPairs
  have hPairDomain : ∀ pair, Z.1.mem pair rankPairs →
      ∃ α β, IsKuratowskiPair Z.1 α β pair := by
    intro pair hpair
    obtain ⟨leftName, rightName, leftRank, rightRank, _, _, _, _, hcode⟩ :=
      (hRankPairs pair).mp hpair
    exact ⟨leftRank, rightRank, hcode⟩
  exact ⟨rankPairs, relation, hRankPairs, hPairDomain, hRelation,
    zfcModel_pairRankRelation_internallyWellFounded Z rankPairs relation
      hRelation hPairDomain⟩

/-- Two internal names have a common symmetric closure U, and the rank comparison pulls back to
an internally well-founded, Separation-coded relation on U×U. This companion also returns the
relation-on-domain fact required by the model-relative Jech recursion gate. -/
theorem zfcModel_commonNamePairRelation_internallyWellFounded_with_relationOn (Z : ZFCModel)
    (P : InternalPreorder Z.1) (leftName rightName : Z.1.Carrier)
    (hLeftName : IsInternalName P leftName) (hRightName : IsInternalName P rightName) :
    ∃ domain rankGraph namePairs nameRelation,
      Z.1.mem leftName domain ∧ Z.1.mem rightName domain ∧
      IsForcingNameClosure P domain ∧
      IsInternalNameRankGraph Z.1 domain rankGraph ∧
      (∀ pair, Z.1.mem pair namePairs ↔
        ∃ left right, Z.1.mem left domain ∧ Z.1.mem right domain ∧
          IsKuratowskiPair Z.1 left right pair) ∧
      IsNamePairRankRelationCode Z.1 rankGraph namePairs nameRelation ∧
      IsRelationCodeOn Z.1 namePairs nameRelation ∧
      IsInternallyWellFounded Z.1 namePairs nameRelation := by
  obtain ⟨domain, rankGraph, namePairs, hLeftMember, hRightMember,
    hClosure, hRankGraph, hNamePairs⟩ :=
    zfcModel_commonNamePairContext Z P leftName rightName hLeftName hRightName
  obtain ⟨nameRelation, hNameRelation, hRelationOn⟩ :=
    zfcModel_namePairRankRelationCode_with_relationOn Z rankGraph namePairs
  obtain ⟨rankPairs, rankRelation, hRankPairs, _, hRankRelation, hRankWellFounded⟩ :=
    zfcModel_rankPairDomain_internallyWellFounded Z domain rankGraph domain rankGraph
      hRankGraph hRankGraph
  have hNamePairWellFounded := zfcModel_namePairRankRelation_internallyWellFounded
    Z domain rankGraph namePairs nameRelation rankPairs rankRelation
    hRankGraph hNamePairs hNameRelation hRankPairs hRankRelation hRankWellFounded
  exact ⟨domain, rankGraph, namePairs, nameRelation, hLeftMember, hRightMember,
    hClosure, hRankGraph, hNamePairs, hNameRelation, hRelationOn, hNamePairWellFounded⟩

/-- Compatibility wrapper omitting the relation-on-domain fact. -/
theorem zfcModel_commonNamePairRelation_internallyWellFounded (Z : ZFCModel)
    (P : InternalPreorder Z.1) (leftName rightName : Z.1.Carrier)
    (hLeftName : IsInternalName P leftName) (hRightName : IsInternalName P rightName) :
    ∃ domain rankGraph namePairs nameRelation,
      Z.1.mem leftName domain ∧ Z.1.mem rightName domain ∧
      IsForcingNameClosure P domain ∧
      IsInternalNameRankGraph Z.1 domain rankGraph ∧
      (∀ pair, Z.1.mem pair namePairs ↔
        ∃ left right, Z.1.mem left domain ∧ Z.1.mem right domain ∧
          IsKuratowskiPair Z.1 left right pair) ∧
      IsNamePairRankRelationCode Z.1 rankGraph namePairs nameRelation ∧
      IsInternallyWellFounded Z.1 namePairs nameRelation := by
  obtain ⟨domain, rankGraph, namePairs, nameRelation, hLeftMember, hRightMember,
    hClosure, hRankGraph, hNamePairs, hNameRelation, _, hWellFounded⟩ :=
    zfcModel_commonNamePairRelation_internallyWellFounded_with_relationOn
      Z P leftName rightName hLeftName hRightName
  exact ⟨domain, rankGraph, namePairs, nameRelation, hLeftMember, hRightMember,
    hClosure, hRankGraph, hNamePairs, hNameRelation, hWellFounded⟩
def relationPairMap : Fin 3 → Fin 3 ⊕ Fin 1 :=
  ![Sum.inl 1, Sum.inl 2, Sum.inr 0]

noncomputable def relationEntryBody : Formula (Fin 3 ⊕ Fin 1) :=
  mem (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊓
    NameFormula.kuratowskiPair.relabel relationPairMap

/-- Formula for the decoded relation, with free variables `(R,x,y)`. -/
noncomputable def relationFormula : Formula (Fin 3) :=
  Formula.iExs (Fin 1) relationEntryBody

theorem relationEntryBody_realizes (M : MembershipModel) (R x y entry : M.Carrier) :
    relationEntryBody.Realize (Sum.elim ![R, x, y] ![entry]) ↔
      M.mem entry R ∧ IsKuratowskiPair M x y entry := by
  have hmap : Sum.elim ![R, x, y] ![entry] ∘ relationPairMap = ![x, y, entry] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  rw [relationEntryBody, Formula.realize_inf, Formula.realize_relabel, hmap,
    NameFormula.kuratowskiPair_realizes]
  simp [mem, MembershipModel.relMap_membership]

theorem relationFormula_realizes (M : MembershipModel) (R x y : M.Carrier) :
    relationFormula.Realize ![R, x, y] ↔ InternalRelation M R x y := by
  rw [relationFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨values, hvalues⟩
    have heta : values = ![values 0] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
    rw [heta] at hvalues
    exact ⟨values 0,
      (relationEntryBody_realizes M R x y (values 0)).mp hvalues⟩
  · rintro ⟨entry, hmem, hpair⟩
    refine ⟨![entry], ?_⟩
    exact (relationEntryBody_realizes M R x y entry).mpr ⟨hmem, hpair⟩

def predecessorFormulaMap : Fin 3 → Fin 3 :=
  ![0, 2, 1]

/-- The formula `(R,x,z) ↦ z R x`, used to form an internal predecessor set by Separation. -/
noncomputable def predecessorFormula : Formula (Fin 3) :=
  relationFormula.relabel predecessorFormulaMap

theorem predecessorFormula_realizes (M : MembershipModel) (R x z : M.Carrier) :
    predecessorFormula.Realize ![R, x, z] ↔ InternalRelation M R z x := by
  rw [predecessorFormula, Formula.realize_relabel]
  have hmap : ![R, x, z] ∘ predecessorFormulaMap = ![R, z, x] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  rw [hmap]
  exact relationFormula_realizes M R z x

/-- Separation constructs the predecessor set `{z ∈ P : z R x}` inside any semantic ZFC
model. -/
theorem zfcModel_predecessorSet (Z : ZFCModel) (P R x : Z.1.Carrier) :
    ∃ pred, ∀ z, Z.1.mem z pred ↔
      Z.1.mem z P ∧ InternalRelation Z.1 R z x := by
  obtain ⟨pred, hpred⟩ := Z.2.separation
    (φ := NameRankFormula.asBounded predecessorFormula) (params := ![R, x]) P
  refine ⟨pred, ?_⟩
  intro z
  have hsep := hpred z
  change Z.1.mem z pred ↔ Z.1.mem z P ∧
    (NameRankFormula.asBounded predecessorFormula).Realize
      (fun e => nomatch e) (Fin.snoc ![R, x] z) at hsep
  have hindex : Fin.snoc ![R, x] z = ![R, x, z] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  rw [hindex] at hsep
  have hreal := NameRankFormula.realize_asBounded predecessorFormula Z.1 ![R, x, z]
  constructor
  · intro hz
    rcases (hsep.mp hz) with ⟨hP, hφ⟩
    exact ⟨hP, (predecessorFormula_realizes Z.1 R x z).mp (hreal.mp hφ)⟩
  · rintro ⟨hP, hrel⟩
    apply hsep.mpr
    exact ⟨hP, hreal.mpr ((predecessorFormula_realizes Z.1 R x z).mpr hrel)⟩

def restrictionPairMap : Fin 3 → Fin 2 ⊕ Fin 2 :=
  ![Sum.inr 0, Sum.inr 1, Sum.inl 1]

noncomputable def restrictionEntryBody : Formula (Fin 2 ⊕ Fin 2) :=
  NameFormula.kuratowskiPair.relabel restrictionPairMap ⊓
    mem (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0))

/-- Formula saying that an entry is a Kuratowski pair whose first coordinate lies in `D`.
The free variables are `(D,entry)`. -/
noncomputable def restrictionEntryFormula : Formula (Fin 2) :=
  Formula.iExs (Fin 2) restrictionEntryBody

theorem restrictionEntryBody_realizes (M : MembershipModel) (D entry : M.Carrier)
    (values : Fin 2 → M.Carrier) :
    restrictionEntryBody.Realize (Sum.elim ![D, entry] values) ↔
      IsKuratowskiPair M (values 0) (values 1) entry ∧
        M.mem (values 0) D := by
  have hmap : Sum.elim ![D, entry] values ∘ restrictionPairMap = ![values 0, values 1, entry] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  rw [restrictionEntryBody, Formula.realize_inf, Formula.realize_relabel, hmap,
    NameFormula.kuratowskiPair_realizes]
  simp [mem, MembershipModel.relMap_membership]

theorem restrictionEntryFormula_realizes (M : MembershipModel) (D entry : M.Carrier) :
    restrictionEntryFormula.Realize ![D, entry] ↔
      ∃ x y, IsKuratowskiPair M x y entry ∧ M.mem x D := by
  rw [restrictionEntryFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨values, hvalues⟩
    have heta : values = ![values 0, values 1] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
    rw [heta] at hvalues
    exact ⟨values 0, values 1,
      (restrictionEntryBody_realizes M D entry ![values 0, values 1]).mp hvalues⟩
  · rintro ⟨x, y, hpair, hxD⟩
    refine ⟨![x, y], ?_⟩
    exact (restrictionEntryBody_realizes M D entry ![x, y]).mpr ⟨hpair, hxD⟩

/-- The graph restriction of `F` to inputs in `D`, expressed by its entries. -/
def IsGraphRestriction (M : MembershipModel) (F D restricted : M.Carrier) : Prop :=
  ∀ entry, M.mem entry restricted ↔
    M.mem entry F ∧
      ∃ x y, IsKuratowskiPair M x y entry ∧ M.mem x D

/-- Separation constructs the set-coded graph `F ↾ D` from any graph code `F`. -/
theorem zfcModel_restrictGraph (Z : ZFCModel) (F D : Z.1.Carrier) :
    ∃ restricted, IsGraphRestriction Z.1 F D restricted := by
  obtain ⟨restricted, hrestricted⟩ := Z.2.separation
    (φ := NameRankFormula.asBounded restrictionEntryFormula)
      (params := ![D]) F
  refine ⟨restricted, ?_⟩
  intro entry
  have hsep := hrestricted entry
  change Z.1.mem entry restricted ↔ Z.1.mem entry F ∧
    (NameRankFormula.asBounded restrictionEntryFormula).Realize
      (fun e => nomatch e) (Fin.snoc ![D] entry) at hsep
  have hindex : Fin.snoc ![D] entry = ![D, entry] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
  rw [hindex] at hsep
  have hreal := NameRankFormula.realize_asBounded restrictionEntryFormula Z.1 ![D, entry]
  constructor
  · intro hentry
    rcases (hsep.mp hentry) with ⟨hF, hφ⟩
    exact ⟨hF, (restrictionEntryFormula_realizes Z.1 D entry).mp (hreal.mp hφ)⟩
  · rintro ⟨hF, hrestriction⟩
    apply hsep.mpr
    exact ⟨hF, hreal.mpr ((restrictionEntryFormula_realizes Z.1 D entry).mpr hrestriction)⟩

noncomputable def wfSubsetFormula : Formula (Fin 3) :=
  Formula.iAlls (Fin 1)
    ((mem (Term.var (Sum.inr 0)) (Term.var (Sum.inl 2))).imp
      (mem (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0))))

theorem wfSubsetFormula_realizes (M : MembershipModel) (P R D : M.Carrier) :
    wfSubsetFormula.Realize ![P, R, D] ↔ ∀ x, M.mem x D → M.mem x P := by
  rw [wfSubsetFormula, Formula.realize_iAlls]
  constructor
  · intro h x
    have hx := h ![x]
    simpa [mem, MembershipModel.relMap_membership] using hx
  · intro h values
    have hx := h (values 0)
    simpa [mem, MembershipModel.relMap_membership] using hx

noncomputable def wfNonemptyFormula : Formula (Fin 3) :=
  Formula.iExs (Fin 1) (mem (Term.var (Sum.inr 0)) (Term.var (Sum.inl 2)))

theorem wfNonemptyFormula_realizes (M : MembershipModel) (P R D : M.Carrier) :
    wfNonemptyFormula.Realize ![P, R, D] ↔ ∃ x, M.mem x D := by
  rw [wfNonemptyFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨values, hx⟩
    exact ⟨values 0, by simpa [mem, MembershipModel.relMap_membership] using hx⟩
  · rintro ⟨x, hx⟩
    refine ⟨![x], ?_⟩
    simpa [mem, MembershipModel.relMap_membership] using hx

def wfMinimalRelationMap : Fin 3 → (Fin 3 ⊕ Fin 1) ⊕ Fin 1 :=
  ![Sum.inl (Sum.inl 1), Sum.inr 0, Sum.inl (Sum.inr 0)]

noncomputable def wfMinimalFormula : Formula (Fin 3) :=
  Formula.iExs (Fin 1)
    (mem (Term.var (Sum.inr 0)) (Term.var (Sum.inl 2)) ⊓
      Formula.iAlls (Fin 1)
        ((mem (Term.var (Sum.inr 0)) (Term.var (Sum.inl (Sum.inl 2)))).imp
          (relationFormula.relabel wfMinimalRelationMap).not))

theorem wfMinimalFormula_realizes (M : MembershipModel) (P R D : M.Carrier) :
    wfMinimalFormula.Realize ![P, R, D] ↔
      ∃ x, M.mem x D ∧ ∀ y, M.mem y D → ¬ InternalRelation M R y x := by
  simp only [wfMinimalFormula, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iAlls]
  constructor
  · rintro ⟨xvalues, hxD, hminimal⟩
    have hxvalues : xvalues = ![xvalues 0] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
    rw [hxvalues] at hxD hminimal
    refine ⟨xvalues 0, ?_, ?_⟩
    · simpa [mem, MembershipModel.relMap_membership] using hxD
    · intro y hyD hrel
      have hyDformula :
          (mem (Term.var (Sum.inr 0)) (Term.var (Sum.inl (Sum.inl 2)))).Realize
            (Sum.elim (Sum.elim ![P, R, D] ![xvalues 0]) ![y]) := by
        change M.mem y D
        exact hyD
      have hy := hminimal ![y] hyDformula
      change ¬ (Formula.relabel wfMinimalRelationMap relationFormula).Realize
        (Sum.elim (Sum.elim ![P, R, D] ![xvalues 0]) ![y]) at hy
      apply hy
      have hmap :
          Sum.elim (Sum.elim ![P, R, D] ![xvalues 0]) ![y] ∘
            wfMinimalRelationMap = ![R, y, xvalues 0] := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i =>
            cases i using Fin.cases with
            | zero => rfl
            | succ i => exact Fin.elim0 i
      rw [Formula.realize_relabel, hmap]
      exact (relationFormula_realizes M R y (xvalues 0)).mpr hrel
  · rintro ⟨x, hxD, hminimal⟩
    refine ⟨![x], ?_⟩
    constructor
    · simpa [mem, MembershipModel.relMap_membership] using hxD
    · intro yvalues hyD
      have hyvalues : yvalues = ![yvalues 0] := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
      rw [hyvalues] at hyD
      have hyD' : M.mem (yvalues 0) D := by
        change M.mem (yvalues 0) D at hyD
        exact hyD
      intro hreal
      have hmap :
          Sum.elim (Sum.elim ![P, R, D] ![x]) ![yvalues 0] ∘
            wfMinimalRelationMap = ![R, yvalues 0, x] := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i =>
            cases i using Fin.cases with
            | zero => rfl
            | succ i => exact Fin.elim0 i
      rw [hyvalues] at hreal
      have hrelPre : relationFormula.Realize
          (Sum.elim (Sum.elim ![P, R, D] ![x]) ![yvalues 0] ∘
            wfMinimalRelationMap) :=
        (FirstOrder.Language.Formula.realize_relabel).mp hreal
      rw [hmap] at hrelPre
      exact hminimal (yvalues 0) hyD'
        ((relationFormula_realizes M R (yvalues 0) x).mp hrelPre)

def wfOuterMap : Fin 3 → Fin 2 ⊕ Fin 1 := ![Sum.inl 0, Sum.inl 1, Sum.inr 0]

noncomputable def internallyWellFoundedBody : Formula (Fin 2 ⊕ Fin 1) :=
  ((wfSubsetFormula.relabel wfOuterMap) ⊓ (wfNonemptyFormula.relabel wfOuterMap)).imp
    (wfMinimalFormula.relabel wfOuterMap)

theorem internallyWellFoundedBody_realizes (M : MembershipModel) (P R D : M.Carrier) :
    internallyWellFoundedBody.Realize (Sum.elim ![P, R] ![D]) ↔
      ((∀ x, M.mem x D → M.mem x P) ∧ (∃ x, M.mem x D)) →
        ∃ x, M.mem x D ∧ ∀ y, M.mem y D → ¬ InternalRelation M R y x := by
  have hmap : Sum.elim ![P, R] ![D] ∘ wfOuterMap = ![P, R, D] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  rw [internallyWellFoundedBody, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_relabel, Formula.realize_relabel, Formula.realize_relabel, hmap]
  rw [wfSubsetFormula_realizes, wfNonemptyFormula_realizes, wfMinimalFormula_realizes]

noncomputable def internallyWellFoundedFormula : Formula (Fin 2) :=
  Formula.iAlls (Fin 1) internallyWellFoundedBody

theorem internallyWellFoundedFormula_realizes (M : MembershipModel) (P R : M.Carrier) :
    internallyWellFoundedFormula.Realize ![P, R] ↔ IsInternallyWellFounded M P R := by
  rw [internallyWellFoundedFormula, Formula.realize_iAlls]
  constructor
  · intro h D hDP hD
    have hbody := (internallyWellFoundedBody_realizes M P R D).mp (h ![D])
    exact hbody ⟨hDP, hD⟩
  · intro h values
    let D := values 0
    have hminimal := h D
    have hvalues : values = ![D] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
    have hbody : internallyWellFoundedBody.Realize (Sum.elim ![P, R] values) := by
      rw [hvalues]
      exact (internallyWellFoundedBody_realizes M P R D).mpr (by
        intro hsubset
        exact hminimal hsubset.1 hsubset.2)
    exact hbody

end Toolkit.Foundations.SetTheory.ModelInternalRecursion

end
