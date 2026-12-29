module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalDefinableOrder
public import Papers.DixmierSpectra260926319v2.Certificate.RelativeConstructibleZF

/-!
# The axiom of choice in L[a]

Each stage of the hierarchy of the sets constructible from a has a canonical well-order. An element
x comes before x' if it appears at an earlier stage, or if both sets appear as definable subsets of
the same stage and the first code of x is smaller than the first code of x'. The hierarchy and the
well-orders are given by recursions on the ordinals with steps which are definable in L[a]. So the
well-order of each stage belongs to L[a], and L[a] satisfies the axiom of choice. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open FirstOrder FirstOrder.Language Order
open Papers.DixmierSpectra260926319v2.ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)
open Toolkit.Foundations.SetTheory.MembershipDefinability
open Toolkit.Foundations.SetTheory.MembershipRecursion
open Toolkit.Foundations.SetTheory.MembershipRank
  (exists_iUnion exists_relation exists_membershipRelation)
open OmegaModel

universe u

variable (a : ZFSet.{u})

/-- The class L[a] as a structure for the language of set theory. -/
abbrev constructibleModel : MembershipModel.{u + 1} :=
  setMembershipModel (relativeConstructibleClass a)

/-- The set ω belongs to L[a]. -/
theorem omega_mem_relativeConstructibleClass :
    ZFSet.omega.{u} ∈ relativeConstructibleClass a :=
  isOrdinal_mem_relativeConstructibleClass isOrdinal_setOmega

/-- The natural numbers of L[a]. -/
abbrev constructibleOmega : StandardOmega (constructibleModel a) :=
  standardOmegaOfTransitive _ (relativeConstructibleClass_isTransitive a)
    (omega_mem_relativeConstructibleClass a)

/-- The part of a which belongs to L[a], as an element of L[a]. -/
def constructibleOracle : (constructibleModel a).Carrier :=
  ⟨_, oracle_inter_mem_relativeConstructibleClass a⟩

/-- A stage of the hierarchy as an element of L[a]. -/
noncomputable def constructibleStage (o : Ordinal.{u}) : (constructibleModel a).Carrier :=
  ⟨relativeStage a o, o + 1, relativeStage_mem_add_one a o⟩

/-- An ordinal as an element of L[a]. -/
noncomputable def constructibleOrdinal (o : Ordinal.{u}) : (constructibleModel a).Carrier :=
  ⟨o.toZFSet, isOrdinal_mem_relativeConstructibleClass (ZFSet.isOrdinal_toZFSet o)⟩

variable {a}

lemma constructibleOrdinal_mem_iff {b c : Ordinal.{u}} :
    (constructibleModel a).mem (constructibleOrdinal a b) (constructibleOrdinal a c) ↔ b < c :=
  Ordinal.toZFSet_mem_toZFSet_iff

lemma mem_constructibleOrdinal_iff {x : (constructibleModel a).Carrier} {c : Ordinal.{u}} :
    (constructibleModel a).mem x (constructibleOrdinal a c) ↔
      ∃ b < c, x = constructibleOrdinal a b := by
  refine Iff.trans (Ordinal.mem_toZFSet_iff (o := c) (x := x.1)) ?_
  exact exists_congr fun b ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ Subtype.ext h.symm, fun h ↦ (congrArg Subtype.val h).symm⟩

/-! ### The definable subsets of a stage -/

/-- [The elements of Def(t) are the sets with a code in L[a]](goal). -/
theorem exists_isCode_iff_mem_relativeDef
    {q : (constructibleModel a).Carrier → (constructibleModel a).Carrier →
      (constructibleModel a).Carrier → Prop} (hq : IsPairing (constructibleOmega a) q)
    {t x : (constructibleModel a).Carrier} :
    (∃ m p, IsCode (constructibleOmega a) q (constructibleOracle a) t x m p) ↔
      x.1 ∈ relativeDef a t.1 := by
  have htrans := relativeConstructibleClass_isTransitive a
  rw [exists_isCode_iff (relativeConstructibleClass_satisfiesZF a)
    (mem_omega_of_mem_numeral htrans (omega_mem_relativeConstructibleClass a)) hq,
    mem_relativeDef_iff]
  -- The elements of t in L[a] are the elements of t.
  let _ := relativeMembershipStructure a t.1
  let _ := innerStructure (constructibleOracle a) t
  let e : {z : (constructibleModel a).Carrier // (constructibleModel a).mem z t} ≃[
      relativeMembershipLanguage] {z : ZFSet.{u} // z ∈ t.1} :=
    { toFun := fun z ↦ ⟨z.1.1, z.2⟩
      invFun := fun z ↦ ⟨⟨z.1, htrans t.2 z.2⟩, z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_fun' := fun {n} f ↦ nomatch f
      map_rel' := by
        intro n r v
        cases r with
        | oracle => exact ⟨fun h ↦ ZFSet.mem_sep.mpr ⟨h, (v 0).1.2⟩, fun h ↦ (ZFSet.mem_sep.mp h).1⟩
        | membership => exact Iff.rfl }
  refine and_congr ⟨fun h z hz ↦ h ⟨z, htrans x.2 hz⟩ hz, fun h z hz ↦ h hz⟩ ?_
  constructor
  · rintro ⟨n, φ, v, h⟩
    refine ⟨n, fun i ↦ e (v i),
      φ.toFormula.relabel (Sum.elim Empty.elim (Fin.lastCases none some)), fun z ↦ ?_⟩
    rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
    refine (h (e.symm z)).trans ?_
    refine (StrongHomClass.realize_boundedFormula e φ).symm.trans (iff_of_eq ?_)
    refine congrArg₂ (fun (v : Empty → {z : ZFSet.{u} // z ∈ t.1}) w ↦ φ.Realize v w)
      (Subsingleton.elim _ _) (funext fun i ↦ ?_)
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp only [Function.comp_apply, Sum.elim_inr, Fin.lastCases_last, Fin.snoc_last]
      exact e.apply_symm_apply z
    · simp only [Function.comp_apply, Sum.elim_inr, Fin.lastCases_castSucc, Fin.snoc_castSucc]
      rfl
  · rintro ⟨n, v, φ, h⟩
    let g : Option (Fin n) → Fin (n + 1) := fun o ↦ o.elim (Fin.last n) Fin.castSucc
    refine ⟨n, BoundedFormula.relabel (Sum.inr : Fin (n + 1) → Empty ⊕ Fin (n + 1)) (φ.relabel g),
      fun i ↦ e.symm (v i), fun z ↦ (h (e z)).trans ?_⟩
    have h1 := Formula.realize_relabel_sumInr (φ.relabel g)
      (v := (Empty.elim : Empty → _)) (x := (Fin.snoc (fun i ↦ e.symm (v i)) z :
        Fin (n + 1) → {z : (constructibleModel a).Carrier // (constructibleModel a).mem z t}))
    refine Iff.trans ?_ h1.symm
    rw [Formula.realize_relabel, ← StrongHomClass.realize_formula e]
    refine iff_of_eq (congrArg φ.Realize (funext fun o ↦ ?_))
    cases o with
    | none =>
      change e z = e ((Fin.snoc _ z : Fin (n + 1) → _) (Fin.last n))
      rw [Fin.snoc_last]
    | some i =>
      change v i = e ((Fin.snoc _ z : Fin (n + 1) → _) i.castSucc)
      rw [Fin.snoc_castSucc]
      exact (e.apply_symm_apply (v i)).symm

/-- [A set belongs to a stage if and only if it is a definable subset of an earlier stage](goal). -/
lemma mem_constructibleStage_iff
    {q : (constructibleModel a).Carrier → (constructibleModel a).Carrier →
      (constructibleModel a).Carrier → Prop} (hq : IsPairing (constructibleOmega a) q)
    {o : Ordinal.{u}} {x : (constructibleModel a).Carrier} :
    (constructibleModel a).mem x (constructibleStage a o) ↔ ∃ b < o, ∃ m p,
      IsCode (constructibleOmega a) q (constructibleOracle a) (constructibleStage a b) x m p := by
  refine (mem_relativeStage_iff (a := a)).trans
    (exists_congr fun b ↦ and_congr_right fun _ ↦ ?_)
  exact (exists_isCode_iff_mem_relativeDef hq (t := constructibleStage a b)).symm

/-! ### The hierarchy inside L[a] -/

/-- [The restriction of the hierarchy to an ordinal belongs to L[a]](goal). -/
theorem exists_stageFunction (β : Ordinal.{u}) :
    ∃ F, ∀ c < β, ∀ y, Related (constructibleModel a) F (constructibleOrdinal a c) y ↔
      y = constructibleStage a c := by
  let M := constructibleModel a
  have hM : SatisfiesZF M := relativeConstructibleClass_satisfiesZF a
  obtain ⟨q, hq⟩ := exists_isPairing (N := constructibleOmega a) hM
  let P : M.Carrier := constructibleOrdinal a β
  obtain ⟨R, hR, hwf⟩ := exists_membershipRelation hM P
  obtain ⟨F, -, -, -, hF, hFG⟩ := exists_recursion hM hwf
    (G := fun _ S y ↦ ∀ x, M.mem x y ↔ ∃ e, M.mem e S ∧ ∃ c t, M.IsKuratowskiPair c t e ∧
      ∃ m p, IsCode (constructibleOmega a) q (constructibleOracle a) t x m p)
    (by membership_definable) fun _ S ↦ by
      obtain ⟨y, hy⟩ := exists_iUnion hM (r := fun e x ↦ ∃ c t, M.IsKuratowskiPair c t e ∧
        ∃ m p, IsCode (constructibleOmega a) q (constructibleOracle a) t x m p)
        (by membership_definable) S fun e _ ↦ by
          by_cases h : ∃ c t, M.IsKuratowskiPair c t e
          · obtain ⟨c, t, h⟩ := h
            obtain ⟨pow, hpow⟩ := hM.power_set t
            obtain ⟨y, hy⟩ := exists_separation hM (p := fun x ↦ ∃ m p,
              IsCode (constructibleOmega a) q (constructibleOracle a) t x m p)
              (by membership_definable) pow
            refine ⟨y, fun x ↦ (hy x).trans ⟨fun h' ↦ ⟨c, t, h, h'.2⟩, ?_⟩⟩
            rintro ⟨c', t', h', m, p, hc⟩
            obtain ⟨rfl, rfl⟩ := pair_injective hM h h'
            refine ⟨(hpow x).mpr fun z hz ↦ ?_, m, p, hc⟩
            obtain ⟨-, -, E, -, hx⟩ := hc
            exact ((hx z).mp hz).1
          · obtain ⟨y, hy⟩ := hM.empty_set
            exact ⟨y, fun x ↦ ⟨fun hx ↦ (hy x hx).elim, fun ⟨c, t, h', _⟩ ↦ (h ⟨c, t, h'⟩).elim⟩⟩
      exact ⟨y, hy, fun y' hy' ↦ hM.extensionality _ _ fun x ↦ (hy' x).trans (hy x).symm⟩
  refine ⟨F, fun c ↦ ?_⟩
  induction c using WellFoundedLT.induction with
  | _ c ih =>
    intro hc
    have hcP : M.mem (constructibleOrdinal a c) P := constructibleOrdinal_mem_iff.mpr hc
    obtain ⟨y, hy, hyu⟩ := hF _ hcP
    suffices h : y = constructibleStage a c by
      exact fun y' ↦ ⟨fun h' ↦ (hyu y' h').trans h, fun h' ↦ h'.trans h.symm ▸ hy⟩
    obtain ⟨S, hS⟩ := exists_isPredecessorGraph hM (P := P) (R := R) (constructibleOrdinal a c)
      (f := Related M F) (by membership_definable) fun z hz _ ↦ hF z hz
    refine hM.extensionality _ _ fun x ↦ (hFG _ hcP S hS y hy x).trans
      (Iff.trans ?_ (mem_constructibleStage_iff hq).symm)
    constructor
    · rintro ⟨e, he, d, t, hp, h⟩
      obtain ⟨d', t', -, hd', ht', hp'⟩ := (hS e).mp he
      obtain ⟨rfl, rfl⟩ := pair_injective hM hp hp'
      obtain ⟨b, hb, rfl⟩ := mem_constructibleOrdinal_iff.mp ((hR _ _).mp hd').2.2
      obtain rfl := (ih b hb (hb.trans hc) t).mp ht'
      exact ⟨b, hb, h⟩
    · rintro ⟨b, hb, h⟩
      obtain ⟨e, he⟩ := exists_pair hM (constructibleOrdinal a b) (constructibleStage a b)
      have hbP : M.mem (constructibleOrdinal a b) P :=
        constructibleOrdinal_mem_iff.mpr (hb.trans hc)
      exact ⟨e, (hS e).mpr ⟨_, _, hbP, (hR _ _).mpr ⟨hbP, hcP, constructibleOrdinal_mem_iff.mpr hb⟩,
        (ih b hb (hb.trans hc) _).mpr rfl, he⟩, _, _, he, h⟩

/-! ### The canonical well-orders -/

/-- [Each stage has a well-order which belongs to L[a]](goal). -/
theorem exists_wellOrder_stage (o : Ordinal.{u}) :
    ∃ W, WellOrders (Related (constructibleModel a) W)
      {x | (constructibleModel a).mem x (constructibleStage a o)} := by
  let M := constructibleModel a
  have hM : SatisfiesZF M := relativeConstructibleClass_satisfiesZF a
  have hω := mem_omega_of_mem_numeral (relativeConstructibleClass_isTransitive a)
    (omega_mem_relativeConstructibleClass a)
  obtain ⟨q, hq⟩ := exists_isPairing (N := constructibleOmega a) hM
  obtain ⟨β, hβ⟩ : ∃ β, o + 1 = β := ⟨_, rfl⟩
  let P : M.Carrier := constructibleOrdinal a β
  obtain ⟨R, hR, hwf⟩ := exists_membershipRelation hM P
  obtain ⟨T, hT⟩ := exists_stageFunction (a := a) β
  let U : M.Carrier := constructibleStage a β
  -- The set x is a definable subset of the stage c.
  obtain ⟨App, hApp⟩ : ∃ App : M.Carrier → M.Carrier → Prop, ∀ c x, App c x ↔
      ∃ t, Related M T c t ∧
        ∃ m p, IsCode (constructibleOmega a) q (constructibleOracle a) t x m p :=
    ⟨_, fun _ _ ↦ Iff.rfl⟩
  have hAppD : Definable₂ M App := by
    simp only [Definable₂, hApp]
    membership_definable
  -- The stage c is the first one with this property.
  obtain ⟨Lev, hLev⟩ : ∃ Lev : M.Carrier → M.Carrier → Prop, ∀ c x, Lev c x ↔
      App c x ∧ ∀ d, M.mem d c → ¬ App d x := ⟨_, fun _ _ ↦ Iff.rfl⟩
  have hLevD : Definable₂ M Lev := by
    simp only [Definable₂, hLev]
    membership_definable
  obtain ⟨Sub, hSub⟩ : ∃ Sub : M.Carrier → M.Carrier → M.Carrier → M.Carrier → Prop,
      ∀ t W x x', Sub t W x x' ↔
        SubsetLess (constructibleOmega a) q (constructibleOracle a) t W x x' :=
    ⟨_, fun _ _ _ _ ↦ Iff.rfl⟩
  have hSubD : Definable₄ M Sub := by
    simp only [Definable₄, hSub]
    unfold SubsetLess CodeLess
    membership_definable
  -- The recursion step.
  obtain ⟨Less, hLess⟩ : ∃ Less : M.Carrier → M.Carrier → M.Carrier → M.Carrier → Prop,
      ∀ b S x x', Less b S x x' ↔ ∃ c, M.mem c b ∧ Lev c x ∧
        ((∃ c', M.mem c' b ∧ M.mem c c' ∧ Lev c' x') ∨
          (Lev c x' ∧ ∃ t W, Related M T c t ∧ Related M S c W ∧ Sub t W x x')) :=
    ⟨_, fun _ _ _ _ ↦ Iff.rfl⟩
  have hLessD : Definable₄ M Less := by
    simp only [Definable₄, hLess]
    membership_definable
  obtain ⟨F, -, -, -, hF, hFG⟩ := exists_recursion hM hwf
    (G := fun b S y ↦ ∀ e, M.mem e y ↔ ∃ x x', M.mem x U ∧ M.mem x' U ∧
      M.IsKuratowskiPair x x' e ∧ Less b S x x')
    (by membership_definable) fun b S ↦ by
      obtain ⟨y, hy, hy'⟩ := exists_relation hM (r := Less b S) (by membership_definable) U
      refine ⟨y, fun e ↦ ⟨fun he ↦ ?_, ?_⟩, fun y' h' ↦ ?_⟩
      · obtain ⟨x, x', hx, hx', hp⟩ := hy e he
        exact ⟨x, x', hx, hx', hp, ((hy' x x').mp ⟨e, he, hp⟩).2.2⟩
      · rintro ⟨x, x', hx, hx', hp, h⟩
        obtain ⟨e', he', hp'⟩ := (hy' x x').mpr ⟨hx, hx', h⟩
        rwa [pair_unique hM hp hp']
      · refine hM.extensionality _ _ fun e ↦ (h' e).trans ⟨?_, fun he ↦ ?_⟩
        · rintro ⟨x, x', hx, hx', hp, h⟩
          obtain ⟨e', he', hp'⟩ := (hy' x x').mpr ⟨hx, hx', h⟩
          rwa [pair_unique hM hp hp']
        · obtain ⟨x, x', hx, hx', hp⟩ := hy e he
          exact ⟨x, x', hx, hx', hp, ((hy' x x').mp ⟨e, he, hp⟩).2.2⟩
  have hApp' {c : Ordinal.{u}} (hc : c < β) (x : M.Carrier) :
      App (constructibleOrdinal a c) x ↔ x.1 ∈ relativeDef a (relativeStage a c) := by
    refine (hApp _ _).trans (Iff.trans ?_
      (exists_isCode_iff_mem_relativeDef hq (t := constructibleStage a c) (x := x)))
    exact ⟨fun ⟨t, ht, h⟩ ↦ (hT c hc t).mp ht ▸ h, fun h ↦ ⟨_, (hT c hc _).mpr rfl, h⟩⟩
  -- The level of a set.
  let l (x : M.Carrier) : Ordinal.{u} := sInf {c | x.1 ∈ relativeDef a (relativeStage a c)}
  have hl (x : M.Carrier) {c : Ordinal.{u}} (hc : x.1 ∈ relativeDef a (relativeStage a c)) :
      x.1 ∈ relativeDef a (relativeStage a (l x)) ∧ l x ≤ c :=
    ⟨csInf_mem (s := {c | x.1 ∈ relativeDef a (relativeStage a c)}) ⟨c, hc⟩, csInf_le' hc⟩
  have hLev' {c : Ordinal.{u}} (hc : c < β) {b : Ordinal.{u}} {x : M.Carrier}
      (hx : M.mem x (constructibleStage a b)) :
      Lev (constructibleOrdinal a c) x ↔ l x = c := by
    obtain ⟨d, hdb, hd⟩ := mem_relativeStage_iff.mp hx
    rw [hLev, hApp' hc]
    constructor
    · rintro ⟨h1, h2⟩
      obtain h | h := (hl x h1).2.eq_or_lt
      · exact h
      · exact (h2 _ (constructibleOrdinal_mem_iff.mpr h)
          ((hApp' (h.trans hc) x).mpr (hl x h1).1)).elim
    · rintro rfl
      refine ⟨(hl x hd).1, fun d' hd' h ↦ ?_⟩
      obtain ⟨e, he, rfl⟩ := mem_constructibleOrdinal_iff.mp hd'
      exact ((hl x ((hApp' (he.trans hc) x).mp h)).2.trans_lt he).false
  have key (b : Ordinal.{u}) : b < β → ∀ W, Related M F (constructibleOrdinal a b) W →
      WellOrders (Related M W) {x | M.mem x (constructibleStage a b)} := by
    induction b using WellFoundedLT.induction with
    | _ b ih =>
      intro hb W hW
      have hbP : M.mem (constructibleOrdinal a b) P := constructibleOrdinal_mem_iff.mpr hb
      obtain ⟨S, hS⟩ := exists_isPredecessorGraph hM (P := P) (R := R) (constructibleOrdinal a b)
        (f := Related M F) (by membership_definable) fun z hz _ ↦ hF z hz
      have hSF {c : Ordinal.{u}} (hc : c < b) (V : M.Carrier) :
          Related M S (constructibleOrdinal a c) V ↔ Related M F (constructibleOrdinal a c) V := by
        have hcP : M.mem (constructibleOrdinal a c) P :=
          constructibleOrdinal_mem_iff.mpr (hc.trans hb)
        constructor
        · rintro ⟨e, he, hp⟩
          obtain ⟨d', t', -, -, ht', hp'⟩ := (hS e).mp he
          obtain ⟨rfl, rfl⟩ := pair_injective hM hp hp'
          exact ht'
        · intro h
          obtain ⟨e, he⟩ := exists_pair hM (constructibleOrdinal a c) V
          exact ⟨e, (hS e).mpr ⟨_, _, hcP, (hR _ _).mpr
            ⟨hcP, hbP, constructibleOrdinal_mem_iff.mpr hc⟩, h, he⟩, he⟩
      have hstU {x : M.Carrier} (hx : M.mem x (constructibleStage a b)) : M.mem x U :=
        relativeStage_mono a hb.le hx
      have hWr {x x' : M.Carrier} (hx : M.mem x (constructibleStage a b))
          (hx' : M.mem x' (constructibleStage a b)) :
          Related M W x x' ↔ Less (constructibleOrdinal a b) S x x' := by
        have h := hFG _ hbP S hS W hW
        constructor
        · rintro ⟨e, he, hp⟩
          obtain ⟨y, y', -, -, hp', h'⟩ := (h e).mp he
          obtain ⟨rfl, rfl⟩ := pair_injective hM hp hp'
          exact h'
        · intro h'
          obtain ⟨e, he⟩ := exists_pair hM x x'
          exact ⟨e, (h e).mpr ⟨x, x', hstU hx, hstU hx', he, h'⟩, he⟩
      have hlb {x : M.Carrier} (hx : M.mem x (constructibleStage a b)) : l x < b := by
        obtain ⟨d, hdb, hd⟩ := mem_relativeStage_iff.mp hx
        exact (hl x hd).2.trans_lt hdb
      -- The order inside a level.
      refine WellOrders.of_levels (l := l) (s := fun x x' ↦ l x < b ∧
        ∃ V, Related M F (constructibleOrdinal a (l x)) V ∧
          Sub (constructibleStage a (l x)) V x x') (fun c ↦ ?_) fun x hx x' hx' ↦ ?_
      · by_cases hc : c < b
        · obtain ⟨V, hV, hVu⟩ := hF _ (constructibleOrdinal_mem_iff.mpr (hc.trans hb) :
            M.mem (constructibleOrdinal a c) P)
          have h1 := wellOrders_subsetLess hM hω hq (a := constructibleOracle a)
            (ih c hc (hc.trans hb) V hV)
          refine (h1.mono (D' := {x | x ∈ {x | M.mem x (constructibleStage a b)} ∧ l x = c})
            fun x hx ↦ ?_).congr fun x hx x' hx' ↦ ?_
          · obtain ⟨d, -, hd⟩ := mem_relativeStage_iff.mp hx.1
            have := (hl x hd).1
            rw [hx.2] at this
            exact (exists_isCode_iff_mem_relativeDef hq (t := constructibleStage a c)).mpr this
          · rw [hx.2, ← hSub]
            exact ⟨fun h ↦ ⟨hc, V, hV, h⟩, fun ⟨_, V', hV', h⟩ ↦ hVu V' hV' ▸ h⟩
        · refine ⟨fun x hx ↦ (hc (hx.2 ▸ hlb hx.1)).elim, fun D hD ⟨x, hx⟩ ↦ ?_⟩
          exact (hc ((hD hx).2 ▸ hlb (hD hx).1)).elim
      · rw [hWr hx hx', hLess]
        constructor
        · rintro ⟨c, hc, hcx, h⟩
          obtain ⟨c, hcb, rfl⟩ := mem_constructibleOrdinal_iff.mp hc
          obtain rfl := (hLev' (hcb.trans hb) hx).mp hcx
          obtain ⟨c', hc', hcc', hcx'⟩ | ⟨hcx', t, V, ht, hV, h⟩ := h
          · obtain ⟨c', hcb', rfl⟩ := mem_constructibleOrdinal_iff.mp hc'
            obtain rfl := (hLev' (hcb'.trans hb) hx').mp hcx'
            exact Or.inl (constructibleOrdinal_mem_iff.mp hcc')
          · obtain rfl := (hT _ (hcb.trans hb) _).mp ht
            exact Or.inr ⟨((hLev' (hcb.trans hb) hx').mp hcx').symm, hcb, V,
              (hSF hcb V).mp hV, h⟩
        · have hx1 : Lev (constructibleOrdinal a (l x)) x :=
            (hLev' ((hlb hx).trans hb) hx).mpr rfl
          have hx1' : Lev (constructibleOrdinal a (l x')) x' :=
            (hLev' ((hlb hx').trans hb) hx').mpr rfl
          rintro (h | ⟨h, -, V, hV, h'⟩)
          · exact ⟨_, constructibleOrdinal_mem_iff.mpr (hlb hx), hx1, Or.inl
              ⟨_, constructibleOrdinal_mem_iff.mpr (hlb hx'), constructibleOrdinal_mem_iff.mpr h,
                hx1'⟩⟩
          · exact ⟨_, constructibleOrdinal_mem_iff.mpr (hlb hx), hx1, Or.inr ⟨h ▸ hx1', _, V,
              (hT _ ((hlb hx).trans hb) _).mpr rfl, (hSF (hlb hx) V).mpr hV, h'⟩⟩
  have hoβ : o < β := hβ ▸ lt_add_one_iff.mpr le_rfl
  obtain ⟨W, hW, -⟩ :=
    hF _ (constructibleOrdinal_mem_iff.mpr hoβ : M.mem (constructibleOrdinal a o) P)
  exact ⟨W, key o hoβ W hW⟩

variable (a) in
/-- **[The class L[a] is a model of ZFC](goal)**. -/
theorem relativeConstructibleClass_satisfiesZFC : (constructibleModel a).SatisfiesZFC := by
  let M := constructibleModel a
  have hM : SatisfiesZF M := relativeConstructibleClass_satisfiesZF a
  refine ⟨hM.extensionality, hM.empty_set, hM.pairing, hM.union, hM.power_set, hM.infinity,
    hM.separation, hM.replacement, hM.foundation, fun X hX ↦ ?_⟩
  obtain ⟨o, ho⟩ := X.2
  let s : M.Carrier := constructibleStage a o
  have hs := relativeStage_isTransitive a o
  obtain ⟨W, hW⟩ := exists_wellOrder_stage (a := a) o
  -- The choice function takes the least element.
  obtain ⟨C, hC, hC'⟩ := exists_relation hM (r := fun x y ↦ M.mem x X ∧ M.mem y x ∧
    ∀ z, M.mem z x → ¬ Related M W z y) (by membership_definable) s
  refine ⟨C, fun e he ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨x, y, -, -, hp⟩ := hC e he
    obtain ⟨-, -, hx, hy, -⟩ := (hC' x y).mp ⟨e, he, hp⟩
    exact ⟨x, y, hx, hy, hp⟩
  · have hxs : M.mem x s := hs.mem_trans hx ho
    have hsub : {y | M.mem y x} ⊆ {y | M.mem y s} := fun y hy ↦ hs.mem_trans hy hxs
    obtain ⟨y, hy, hmin⟩ := hW.2 _ hsub (hX x hx)
    refine ⟨y, ⟨hy, (hC' x y).mpr ⟨hxs, hsub hy, hx, hy, hmin⟩⟩, fun y' ⟨hy', h'⟩ ↦ ?_⟩
    obtain ⟨-, -, -, -, hmin'⟩ := (hC' x y').mp h'
    obtain h | h | h := hW.1 y' (hsub hy') y (hsub hy)
    · exact h
    · exact (hmin y' hy' h).elim
    · exact (hmin' y hy h).elim

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
