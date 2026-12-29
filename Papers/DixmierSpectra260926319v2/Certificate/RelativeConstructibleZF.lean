module

public import Papers.DixmierSpectra260926319v2.Certificate.ReflectionPrinciple
public import Papers.DixmierSpectra260926319v2.Certificate.RelativeConstructibility
public import Toolkit.Foundations.SetTheory.MembershipRank

/-!
# The class L[a] is a model of ZF

The class L[a] of the sets constructible from a contains a ∩ L[a] and all ordinals, and it satisfies
the axioms of ZF. Separation follows from the reflection principle: a formula has the same meaning
in L[a] and in some stage, so the set which it defines belongs to the next stage. For the other
axioms it suffices that each subset of L[a] is contained in a stage, and that each stage belongs to
L[a]. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open FirstOrder FirstOrder.Language Order
open Papers.DixmierSpectra260926319v2.ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)
open Toolkit.Foundations.SetTheory.MembershipDefinability

universe u

/-! ### Subsets of a stage which are definable in the language of set theory -/

/-- The language of set theory is contained in the language with an additional predicate. -/
def membershipToRelative : MembershipLanguage →ᴸ relativeMembershipLanguage where
  onFunction := fun _ f ↦ nomatch f
  onRelation := fun n r ↦ match n, r with
    | 2, _ => RelativeRelation.membership

variable (a : ZFSet.{u})

/-- [A subset of s defined in (s, ∈) by a formula with parameters belongs to Def(s)](goal). -/
theorem mem_relativeDef_of_definable {s x : ZFSet.{u}}
    {p : (setMembershipModel {z | z ∈ s}).Carrier → Prop}
    (hp : Definable₁ (setMembershipModel {z | z ∈ s}) p) (hx : ∀ z, z ∈ x ↔ ∃ h : z ∈ s, p ⟨z, h⟩) :
    x ∈ relativeDef a s := by
  refine mem_relativeDef_iff.mpr ⟨fun z hz ↦ ((hx z).mp hz).1, ?_⟩
  obtain ⟨φ, hφ⟩ := hp
  by_cases hs : ∃ c, c ∈ s
  · obtain ⟨c, hc⟩ := hs
    obtain ⟨n, ψ, params, hψ⟩ := exists_boundedFormula φ ⟨c, hc⟩
    let _ := relativeMembershipStructure a s
    let _ : MembershipLanguage.Structure {z : ZFSet.{u} // z ∈ s} :=
      (setMembershipModel {z | z ∈ s}).instMembershipLanguageStructure
    have hexp : membershipToRelative.IsExpansionOn {z : ZFSet.{u} // z ∈ s} := by
      refine ⟨fun f ↦ (nomatch f), fun {n} r xs ↦ ?_⟩
      match n, r with
      | 2, _ => rfl
    refine ⟨n, params, membershipToRelative.onFormula
      (ψ.toFormula.relabel (Sum.elim Empty.elim (Fin.lastCases none some))), fun z ↦ ?_⟩
    rw [LHom.realize_onFormula, Formula.realize_relabel, BoundedFormula.realize_toFormula, hx]
    have h1 (z : (setMembershipModel {z | z ∈ s}).Carrier) :
        (setMembershipModel {z | z ∈ s}).realizesBounded ψ (Fin.snoc params z) ↔ p z := by
      refine Iff.trans ?_ (hφ fun _ ↦ z)
      rw [← hψ, Fin.append_right_eq_snoc]
    refine (exists_prop_of_true z.2).trans ((h1 z).symm.trans (iff_of_eq ?_))
    refine congrArg₂ (fun (v : Empty → {z : ZFSet.{u} // z ∈ s}) w ↦ ψ.Realize v w)
      (Subsingleton.elim _ _) (funext fun i ↦ ?_)
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp only [Function.comp_apply, Sum.elim_inr, Fin.lastCases_last]
      exact Fin.snoc_last (α := fun _ ↦ (setMembershipModel {z | z ∈ s}).Carrier) z params
    · simp only [Function.comp_apply, Sum.elim_inr, Fin.lastCases_castSucc]
      exact Fin.snoc_castSucc (α := fun _ ↦ (setMembershipModel {z | z ∈ s}).Carrier) z params i
  · exact ⟨0, Fin.elim0, ⊥, fun z ↦ (hs ⟨_, z.2⟩).elim⟩

/-- [Each stage is an element of the next one](goal). -/
theorem relativeStage_mem_add_one (o : Ordinal.{u}) :
    relativeStage a o ∈ relativeStage a (o + 1) := by
  rw [relativeStage_add_one]
  exact mem_relativeDef_of_definable a (p := fun _ ↦ True) (Definable.const _) fun z ↦
    ⟨fun h ↦ ⟨h, trivial⟩, fun ⟨h, _⟩ ↦ h⟩

/-! ### Sets of constructible sets -/

variable {a}

/-- [Each set of elements of L[a] is contained in a stage](goal). -/
theorem exists_subset_relativeStage {u : ZFSet.{u}}
    (h : ∀ x ∈ u, x ∈ relativeConstructibleClass a) :
    ∃ o, u ⊆ relativeStage a o := by
  choose f hf using fun x : u ↦ h x.1 x.2
  exact ⟨⨆ x, f x, fun x hx ↦ relativeStage_mono a (Ordinal.le_iSup f ⟨x, hx⟩) (hf ⟨x, hx⟩)⟩

lemma mem_relativeConstructibleClass_of_mem_stage {o : Ordinal.{u}} {x : ZFSet.{u}}
    (hx : x ∈ relativeStage a o) : x ∈ relativeConstructibleClass a := ⟨o, hx⟩

variable (a) in
/-- [The part of a which lies in L[a] is an element of L[a]](goal). -/
theorem oracle_inter_mem_relativeConstructibleClass :
    ZFSet.sep (fun x ↦ x ∈ relativeConstructibleClass a) a ∈ relativeConstructibleClass a := by
  obtain ⟨o, ho⟩ := exists_subset_relativeStage (a := a)
    (u := ZFSet.sep (fun x ↦ x ∈ relativeConstructibleClass a) a)
    fun x hx ↦ (ZFSet.mem_sep.mp hx).2
  refine ⟨o + 1, ?_⟩
  rw [relativeStage_add_one]
  convert oracle_inter_mem_relativeDef a (relativeStage a o) using 1
  ext x
  rw [ZFSet.mem_inter]
  exact ⟨fun hx ↦ ⟨(ZFSet.mem_sep.mp hx).1, ho hx⟩, fun hx ↦ ZFSet.mem_sep.mpr ⟨hx.1, _, hx.2⟩⟩

/-- [Each ordinal belongs to L[a]](goal). -/
theorem isOrdinal_mem_relativeConstructibleClass {o : ZFSet.{u}} (ho : o.IsOrdinal) :
    o ∈ relativeConstructibleClass a := by
  induction o using ZFSet.inductionOn with
  | _ o ih =>
    obtain ⟨c, hc⟩ := exists_subset_relativeStage (a := a) fun x hx ↦ ih x hx (ho.mem hx)
    -- The set of the ordinals of the stage c is an ordinal which contains o.
    let α : ZFSet.{u} := ZFSet.sep (fun x ↦ x.IsOrdinal) (relativeStage a c)
    have hs := relativeStage_isTransitive a c
    have hα : α ∈ relativeConstructibleClass a := by
      refine ⟨c + 1, ?_⟩
      rw [relativeStage_add_one]
      let K := setMembershipModel {z | z ∈ relativeStage a c}
      refine mem_relativeDef_of_definable a (p := fun x : K.Carrier ↦
        (∀ y, K.mem y x → ∀ z, K.mem z y → K.mem z x) ∧
          ∀ y, K.mem y x → ∀ z, K.mem z y → ∀ w, K.mem w z → K.mem w y) (by membership_definable)
        fun x ↦ ?_
      rw [ZFSet.mem_sep, ← exists_prop]
      refine exists_congr fun hx ↦ ?_
      rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun y hy z hz ↦ h1.mem_trans hz hy,
          fun y hy z hz w hw ↦ (h2 y.1 hy).mem_trans hw hz⟩
      · rintro ⟨h1, h2⟩
        have hyx {y : ZFSet.{u}} (hy : y ∈ x) := hs.mem_trans hy hx
        refine ⟨fun y hy z hz ↦ h1 ⟨y, hyx hy⟩ hy ⟨z, hs.mem_trans hz (hyx hy)⟩ hz,
          fun y hy z hz w hw ↦ ?_⟩
        have hzs := hs.mem_trans hz (hyx hy)
        exact h2 ⟨y, hyx hy⟩ hy ⟨z, hzs⟩ hz ⟨w, hs.mem_trans hw hzs⟩ hw
    have hαo : α.IsOrdinal := ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr
      ⟨fun y hy z hz ↦ ZFSet.mem_sep.mpr ⟨hs.mem_trans hz (ZFSet.mem_sep.mp hy).1,
        (ZFSet.mem_sep.mp hy).2.mem hz⟩, fun y hy ↦ (ZFSet.mem_sep.mp hy).2⟩
    have hoα : o ⊆ α := fun x hx ↦ ZFSet.mem_sep.mpr ⟨hc hx, ho.mem hx⟩
    obtain rfl | h := (ho.subset_iff_eq_or_mem hαo).mp hoα
    · exact hα
    · exact relativeConstructibleClass_isTransitive a hα h

/-- [The set ω is an ordinal](goal). -/
theorem isOrdinal_setOmega : ZFSet.IsOrdinal (ZFSet.omega.{u}) := by
  refine ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr ⟨fun y hy z hz ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := (mem_setOmega_iff _).mp hy
    induction n with
    | zero => exact (ZFSet.notMem_empty _ hz).elim
    | succ n ih =>
      rw [setNumeral_succ, ZFSet.mem_insert_iff] at hz
      obtain rfl | hz := hz
      · exact (mem_setOmega_iff _).mpr ⟨n, rfl⟩
      · exact ih ((mem_setOmega_iff _).mpr ⟨n, rfl⟩) hz
  · obtain ⟨n, rfl⟩ := (mem_setOmega_iff _).mp hy
    induction n with
    | zero => exact ZFSet.isOrdinal_empty
    | succ n ih => exact ZFSet.isOrdinal_succ (ih ((mem_setOmega_iff _).mpr ⟨n, rfl⟩))

/-! ### The axioms of ZF -/

/-- **Separation in L[a]**: [a definable part of an element of L[a] is an element of L[a]](goal). -/
theorem relativeConstructible_separation
    {p : (setMembershipModel (relativeConstructibleClass a)).Carrier → Prop}
    (hp : Definable₁ (setMembershipModel (relativeConstructibleClass a)) p)
    (A : (setMembershipModel (relativeConstructibleClass a)).Carrier) :
    ∃ b, ∀ x, (setMembershipModel (relativeConstructibleClass a)).mem x b ↔
      (setMembershipModel (relativeConstructibleClass a)).mem x A ∧ p x := by
  obtain ⟨φ, hφ⟩ := hp
  obtain ⟨n, ψ, params, hψ⟩ := exists_boundedFormula φ A
  have hp (x) : (setMembershipModel (relativeConstructibleClass a)).realizesBounded ψ
      (Fin.snoc params x) ↔ p x := by
    refine Iff.trans ?_ (hφ fun _ ↦ x)
    rw [← hψ, Fin.append_right_eq_snoc]
  -- The parameters and A lie in a stage, and ψ is reflected in a later stage.
  obtain ⟨o₀, hA⟩ := A.2
  choose c hc using fun i ↦ (params i).2
  obtain ⟨o, ho, hrefl⟩ := Reflection.exists_reflecting_stage (S := relativeStage a)
    (W := relativeConstructibleClass a) (fun b c h ↦ relativeStage_mono a h)
    (fun o _ ho1 x hx ↦ by
      obtain ⟨b, hb, hx⟩ := mem_relativeStage_iff.mp hx
      exact ⟨b + 1, ho1 b hb, by rwa [relativeStage_add_one]⟩)
    (fun x ↦ Iff.rfl) ψ (max o₀ (⨆ i, c i))
  have hAo : A.1 ∈ relativeStage a o :=
    relativeStage_mono a ((le_max_left _ _).trans ho.le) hA
  have hpo (i : Fin n) : (params i).1 ∈ relativeStage a o := relativeStage_mono a
    ((Ordinal.le_iSup c i).trans ((le_max_right _ _).trans ho.le)) (hc i)
  let K := setMembershipModel {z | z ∈ relativeStage a o}
  let params' (i : Fin n) : K.Carrier := ⟨_, hpo i⟩
  have hb : ZFSet.sep (fun x ↦ ∃ h : x ∈ relativeConstructibleClass a, p ⟨x, h⟩) A.1 ∈
      relativeConstructibleClass a := by
    refine ⟨o + 1, ?_⟩
    rw [relativeStage_add_one]
    refine mem_relativeDef_of_definable a (p := fun x : K.Carrier ↦
      K.mem x ⟨A.1, hAo⟩ ∧ K.realizesBounded ψ (Fin.snoc params' x)) ?_ fun x ↦ ?_
    · exact .and (.mem (isTerm_var _) (isTerm_const _))
        (Definable.realizesBounded ψ (isTerm_snoc (fun i ↦ isTerm_const _) (isTerm_var _)))
    · rw [ZFSet.mem_sep]
      have key (hx : x ∈ relativeStage a o) (hx' : x ∈ relativeConstructibleClass a) :
          K.realizesBounded ψ (Fin.snoc params' ⟨x, hx⟩) ↔ p ⟨x, hx'⟩ := by
        exact (hrefl _ _ (Reflection.snoc_val_eq (v := params') (w := params) (fun i ↦ rfl)
          (x := ⟨x, hx⟩) (y := ⟨x, hx'⟩) rfl)).trans (hp _)
      constructor
      · rintro ⟨hxA, hx', hpx⟩
        have hx := (relativeStage_isTransitive a o).mem_trans hxA hAo
        exact ⟨hx, hxA, (key hx hx').mpr hpx⟩
      · rintro ⟨hx, hxA, hpx⟩
        exact ⟨hxA, ⟨o, hx⟩, (key hx ⟨o, hx⟩).mp hpx⟩
  refine ⟨⟨_, hb⟩, fun x ↦ ?_⟩
  have h1 := ZFSet.mem_sep (p := fun x ↦ ∃ h : x ∈ relativeConstructibleClass a, p ⟨x, h⟩)
    (x := A.1) (y := x.1)
  exact h1.trans (and_congr_right fun _ ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨x.2, h⟩⟩)

variable (a) in
/-- **[The class L[a] is a model of ZF](goal)**. -/
theorem relativeConstructibleClass_satisfiesZF :
    SatisfiesZF (setMembershipModel (relativeConstructibleClass a)) := by
  let M := setMembershipModel (relativeConstructibleClass a)
  have htrans := relativeConstructibleClass_isTransitive a
  -- A definable class of elements of L[a] which is contained in a set belongs to L[a].
  have hset {p : M.Carrier → Prop} (hp : Definable₁ M p) (u : ZFSet.{u})
      (hu : ∀ x, p x → x.1 ∈ u) : ∃ b, ∀ x, M.mem x b ↔ p x := by
    obtain ⟨o, ho⟩ := exists_subset_relativeStage (a := a)
      (u := ZFSet.sep (fun x ↦ x ∈ relativeConstructibleClass a) u)
      fun x hx ↦ (ZFSet.mem_sep.mp hx).2
    obtain ⟨b, hb⟩ := relativeConstructible_separation hp
      ⟨relativeStage a o, o + 1, relativeStage_mem_add_one a o⟩
    exact ⟨b, fun x ↦ (hb x).trans ⟨And.right, fun h ↦
      ⟨ho (ZFSet.mem_sep.mpr ⟨hu x h, x.2⟩), h⟩⟩⟩
  refine ⟨fun x y h ↦ Subtype.ext (ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩), ?_, fun x y ↦ ?_,
    fun A ↦ ?_, fun A ↦ ?_, ?_, fun φ params A ↦ ?_, fun {n} φ params A hA ↦ ?_, fun A hA ↦ ?_⟩
  · exact (h ⟨z, htrans x.2 hz⟩).mp hz
  · exact (h ⟨z, htrans y.2 hz⟩).mpr hz
  · obtain ⟨b, hb⟩ := hset (p := fun _ ↦ False) (Definable.const _) ∅ fun x h ↦ h.elim
    exact ⟨b, fun x hx ↦ (hb x).mp hx⟩
  · exact hset (p := fun z ↦ z = x ∨ z = y) (by membership_definable) {x.1, y.1} fun z hz ↦ by
      obtain rfl | rfl := hz <;> simp
  · exact hset (p := fun z ↦ ∃ y, M.mem y A ∧ M.mem z y) (by membership_definable) A.1.sUnion
      fun z ⟨y, hy, hz⟩ ↦ ZFSet.mem_sUnion.mpr ⟨y.1, hy, hz⟩
  · exact hset (p := fun z ↦ ∀ y, M.mem y z → M.mem y A) (by membership_definable) A.1.powerset
      fun z hz ↦ ZFSet.mem_powerset.mpr fun y hy ↦ hz ⟨y, htrans z.2 hy⟩ hy
  · have hω : ZFSet.omega.{u} ∈ relativeConstructibleClass a :=
      isOrdinal_mem_relativeConstructibleClass isOrdinal_setOmega
    refine ⟨⟨ZFSet.omega, hω⟩, ⟨⟨∅, htrans hω ZFSet.omega_zero⟩,
      fun x ↦ ZFSet.notMem_empty _, ZFSet.omega_zero⟩, fun x hx ↦ ?_⟩
    have hx' : insert x.1 x.1 ∈ ZFSet.omega.{u} := ZFSet.omega_succ hx
    exact ⟨⟨_, htrans hω hx'⟩, fun y ↦ ZFSet.mem_insert_iff.trans
      (or_comm.trans (or_congr_right Subtype.ext_iff.symm)), hx'⟩
  · exact relativeConstructible_separation
      (p := fun x ↦ M.realizesBounded φ (Fin.snoc params x)) (Definable.realizesBounded φ
        (isTerm_snoc (fun i ↦ isTerm_const _) (isTerm_var _))) A
  · choose f hf hfu using hA
    let g (x : A.1) : ZFSet.{u} := (f ⟨x.1, htrans A.2 x.2⟩ x.2).1
    refine hset (p := fun y ↦ ∃ x, M.mem x A ∧
      M.realizesBounded φ (Fin.snoc (Fin.snoc params x) y)) ?_ (ZFSet.range g)
      fun y ⟨x, hx, hy⟩ ↦ ?_
    · refine .ex (.and (.mem (isTerm_var _) (isTerm_const _)) (Definable.realizesBounded φ ?_))
      exact isTerm_snoc (isTerm_snoc (fun i ↦ isTerm_const _) (isTerm_var _)) (isTerm_var _)
    · exact ZFSet.mem_range.mpr ⟨⟨x.1, hx⟩, congrArg Subtype.val (hfu x hx y hy).symm⟩
  · obtain ⟨x, hx⟩ := hA
    obtain ⟨y, hy, hy'⟩ := ZFSet.regularity A.1 fun h ↦ ZFSet.notMem_empty x.1 (h ▸ hx)
    refine ⟨⟨y, htrans A.2 hy⟩, hy, fun z hz hzA ↦ ?_⟩
    have : z.1 ∈ A.1 ∩ y := ZFSet.mem_inter.mpr ⟨hzA, hz⟩
    rw [hy'] at this
    exact ZFSet.notMem_empty _ this

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
