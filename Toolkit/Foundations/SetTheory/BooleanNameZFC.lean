module

public import Papers.DixmierSpectra260926319v2.Certificate.ZFCElementarySubmodel
public import Toolkit.Foundations.SetTheory.BooleanNameTruth
public import Toolkit.Foundations.SetTheory.MembershipRecursion

/-!
# The Boolean-valued universe is a model of ZFC

Let U be an ultrafilter on a complete Boolean algebra B. The names with values in B, modulo the
equalities with value in U, form a model of ZFC. The same holds for each set of names that contains
the witnesses of its formulas. This is the fundamental theorem of D. Scott and R. Solovay on
Boolean-valued models (T. Jech, *Set Theory*, Third Millennium Edition, Springer, 2003, Theorem
14.24). -/

@[expose] public section

open Set
open Papers.DixmierSpectra260926319v2.ModelTheory

namespace Toolkit.Foundations.SetTheory

universe u

open BooleanValuedTruth (BooleanUltrafilter)
open BooleanUltrafilterLemmas

namespace BooleanName

variable {B : Type u} [CompleteBooleanAlgebra B]

theorem memV_mk {J : Type u} (w : J → BooleanName B) (c : J → B) (z : BooleanName B) :
    memV z (mk J w c) = ⨆ j, c j ⊓ eqV z (w j) := rfl

/-- For [an extensional function](hyp:hf), [the infimum over the members of a name is the infimum
over its family](goal). -/
theorem Extensional.iInf_himp {f : BooleanName B → B} (hf : Extensional f) (a : BooleanName B) :
    ⨅ w, memV w a ⇨ f w = ⨅ i, a.val i ⇨ f (a.elt i) := by
  refine le_antisymm (le_iInf fun i ↦ (iInf_le _ (a.elt i)).trans
    (himp_le_himp_right (val_le_memV a i))) (le_iInf fun w ↦ ?_)
  rw [le_himp_iff, memV, inf_iSup_eq]
  refine iSup_le fun i ↦ ?_
  calc (⨅ i, a.val i ⇨ f (a.elt i)) ⊓ (a.val i ⊓ eqV w (a.elt i))
      ≤ f (a.elt i) ⊓ eqV w (a.elt i) := by
        rw [← inf_assoc]
        exact inf_le_inf_right _ ((inf_le_inf_right _ (iInf_le _ i)).trans himp_inf_le)
    _ ≤ f w := by
        rw [inf_comm, eqV_comm]
        exact hf _ _

/-- For [an extensional function](hyp:hf), [the supremum over the members of a name is the supremum
over its family](goal). -/
theorem Extensional.iSup_inf {f : BooleanName B → B} (hf : Extensional f) (a : BooleanName B) :
    ⨆ w, memV w a ⊓ f w = ⨆ i, a.val i ⊓ f (a.elt i) :=
  le_antisymm (iSup_le fun w ↦ hf.memV_inf_le w a)
    (iSup_le fun i ↦ le_iSup_of_le (a.elt i) (inf_le_inf_right _ (val_le_memV a i)))

/-- [Two names are equal to the extent that they have the same members](goal). -/
theorem le_eqV_iff {a b : BooleanName B} {c : B} :
    c ≤ eqV a b ↔ (∀ w, c ⊓ memV w a ≤ memV w b) ∧ ∀ w, c ⊓ memV w b ≤ memV w a := by
  rw [eqV_eq', ← (Extensional.memV_left b).iInf_himp, ← (Extensional.memV_left a).iInf_himp,
    le_inf_iff, le_iInf_iff, le_iInf_iff]
  simp only [le_himp_iff]

/-! ### Names of sets -/

/-- [The name of the empty set](goal). -/
def emptyN : BooleanName B := mk PEmpty (fun j ↦ nomatch j) fun j ↦ nomatch j

@[simp] theorem memV_emptyN (z : BooleanName B) : memV z emptyN = ⊥ :=
  bot_unique (iSup_le fun j ↦ nomatch j)

/-- [The name of an unordered pair](goal). -/
def pairN (a b : BooleanName B) : BooleanName B :=
  mk (ULift.{u} Bool) (fun t ↦ bif t.down then a else b) fun _ ↦ ⊤

@[simp] theorem memV_pairN (z a b : BooleanName B) : memV z (pairN a b) = eqV z a ⊔ eqV z b := by
  rw [pairN, memV_mk]
  refine le_antisymm (iSup_le fun ⟨t⟩ ↦ ?_) (sup_le ?_ ?_)
  · cases t
    · exact inf_le_right.trans le_sup_right
    · exact inf_le_right.trans le_sup_left
  · exact le_iSup_of_le ⟨true⟩ (le_inf le_top le_rfl)
  · exact le_iSup_of_le ⟨false⟩ (le_inf le_top le_rfl)

theorem pairN_congr (a b a' b' : BooleanName B) :
    eqV a a' ⊓ eqV b b' ≤ eqV (pairN a b) (pairN a' b') := by
  refine le_eqV_iff.2 ⟨fun w ↦ ?_, fun w ↦ ?_⟩ <;> rw [memV_pairN, memV_pairN, inf_sup_left]
  · refine sup_le_sup ((le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans
      (eqV_trans _ _ _)) ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans
      (eqV_trans _ _ _))
  · rw [eqV_comm a, eqV_comm b]
    refine sup_le_sup ((le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans
      (eqV_trans _ _ _)) ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans
      (eqV_trans _ _ _))

/-- [The name of an ordered pair](goal), in the sense of Kuratowski. -/
def kpairN (a b : BooleanName B) : BooleanName B := pairN (pairN a a) (pairN a b)

theorem kpairN_congr (a b a' b' : BooleanName B) :
    eqV a a' ⊓ eqV b b' ≤ eqV (kpairN a b) (kpairN a' b') :=
  (le_inf ((le_inf inf_le_left inf_le_left).trans (pairN_congr _ _ _ _))
    (pairN_congr _ _ _ _)).trans (pairN_congr _ _ _ _)

theorem Extensional.kpairN_left {f : BooleanName B → B} (hf : Extensional f) (b : BooleanName B) :
    Extensional fun a ↦ f (kpairN a b) := fun a a' ↦ by
  refine (inf_le_inf_right _ ?_).trans (hf _ _)
  exact (le_inf le_rfl (le_top.trans (eqV_refl b).ge)).trans (kpairN_congr _ _ _ _)

theorem Extensional.kpairN_right {f : BooleanName B → B} (hf : Extensional f) (a : BooleanName B) :
    Extensional fun b ↦ f (kpairN a b) := fun b b' ↦ by
  refine (inf_le_inf_right _ ?_).trans (hf _ _)
  exact (le_inf (le_top.trans (eqV_refl a).ge) le_rfl).trans (kpairN_congr _ _ _ _)

/-- [The name of the union](goal). -/
def unionN (a : BooleanName B) : BooleanName B :=
  mk (Σ i : a.Index, (a.elt i).Index) (fun p ↦ (a.elt p.1).elt p.2)
    fun p ↦ a.val p.1 ⊓ (a.elt p.1).val p.2

theorem memV_unionN (z a : BooleanName B) : memV z (unionN a) = ⨆ y, memV y a ⊓ memV z y := by
  rw [(Extensional.memV_right z).iSup_inf, unionN, memV_mk, iSup_sigma]
  refine iSup_congr fun i ↦ ?_
  simp only [inf_assoc]
  rw [memV, inf_iSup_eq]

/-- [The name of the power set](goal). -/
def powerN (a : BooleanName B) : BooleanName B :=
  mk (a.Index → B) (fun f ↦ mk a.Index a.elt fun i ↦ f i ⊓ a.val i) fun _ ↦ ⊤

theorem memV_powerN (z a : BooleanName B) : memV z (powerN a) = ⨅ w, memV w z ⇨ memV w a := by
  rw [powerN, memV_mk]
  simp only [top_inf_eq]
  refine le_antisymm (iSup_le fun f ↦ le_iInf fun w ↦ ?_)
    (le_iSup_of_le (fun i ↦ memV (a.elt i) z) ?_)
  · rw [le_himp_iff]
    refine (eqV_inf_memV_le _ _ _).trans ?_
    rw [memV_mk]
    exact iSup_mono fun i ↦ inf_le_inf_right _ inf_le_right
  · refine le_eqV_iff.2 ⟨fun w ↦ ?_, fun w ↦ ?_⟩
    · rw [memV_mk]
      have h1 : (⨅ w, memV w z ⇨ memV w a) ⊓ memV w z ≤ memV w a :=
        (inf_le_inf_right _ (iInf_le _ w)).trans himp_inf_le
      refine (le_inf h1 inf_le_right).trans ?_
      rw [memV, iSup_inf_eq]
      refine iSup_mono fun i ↦ le_inf (le_inf ?_ (inf_le_left.trans inf_le_left))
        (inf_le_left.trans inf_le_right)
      exact (inf_le_inf_right _ inf_le_right).trans (eqV_inf_memV_le' _ _ _)
    · rw [memV_mk, inf_iSup_eq]
      refine iSup_le fun i ↦ inf_le_right.trans ?_
      rw [inf_comm, eqV_comm]
      exact (inf_le_inf_left _ inf_le_left).trans (eqV_inf_memV_le' _ _ _)

/-- [The name of the successor x ∪ {x}](goal). -/
def succN (a : BooleanName B) : BooleanName B :=
  mk (Option a.Index) (fun o ↦ o.elim a a.elt) fun o ↦ o.elim ⊤ a.val

theorem memV_succN (z a : BooleanName B) : memV z (succN a) = memV z a ⊔ eqV z a := by
  rw [succN, memV_mk, iSup_option, sup_comm]
  simp only [Option.elim_none, Option.elim_some, top_inf_eq]
  rfl

theorem succN_congr (a b : BooleanName B) : eqV a b ≤ eqV (succN a) (succN b) := by
  refine le_eqV_iff.2 ⟨fun w ↦ ?_, fun w ↦ ?_⟩ <;> rw [memV_succN, memV_succN, inf_sup_left]
  · exact sup_le_sup (eqV_inf_memV_le _ _ _) (by rw [inf_comm]; exact eqV_trans _ _ _)
  · rw [eqV_comm a]
    exact sup_le_sup (eqV_inf_memV_le _ _ _) (by rw [inf_comm]; exact eqV_trans _ _ _)

/-- [The name of a natural number](goal). -/
def natN : ℕ → BooleanName B
  | 0 => emptyN
  | n + 1 => succN (natN n)

/-- [The name of the set of the natural numbers](goal). -/
def omegaN : BooleanName B := mk (ULift.{u} ℕ) (fun n ↦ natN n.down) fun _ ↦ ⊤

theorem memV_omegaN (z : BooleanName B) : memV z omegaN = ⨆ n : ℕ, eqV z (natN n) := by
  rw [omegaN, memV_mk, iSup_ulift]
  simp only [top_inf_eq]

/-- [The name of the set of the members of a that satisfy f](goal). -/
def sepN (a : BooleanName B) (f : BooleanName B → B) : BooleanName B :=
  mk a.Index a.elt fun i ↦ a.val i ⊓ f (a.elt i)

theorem memV_sepN {f : BooleanName B → B} (hf : Extensional f) (z a : BooleanName B) :
    memV z (sepN a f) = memV z a ⊓ f z := by
  rw [sepN, memV_mk, memV, iSup_inf_eq]
  refine iSup_congr fun i ↦ ?_
  apply le_antisymm
  · refine le_inf (inf_le_inf_right _ inf_le_left) ?_
    rw [eqV_comm, inf_comm]
    exact (inf_le_inf_left _ inf_le_right).trans (hf _ _)
  · exact le_inf (le_inf (inf_le_left.trans inf_le_left)
      ((inf_le_inf_right _ inf_le_right).trans (hf _ _))) (inf_le_left.trans inf_le_right)

/-! ### The axioms of ZF -/

variable (U : BooleanUltrafilter B)

/-- [The class of a name in the structure of all names](goal). -/
def cls (a : BooleanName B) : (nameModel U (univ : Set (BooleanName B))).Carrier :=
  nameClass U ⟨a, mem_univ a⟩

theorem cls_surjective : Function.Surjective (cls U) := fun x ↦
  let ⟨a, ha⟩ := nameClass_surjective U x
  ⟨a.1, ha⟩

theorem cls_eq_iff {a b : BooleanName B} : cls U a = cls U b ↔ eqV a b ∈ U.carrier :=
  nameClass_eq_iff U

theorem mem_cls_iff {a b : BooleanName B} :
    (nameModel U univ).mem (cls U a) (cls U b) ↔ memV a b ∈ U.carrier := Iff.rfl

theorem realizes_cls_iff {n : ℕ} (φ : MembershipLanguage.BoundedFormula Empty n)
    (v : Fin n → BooleanName B) :
    (nameModel U univ).realizesBounded φ (fun i ↦ cls U (v i)) ↔ formulaV φ v ∈ U.carrier :=
  realizesBounded_nameModel_iff U witnessed_univ φ fun i ↦ (⟨v i, mem_univ _⟩ : (univ : Set _))

theorem cls_snoc {n : ℕ} (v : Fin n → BooleanName B) (a : BooleanName B) :
    (Fin.snoc (fun i ↦ cls U (v i)) (cls U a) : Fin (n + 1) → _) =
      fun i ↦ cls U ((Fin.snoc v a : Fin (n + 1) → _) i) := by
  funext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]

theorem isUnorderedPair_cls (a b : BooleanName B) :
    (nameModel U univ).IsUnorderedPair (cls U a) (cls U b) (cls U (pairN a b)) := fun x ↦ by
  obtain ⟨z, rfl⟩ := cls_surjective U x
  rw [mem_cls_iff, memV_pairN, U.sup_mem_iff, cls_eq_iff, cls_eq_iff]

/-- [The name of an ordered pair is an ordered pair](goal). -/
theorem isKuratowskiPair_cls (a b : BooleanName B) :
    (nameModel U univ).IsKuratowskiPair (cls U a) (cls U b) (cls U (kpairN a b)) :=
  ⟨cls U (pairN a a), cls U (pairN a b), fun x ↦ (isUnorderedPair_cls U a a x).trans (or_self_iff),
    isUnorderedPair_cls U a b, isUnorderedPair_cls U _ _⟩

theorem isSuccessor_cls (a : BooleanName B) :
    (nameModel U univ).IsSuccessor (cls U a) (cls U (succN a)) := fun x ↦ by
  obtain ⟨z, rfl⟩ := cls_surjective U x
  rw [mem_cls_iff, memV_succN, U.sup_mem_iff, cls_eq_iff, mem_cls_iff]

/-- [The structure of all names satisfies Replacement](goal). -/
theorem replacement_cls {n : ℕ} (φ : MembershipLanguage.BoundedFormula Empty (n + 2))
    (p : Fin n → BooleanName B) (a : BooleanName B)
    (h : ∀ x, memV x a ∈ U.carrier → ∀ y y',
      formulaV φ (Fin.snoc (Fin.snoc p x : Fin (n + 1) → _) y) ∈ U.carrier →
      formulaV φ (Fin.snoc (Fin.snoc p x : Fin (n + 1) → _) y') ∈ U.carrier →
        eqV y y' ∈ U.carrier) :
    ∃ b, ∀ y, memV y b ∈ U.carrier ↔ ∃ x, memV x a ∈ U.carrier ∧
      formulaV φ (Fin.snoc (Fin.snoc p x : Fin (n + 1) → _) y) ∈ U.carrier := by
  let f (x y : BooleanName B) : B := formulaV φ (Fin.snoc (Fin.snoc p x : Fin (n + 1) → _) y)
  have hf (x : BooleanName B) : Extensional (f x) := extensional_formulaV φ _
  have hf' (y : BooleanName B) : Extensional fun x ↦ f x y := extensional_formulaV' φ p y
  choose w hw using fun x ↦ (hf x).exists_eq_iSup
  -- the functional property has a value in the ultrafilter
  let F : B := ⨅ x, ⨅ y, ⨅ y', memV x a ⊓ f x y ⊓ f x y' ⇨ eqV y y'
  have hF : F ∈ U.carrier := by
    refine (iInf_mem_iff U ?_).2 fun x ↦ (iInf_mem_iff U ?_).2 fun y ↦ (iInf_mem_iff U ?_).2
      fun y' ↦ ?_
    · exact .iInf fun y ↦ .iInf fun y' ↦
        (((Extensional.memV_left a).inf (hf' y)).inf (hf' y')).himp (.const _)
    · exact .iInf fun y' ↦ (((Extensional.const _).inf (hf x)).inf (.const _)).himp (.eqV_left _)
    · exact ((Extensional.const _).inf (hf x)).himp (.eqV_right _)
    · rw [himp_mem_iff, inf_mem_iff, inf_mem_iff]
      exact fun h' ↦ h x h'.1.1 y y' h'.1.2 h'.2
  refine ⟨mk a.Index (fun i ↦ w (a.elt i)) fun i ↦ a.val i ⊓ f (a.elt i) (w (a.elt i)), fun y ↦ ?_⟩
  rw [memV_mk]
  constructor
  · intro hy
    have h1 : (⨆ x, memV x a ⊓ f x y) ∈ U.carrier := by
      refine U.upward (iSup_le fun i ↦ le_iSup_of_le (a.elt i) (le_inf ?_ ?_)) hy
      · exact (inf_le_left.trans inf_le_left).trans (val_le_memV a i)
      · rw [inf_comm, eqV_comm]
        exact (inf_le_inf_left _ inf_le_right).trans (hf _ _ _)
    obtain ⟨x, hx⟩ := (iSup_mem_iff U ((Extensional.memV_left a).inf (hf' y))).1 h1
    exact ⟨x, (inf_mem_iff U).1 hx⟩
  · rintro ⟨x, hx, hxy⟩
    refine U.upward ?_ (U.inf_mem hF ((inf_mem_iff U).2 ⟨hx, hxy⟩))
    refine (inf_le_inf_left _ ((hf' y).memV_inf_le x a)).trans ?_
    rw [inf_iSup_eq]
    refine iSup_mono fun i ↦ ?_
    have h1 : f (a.elt i) y ≤ f (a.elt i) (w (a.elt i)) := (le_iSup _ y).trans (hw (a.elt i)).ge
    refine le_inf (inf_le_right.trans (inf_le_inf_left _ h1)) ?_
    have h2 : F ≤ memV (a.elt i) a ⊓ f (a.elt i) y ⊓ f (a.elt i) (w (a.elt i)) ⇨
        eqV y (w (a.elt i)) := (iInf_le _ (a.elt i)).trans ((iInf_le _ y).trans (iInf_le _ _))
    refine (inf_le_inf h2 (le_inf (inf_le_inf_right _ (val_le_memV a i)) ?_)).trans himp_inf_le
    exact inf_le_right.trans h1

/-- [Every nonempty name has a minimal member](goal), with the full value. -/
theorem memV_le_iSup_minimal (x a : BooleanName B) :
    memV x a ≤ ⨆ x, memV x a ⊓ ⨅ y, memV y x ⇨ (memV y a)ᶜ := by
  induction x with
  | mk ι x b ih =>
    set z := mk ι x b
    set g : B := ⨅ y, memV y z ⇨ (memV y a)ᶜ with hg
    rw [(Extensional.memV_left a).compl.iInf_himp] at hg
    calc memV z a = memV z a ⊓ g ⊔ memV z a ⊓ gᶜ := by
          rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
      _ ≤ _ := by
        refine sup_le (le_iSup_of_le z le_rfl) (inf_le_right.trans ?_)
        rw [hg, compl_iInf]
        refine iSup_le fun i ↦ ?_
        exact (compl_le_of_compl_le le_himp).trans (ih i)

/-- **The axioms of ZF hold in the structure of all names**, for [every ultrafilter](hyp:U). -/
theorem satisfiesZF_nameModel_univ :
    ModelZF.SatisfiesZF (nameModel U (univ : Set (BooleanName B))) where
  extensionality x y h := by
    obtain ⟨a, rfl⟩ := cls_surjective U x
    obtain ⟨b, rfl⟩ := cls_surjective U y
    rw [cls_eq_iff]
    have h1 : (⨅ w, memV w a ⇨ memV w b) ⊓ (⨅ w, memV w b ⇨ memV w a) ∈ U.carrier := by
      refine U.inf_mem
        ((iInf_mem_iff U ((Extensional.memV_left a).himp (.memV_left b))).2 fun w ↦ ?_)
        ((iInf_mem_iff U ((Extensional.memV_left b).himp (.memV_left a))).2 fun w ↦ ?_)
      · exact (himp_mem_iff U).2 (h (cls U w)).1
      · exact (himp_mem_iff U).2 (h (cls U w)).2
    refine U.upward (le_eqV_iff.2 ⟨fun w ↦ ?_, fun w ↦ ?_⟩) h1
    · exact (inf_le_inf_right _ (inf_le_left.trans (iInf_le _ w))).trans himp_inf_le
    · exact (inf_le_inf_right _ (inf_le_right.trans (iInf_le _ w))).trans himp_inf_le
  empty_set := ⟨cls U emptyN, fun x hx ↦ by
    obtain ⟨z, rfl⟩ := cls_surjective U x
    rw [mem_cls_iff, memV_emptyN] at hx
    exact U.bot_not_mem hx⟩
  pairing x y := by
    obtain ⟨a, rfl⟩ := cls_surjective U x
    obtain ⟨b, rfl⟩ := cls_surjective U y
    exact ⟨_, isUnorderedPair_cls U a b⟩
  union x := by
    obtain ⟨a, rfl⟩ := cls_surjective U x
    refine ⟨cls U (unionN a), fun z ↦ ?_⟩
    obtain ⟨z, rfl⟩ := cls_surjective U z
    rw [mem_cls_iff, memV_unionN,
      iSup_mem_iff U ((Extensional.memV_left a).inf (.memV_right z)), (cls_surjective U).exists]
    simp only [inf_mem_iff, mem_cls_iff]
  power_set x := by
    obtain ⟨a, rfl⟩ := cls_surjective U x
    refine ⟨cls U (powerN a), fun z ↦ ?_⟩
    obtain ⟨z, rfl⟩ := cls_surjective U z
    rw [mem_cls_iff, memV_powerN,
      iInf_mem_iff U ((Extensional.memV_left z).himp (.memV_left a)), (cls_surjective U).forall]
    simp only [himp_mem_iff, mem_cls_iff]
  infinity := by
    refine ⟨cls U omegaN, ⟨cls U emptyN, fun x hx ↦ ?_, ?_⟩, fun x hx ↦ ?_⟩
    · obtain ⟨z, rfl⟩ := cls_surjective U x
      rw [mem_cls_iff, memV_emptyN] at hx
      exact U.bot_not_mem hx
    · rw [mem_cls_iff, memV_omegaN]
      refine U.upward (le_iSup_of_le 0 ?_) U.top_mem
      exact (eqV_refl emptyN).ge
    · obtain ⟨z, rfl⟩ := cls_surjective U x
      refine ⟨cls U (succN z), isSuccessor_cls U z, ?_⟩
      rw [mem_cls_iff, memV_omegaN] at hx ⊢
      exact U.upward (iSup_le fun n ↦ le_iSup_of_le (n + 1) (succN_congr _ _)) hx
  separation φ p x := by
    choose q hq using fun i ↦ cls_surjective U (p i)
    obtain rfl : (fun i ↦ cls U (q i)) = p := funext hq
    obtain ⟨a, rfl⟩ := cls_surjective U x
    refine ⟨cls U (sepN a fun z ↦ formulaV φ (Fin.snoc q z)), fun z ↦ ?_⟩
    obtain ⟨z, rfl⟩ := cls_surjective U z
    rw [mem_cls_iff, memV_sepN (extensional_formulaV φ q), inf_mem_iff, cls_snoc, realizes_cls_iff,
      mem_cls_iff]
  replacement φ p x h := by
    choose q hq using fun i ↦ cls_surjective U (p i)
    obtain rfl : (fun i ↦ cls U (q i)) = p := funext hq
    obtain ⟨a, rfl⟩ := cls_surjective U x
    simp only [(cls_surjective U).forall, (cls_surjective U).exists, cls_snoc, realizes_cls_iff,
      mem_cls_iff] at h ⊢
    obtain ⟨b, hb⟩ := replacement_cls U φ q a fun x hx y y' hy hy' ↦ by
      obtain ⟨z, -, hz⟩ := h x hx
      have h1 := (hz (cls U y) (by simpa only [cls_snoc, realizes_cls_iff] using hy)).trans
        (hz (cls U y') (by simpa only [cls_snoc, realizes_cls_iff] using hy')).symm
      exact (cls_eq_iff U).1 h1
    exact ⟨b, hb⟩
  foundation x hx := by
    obtain ⟨a, rfl⟩ := cls_surjective U x
    obtain ⟨z, hz⟩ := hx
    obtain ⟨z, rfl⟩ := cls_surjective U z
    obtain ⟨y, hy⟩ := (iSup_mem_iff U ((Extensional.memV_left a).inf (.iInf fun y ↦
      (Extensional.memV_right y).himp (.const _)))).1 (U.upward (memV_le_iSup_minimal z a) hz)
    rw [inf_mem_iff, iInf_mem_iff U ((Extensional.memV_left y).himp
      (Extensional.memV_left a).compl)] at hy
    refine ⟨cls U y, hy.1, fun w hw ↦ ?_⟩
    obtain ⟨w, rfl⟩ := cls_surjective U w
    exact (U.compl_mem_iff _).1 ((himp_mem_iff U).1 (hy.2 w) hw)

/-! ### Choice -/

section Least

variable {J : Type u} (r : J → J → Prop) (w : J → BooleanName B)

/-- [The value of the statement that z is the first of the names wⱼ that is a member of x](goal),
with respect to the order r. -/
def leastV (x z : BooleanName B) : B :=
  ⨆ j, (memV (w j) x ⊓ ⨅ k, ⨅ _ : r k j, (memV (w k) x)ᶜ) ⊓ eqV z (w j)

theorem extensional_leastV_left (z : BooleanName B) : Extensional fun x ↦ leastV r w x z :=
  .iSup fun j ↦ ((Extensional.memV_right (w j)).inf (.iInf fun k ↦ .iInf fun _ ↦
    (Extensional.memV_right (w k)).compl)).inf (.const _)

theorem extensional_leastV_right (x : BooleanName B) : Extensional (leastV r w x) :=
  .iSup fun j ↦ (Extensional.const _).inf (.eqV_left (w j))

theorem leastV_le_memV (x z : BooleanName B) : leastV r w x z ≤ memV z x :=
  iSup_le fun j ↦ by
    rw [eqV_comm, inf_comm]
    exact (inf_le_inf_left _ inf_le_left).trans (eqV_inf_memV_le' _ _ _)

/-- [Two first members of x are equal](goal). -/
theorem leastV_inf_le_eqV [Std.Trichotomous r] (x z z' : BooleanName B) :
    leastV r w x z ⊓ leastV r w x z' ≤ eqV z z' := by
  rw [leastV, iSup_inf_eq]
  refine iSup_le fun j ↦ ?_
  rw [leastV, inf_iSup_eq]
  refine iSup_le fun k ↦ ?_
  have hbot {j k : J} (h : r j k) :
      memV (w j) x ⊓ (⨅ l, ⨅ _ : r l k, (memV (w l) x)ᶜ) ≤ ⊥ :=
    (inf_le_inf_left _ (iInf₂_le j h)).trans inf_compl_eq_bot.le
  rcases trichotomous_of r j k with h | h | h
  · refine le_trans (le_inf ?_ ?_) ((hbot h).trans bot_le)
    · exact inf_le_left.trans (inf_le_left.trans inf_le_left)
    · exact inf_le_right.trans (inf_le_left.trans inf_le_right)
  · subst h
    rw [eqV_comm z']
    exact (inf_le_inf inf_le_right inf_le_right).trans (eqV_trans _ _ _)
  · refine le_trans (le_inf ?_ ?_) ((hbot h).trans bot_le)
    · exact inf_le_right.trans (inf_le_left.trans inf_le_left)
    · exact inf_le_left.trans (inf_le_left.trans inf_le_right)

/-- [If x contains one of the names wⱼ, then it has a first member](goal). -/
theorem memV_le_iSup_leastV [IsWellFounded J r] (x : BooleanName B) (j : J) :
    memV (w j) x ≤ ⨆ j, leastV r w x (w j) := by
  induction j using IsWellFounded.wf (r := r).induction with
  | h j ih =>
    set g : B := ⨅ k, ⨅ _ : r k j, (memV (w k) x)ᶜ with hg
    calc memV (w j) x = memV (w j) x ⊓ g ⊔ memV (w j) x ⊓ gᶜ := by
          rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
      _ ≤ _ := by
        refine sup_le (le_iSup_of_le j (le_iSup_of_le j ?_)) (inf_le_right.trans ?_)
        · rw [eqV_refl, inf_top_eq]
        · rw [hg, compl_iInf]
          refine iSup_le fun k ↦ ?_
          rw [compl_iInf]
          refine iSup_le fun hk ↦ ?_
          rw [compl_compl]
          exact ih k hk

/-- [A choice function for the family F](goal), given by the first members. -/
def choiceN (F : BooleanName B) : BooleanName B :=
  mk (F.Index × J) (fun p ↦ kpairN (F.elt p.1) (w p.2))
    fun p ↦ F.val p.1 ⊓ leastV r w (F.elt p.1) (w p.2)

theorem memV_choiceN (F q : BooleanName B) :
    memV q (choiceN r w F) = ⨆ x, ⨆ z, memV x F ⊓ leastV r w x z ⊓ eqV q (kpairN x z) := by
  rw [choiceN, memV_mk]
  apply le_antisymm
  · exact iSup_le fun p ↦ le_iSup_of_le (F.elt p.1) (le_iSup_of_le (w p.2)
      (inf_le_inf_right _ (inf_le_inf_right _ (val_le_memV F p.1))))
  · refine iSup_le fun x ↦ iSup_le fun z ↦ ?_
    rw [inf_assoc]
    refine (Extensional.memV_inf_le ((extensional_leastV_left r w z).inf
      ((Extensional.eqV_right q).kpairN_left z)) x F).trans (iSup_le fun i ↦ ?_)
    have h1 : leastV r w (F.elt i) z ≤ ⨆ j, leastV r w (F.elt i) (w j) ⊓ eqV z (w j) :=
      iSup_mono fun j ↦ le_inf (le_iSup_of_le j (le_inf inf_le_left
        (le_top.trans (eqV_refl _).ge))) inf_le_right
    refine (inf_le_inf_left _ (inf_le_inf_right _ h1)).trans ?_
    rw [iSup_inf_eq, inf_iSup_eq]
    refine iSup_le fun j ↦ le_iSup_of_le (i, j) (le_inf (le_inf inf_le_left ?_) ?_)
    · exact inf_le_right.trans (inf_le_left.trans inf_le_left)
    · exact (inf_le_right.trans (inf_le_inf_right _ inf_le_right)).trans
        ((Extensional.eqV_right q).kpairN_right (F.elt i) z (w j))

end Least

/-- **The axioms of ZFC hold in the structure of all names**, for [every ultrafilter](hyp:U). -/
theorem satisfiesZFC_nameModel_univ : (nameModel U (univ : Set (BooleanName B))).SatisfiesZFC := by
  have hZF := satisfiesZF_nameModel_univ U
  refine ⟨hZF.extensionality, hZF.empty_set, hZF.pairing, hZF.union, hZF.power_set, hZF.infinity,
    hZF.separation, hZF.replacement, hZF.foundation, fun X hX ↦ ?_⟩
  obtain ⟨F, rfl⟩ := cls_surjective U X
  let r : (unionN F).Index → (unionN F).Index → Prop := WellOrderingRel
  have hr : IsWellOrder _ r := WellOrderingRel.isWellOrder
  let w := (unionN F).elt
  have hext (q z : BooleanName B) :
      Extensional fun x ↦ memV x F ⊓ leastV r w x z ⊓ eqV q (kpairN x z) :=
    ((Extensional.memV_left F).inf (extensional_leastV_left r w z)).inf
      ((Extensional.eqV_right q).kpairN_left z)
  have hext' (q x : BooleanName B) :
      Extensional fun z ↦ memV x F ⊓ leastV r w x z ⊓ eqV q (kpairN x z) :=
    ((Extensional.const _).inf (extensional_leastV_right r w x)).inf
      ((Extensional.eqV_right q).kpairN_right x)
  have hmem (q : BooleanName B) : memV q (choiceN r w F) ∈ U.carrier ↔ ∃ x z,
      memV x F ∈ U.carrier ∧ leastV r w x z ∈ U.carrier ∧ cls U q = cls U (kpairN x z) := by
    rw [memV_choiceN, iSup_mem_iff U (.iSup fun z ↦ hext q z)]
    refine exists_congr fun x ↦ ?_
    rw [iSup_mem_iff U (hext' q x)]
    simp only [inf_mem_iff, and_assoc, cls_eq_iff]
  refine ⟨cls U (choiceN r w F), fun q hq ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨q, rfl⟩ := cls_surjective U q
    obtain ⟨x, z, hx, hz, hq⟩ := (hmem q).1 hq
    exact ⟨cls U x, cls U z, hx, U.upward (leastV_le_memV r w x z) hz,
      hq ▸ isKuratowskiPair_cls U x z⟩
  · obtain ⟨y, hy⟩ := hX x hx
    obtain ⟨x, rfl⟩ := cls_surjective U x
    obtain ⟨y, rfl⟩ := cls_surjective U y
    obtain ⟨z, hz⟩ : ∃ z, leastV r w x z ∈ U.carrier := by
      refine (iSup_mem_iff U (extensional_leastV_right r w x)).1 (U.upward ?_ (U.inf_mem hx hy))
      have h1 : memV x F ⊓ memV y x ≤ memV y (unionN F) := by
        rw [memV_unionN]
        exact le_iSup (fun x ↦ memV x F ⊓ memV y x) x
      calc memV x F ⊓ memV y x ≤ memV y (unionN F) ⊓ memV y x := le_inf h1 inf_le_right
        _ ≤ ⨆ j, (unionN F).val j ⊓ memV (w j) x := (Extensional.memV_left x).memV_inf_le y _
        _ ≤ ⨆ z, leastV r w x z := iSup_le fun j ↦ inf_le_right.trans
          ((memV_le_iSup_leastV r w x j).trans (iSup_le fun j ↦ le_iSup _ (w j)))
    refine ⟨cls U z, ⟨U.upward (leastV_le_memV r w x z) hz, cls U (kpairN x z),
      (hmem _).2 ⟨x, z, hx, hz, rfl⟩, isKuratowskiPair_cls U x z⟩, fun z' ⟨_, q, hq, hz'⟩ ↦ ?_⟩
    obtain ⟨z', rfl⟩ := cls_surjective U z'
    obtain ⟨q, rfl⟩ := cls_surjective U q
    obtain ⟨x₁, z₁, hx₁, hz₁, hq⟩ := (hmem q).1 hq
    obtain ⟨h1, h2⟩ := MembershipRecursion.pair_injective hZF hz'
      (hq ▸ isKuratowskiPair_cls U x₁ z₁)
    rw [cls_eq_iff] at h1
    rw [h2, cls_eq_iff, eqV_comm]
    refine U.upward (leastV_inf_le_eqV r w x z z₁) (U.inf_mem hz (U.upward
      (extensional_leastV_left r w z₁ x₁ x) (U.inf_mem ?_ hz₁)))
    rwa [eqV_comm]

/-- **The axioms of ZFC hold in the structure of a set of names** that [contains the witnesses of
its formulas](hyp:hN), for [every ultrafilter](hyp:U). -/
theorem satisfiesZFC_nameModel {N : Set (BooleanName B)} (hN : Witnessed N) :
    (nameModel U N).SatisfiesZFC :=
  Papers.DixmierSpectra260926319v2.Certificate.satisfiesZFC_of_elementaryEmbedding
    (nameModelEmbedding U hN) (satisfiesZFC_nameModel_univ U)

end BooleanName

end Toolkit.Foundations.SetTheory
