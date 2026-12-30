module

public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.WellFounded
public import Mathlib.SetTheory.Cardinal.Order

/-!
# The Boolean-valued universe

Let B be a complete Boolean algebra. A name is a family of names with values in B. The value of
the membership a ∈ b and of the equality a = b of names is defined by recursion. The names with
these values are the Boolean-valued universe V^B of D. Scott and R. Solovay, over the types of Lean
as the ground model (T. Jech, *Set Theory*, Third Millennium Edition, Springer, 2003, Chapter 14).

This file proves the laws of equality, the lemma on mixtures and the maximum principle: a supremum
of an extensional B-valued function over all names is attained. -/

@[expose] public section

open Set

namespace Toolkit.Foundations.SetTheory

universe u

/-- [A name is a family of names with values in B](goal). -/
inductive BooleanName (B : Type u) : Type (u + 1)
  | mk (ι : Type u) (x : ι → BooleanName B) (b : ι → B) : BooleanName B

namespace BooleanName

variable {B : Type u}

/-- The index type of a name. -/
def Index : BooleanName B → Type u
  | mk ι _ _ => ι

/-- The members of the family. -/
def elt : (a : BooleanName B) → a.Index → BooleanName B
  | mk _ x _ => x

/-- The values of the family. -/
def val : (a : BooleanName B) → a.Index → B
  | mk _ _ b => b

variable [CompleteBooleanAlgebra B]

/-- [The Boolean value of a = b](goal). -/
def eqV : BooleanName B → BooleanName B → B
  | mk _ x b, mk _ y c =>
    (⨅ i, b i ⇨ ⨆ j, c j ⊓ eqV (x i) (y j)) ⊓ ⨅ j, c j ⇨ ⨆ i, b i ⊓ eqV (x i) (y j)

/-- [The Boolean value of a ∈ b](goal). -/
def memV (a b : BooleanName B) : B := ⨆ j, b.val j ⊓ eqV a (b.elt j)

theorem eqV_eq (a b : BooleanName B) : eqV a b =
    (⨅ i, a.val i ⇨ memV (a.elt i) b) ⊓ ⨅ j, b.val j ⇨ ⨆ i, a.val i ⊓ eqV (a.elt i) (b.elt j) := by
  cases a
  cases b
  rfl

theorem eqV_refl (a : BooleanName B) : eqV a a = ⊤ := by
  induction a with
  | mk ι x b ih =>
    refine top_unique (le_inf (le_iInf fun i ↦ ?_) (le_iInf fun i ↦ ?_))
    all_goals
      rw [le_himp_iff, top_inf_eq]
      exact le_iSup_of_le i (by rw [ih, inf_top_eq])

theorem eqV_comm (a b : BooleanName B) : eqV a b = eqV b a := by
  induction a generalizing b with
  | mk ι x c ih =>
    cases b with
    | mk κ y d =>
      simp only [eqV, ih]
      exact inf_comm _ _

theorem eqV_eq' (a b : BooleanName B) : eqV a b =
    (⨅ i, a.val i ⇨ memV (a.elt i) b) ⊓ ⨅ j, b.val j ⇨ memV (b.elt j) a := by
  rw [eqV_eq]
  simp only [memV, eqV_comm]

theorem eqV_inf_val_le (a b : BooleanName B) (i : a.Index) :
    eqV a b ⊓ a.val i ≤ memV (a.elt i) b := by
  rw [← le_himp_iff, eqV_eq']
  exact inf_le_left.trans (iInf_le _ i)

theorem val_le_memV (a : BooleanName B) (i : a.Index) : a.val i ≤ memV (a.elt i) a :=
  le_iSup_of_le i (by rw [eqV_refl, inf_top_eq])

theorem eqV_trans (a b c : BooleanName B) : eqV a b ⊓ eqV b c ≤ eqV a c := by
  induction a generalizing b c with
  | mk ι x d ih =>
    set a := mk ι x d
    rw [eqV_eq a c]
    refine le_inf (le_iInf fun i ↦ ?_) (le_iInf fun k ↦ ?_)
    · rw [le_himp_iff]
      calc eqV a b ⊓ eqV b c ⊓ a.val i ≤ eqV b c ⊓ memV (a.elt i) b :=
            le_inf (inf_le_left.trans inf_le_right)
              ((inf_le_inf_right _ inf_le_left).trans (eqV_inf_val_le a b i))
        _ ≤ memV (a.elt i) c := by
            rw [memV, inf_iSup_eq]
            refine iSup_le fun j ↦ ?_
            calc eqV b c ⊓ (b.val j ⊓ eqV (a.elt i) (b.elt j))
                ≤ memV (b.elt j) c ⊓ eqV (a.elt i) (b.elt j) := by
                  rw [← inf_assoc]
                  exact inf_le_inf_right _ (eqV_inf_val_le b c j)
              _ ≤ memV (a.elt i) c := by
                  rw [memV, iSup_inf_eq]
                  refine iSup_le fun k ↦ le_iSup_of_le k (le_inf (inf_le_left.trans inf_le_left) ?_)
                  exact (le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans
                    (ih i (b.elt j) (c.elt k))
    · rw [le_himp_iff]
      have h1 : eqV b c ⊓ c.val k ≤ memV (c.elt k) b := by
        rw [eqV_comm]
        exact eqV_inf_val_le c b k
      calc eqV a b ⊓ eqV b c ⊓ c.val k ≤ eqV a b ⊓ memV (c.elt k) b := by
            rw [inf_assoc]
            exact inf_le_inf_left _ h1
        _ ≤ ⨆ i, a.val i ⊓ eqV (a.elt i) (c.elt k) := by
            rw [memV, inf_iSup_eq]
            refine iSup_le fun j ↦ ?_
            calc eqV a b ⊓ (b.val j ⊓ eqV (c.elt k) (b.elt j))
                ≤ memV (b.elt j) a ⊓ eqV (c.elt k) (b.elt j) := by
                  rw [← inf_assoc, eqV_comm a b]
                  exact inf_le_inf_right _ (eqV_inf_val_le b a j)
              _ ≤ _ := by
                  rw [memV, iSup_inf_eq]
                  refine iSup_le fun i ↦ le_iSup_of_le i (le_inf (inf_le_left.trans inf_le_left) ?_)
                  rw [eqV_comm (b.elt j), eqV_comm (c.elt k)]
                  exact (inf_le_inf_right _ inf_le_right).trans (ih i (b.elt j) (c.elt k))

/-- [Equal names have the same members](goal). -/
theorem eqV_inf_memV_le (a b c : BooleanName B) : eqV a b ⊓ memV c a ≤ memV c b := by
  rw [memV, inf_iSup_eq]
  refine iSup_le fun i ↦ ?_
  calc eqV a b ⊓ (a.val i ⊓ eqV c (a.elt i)) ≤ memV (a.elt i) b ⊓ eqV c (a.elt i) := by
        rw [← inf_assoc]
        exact inf_le_inf_right _ (eqV_inf_val_le a b i)
    _ ≤ memV c b := by
        rw [memV, iSup_inf_eq]
        refine iSup_le fun j ↦ le_iSup_of_le j (le_inf (inf_le_left.trans inf_le_left) ?_)
        exact (le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans (eqV_trans _ _ _)

/-- [Equal names are members of the same names](goal). -/
theorem eqV_inf_memV_le' (a b c : BooleanName B) : eqV a b ⊓ memV a c ≤ memV b c := by
  rw [memV, inf_iSup_eq]
  refine iSup_le fun i ↦ le_iSup_of_le i (le_inf (inf_le_right.trans inf_le_left) ?_)
  rw [eqV_comm a b]
  exact (inf_le_inf_left _ inf_le_right).trans (eqV_trans _ _ _)

/-! ### Extensional functions, mixtures and the maximum principle -/

/-- [A B-valued function on names is extensional if it respects the equality of names](goal). -/
def Extensional (f : BooleanName B → B) : Prop := ∀ a b, eqV a b ⊓ f a ≤ f b

theorem Extensional.memV_left (c : BooleanName B) : Extensional fun a ↦ memV a c :=
  fun a b ↦ eqV_inf_memV_le' a b c

theorem Extensional.memV_right (c : BooleanName B) : Extensional fun a ↦ memV c a :=
  fun a b ↦ eqV_inf_memV_le a b c

theorem Extensional.eqV_left (c : BooleanName B) : Extensional fun a ↦ eqV a c := fun a b ↦ by
  rw [eqV_comm a b]
  exact eqV_trans _ _ _

theorem Extensional.eqV_right (c : BooleanName B) : Extensional fun a ↦ eqV c a := fun a b ↦ by
  rw [inf_comm]
  exact eqV_trans _ _ _

theorem Extensional.inf {f g : BooleanName B → B} (hf : Extensional f) (hg : Extensional g) :
    Extensional fun a ↦ f a ⊓ g a := fun a b ↦
  le_inf ((inf_le_inf_left _ inf_le_left).trans (hf a b))
    ((inf_le_inf_left _ inf_le_right).trans (hg a b))

theorem Extensional.sup {f g : BooleanName B → B} (hf : Extensional f) (hg : Extensional g) :
    Extensional fun a ↦ f a ⊔ g a := fun a b ↦ by
  rw [inf_sup_left]
  exact sup_le_sup (hf a b) (hg a b)

theorem Extensional.compl {f : BooleanName B → B} (hf : Extensional f) :
    Extensional fun a ↦ (f a)ᶜ := fun a b ↦ by
  rw [le_compl_iff_disjoint_right, disjoint_iff, inf_right_comm, eqV_comm]
  exact bot_unique ((inf_le_inf_right _ (hf b a)).trans (inf_compl_eq_bot (a := f a)).le)

theorem Extensional.himp {f g : BooleanName B → B} (hf : Extensional f) (hg : Extensional g) :
    Extensional fun a ↦ f a ⇨ g a := by
  simp only [himp_eq]
  exact hg.sup hf.compl

theorem Extensional.iSup {ι : Sort*} {f : ι → BooleanName B → B} (hf : ∀ i, Extensional (f i)) :
    Extensional fun a ↦ ⨆ i, f i a := fun a b ↦ by
  rw [inf_iSup_eq]
  exact iSup_mono fun i ↦ hf i a b

theorem Extensional.iInf {ι : Sort*} {f : ι → BooleanName B → B} (hf : ∀ i, Extensional (f i)) :
    Extensional fun a ↦ ⨅ i, f i a := fun a b ↦
  le_iInf fun i ↦ (inf_le_inf_left _ (iInf_le _ i)).trans (hf i a b)

theorem Extensional.const (c : B) : Extensional fun _ : BooleanName B ↦ c := fun _ _ ↦ inf_le_right

/-- For [an extensional function](hyp:hf), [a value at a member of b is bounded by the values at the
family of b](goal). -/
theorem Extensional.memV_inf_le {f : BooleanName B → B} (hf : Extensional f)
    (a b : BooleanName B) : memV a b ⊓ f a ≤ ⨆ j, b.val j ⊓ f (b.elt j) := by
  rw [memV, iSup_inf_eq]
  refine iSup_mono fun j ↦ le_inf (inf_le_left.trans inf_le_left) ?_
  exact (inf_le_inf_right _ inf_le_right).trans (hf _ _)

/-- **The mixing lemma**: for [pairwise disjoint elements bᵢ of B](hyp:hb) and names xᵢ [there is a
name that is equal to xᵢ with value at least bᵢ](goal). -/
theorem exists_mixture {ι : Type u} {b : ι → B} (hb : Pairwise fun i j ↦ Disjoint (b i) (b j))
    (x : ι → BooleanName B) : ∃ m, ∀ i, b i ≤ eqV m (x i) := by
  refine ⟨mk (Σ i, (x i).Index) (fun p ↦ (x p.1).elt p.2) fun p ↦ b p.1 ⊓ (x p.1).val p.2,
    fun i ↦ ?_⟩
  rw [eqV_eq']
  refine le_inf (le_iInf fun p ↦ ?_) (le_iInf fun j ↦ ?_)
  · rw [le_himp_iff]
    change b i ⊓ (b p.1 ⊓ (x p.1).val p.2) ≤ memV ((x p.1).elt p.2) (x i)
    obtain ⟨k, j⟩ := p
    by_cases h : i = k
    · subst h
      exact (inf_le_right.trans inf_le_right).trans (val_le_memV (x i) j)
    · rw [← inf_assoc, (hb h).eq_bot, bot_inf_eq]
      exact bot_le
  · rw [le_himp_iff]
    refine le_iSup_of_le (⟨i, j⟩ : Σ i, (x i).Index) ?_
    change b i ⊓ (x i).val j ≤ b i ⊓ (x i).val j ⊓ eqV ((x i).elt j) ((x i).elt j)
    rw [eqV_refl, inf_top_eq]

/-- A family in a complete Boolean algebra has [a disjoint refinement with the same
supremum](goal). -/
theorem exists_disjoint_refinement {ι : Type u} (b : ι → B) :
    ∃ c : ι → B, (∀ i, c i ≤ b i) ∧ (Pairwise fun i j ↦ Disjoint (c i) (c j)) ∧
      ⨆ i, c i = ⨆ i, b i := by
  let r : ι → ι → Prop := WellOrderingRel
  have hr : IsWellOrder ι r := WellOrderingRel.isWellOrder
  let c (i : ι) : B := b i ⊓ (⨆ j, ⨆ _ : r j i, b j)ᶜ
  have hlt (i j : ι) (h : r j i) : Disjoint (c i) (c j) := by
    refine Disjoint.mono_right (inf_le_left : c j ≤ b j) ?_
    refine Disjoint.mono_left (inf_le_right : c i ≤ _) (disjoint_compl_left.mono_right ?_)
    exact le_iSup₂_of_le j h le_rfl
  refine ⟨c, fun i ↦ inf_le_left, fun i j hij ↦ ?_, le_antisymm (iSup_mono fun i ↦ inf_le_left)
    (iSup_le fun i ↦ ?_)⟩
  · rcases trichotomous_of r i j with h | h | h
    · exact (hlt j i h).symm
    · exact absurd h hij
    · exact hlt i j h
  · induction i using hr.wf.induction with
    | h i ih =>
      have h1 : b i = c i ⊔ b i ⊓ ⨆ j, ⨆ _ : r j i, b j := by
        change b i = b i ⊓ (⨆ j, ⨆ _ : r j i, b j)ᶜ ⊔ b i ⊓ ⨆ j, ⨆ _ : r j i, b j
        rw [← inf_sup_left, compl_sup_eq_top, inf_top_eq]
      rw [h1]
      exact sup_le (le_iSup c i) (inf_le_right.trans (iSup₂_le ih))

/-- **Mixtures of witnesses**: let f be [an extensional function](hyp:hf). For names xᵢ [there is a
name at which the value of f is at least all the values f(xᵢ)](goal). -/
theorem Extensional.exists_iSup_le {f : BooleanName B → B} (hf : Extensional f) {ι : Type u}
    (x : ι → BooleanName B) : ∃ m, ⨆ i, f (x i) ≤ f m := by
  obtain ⟨c, hc, hd, hs⟩ := exists_disjoint_refinement fun i ↦ f (x i)
  obtain ⟨m, hm⟩ := exists_mixture hd x
  refine ⟨m, hs ▸ iSup_le fun i ↦ (le_inf (hm i) (hc i)).trans ?_⟩
  rw [eqV_comm]
  exact hf (x i) m

/-- **The maximum principle**: [the supremum of the values of an extensional function](hyp:hf) [is
attained](goal). -/
theorem Extensional.exists_eq_iSup {f : BooleanName B → B} (hf : Extensional f) :
    ∃ m, f m = ⨆ a, f a := by
  choose x hx using fun b : range f ↦ b.2
  obtain ⟨m, hm⟩ := hf.exists_iSup_le x
  refine ⟨m, le_antisymm (le_iSup f m) ((iSup_le fun a ↦ ?_).trans hm)⟩
  exact le_iSup_of_le ⟨f a, a, rfl⟩ (hx ⟨f a, a, rfl⟩).ge

end BooleanName

end Toolkit.Foundations.SetTheory
