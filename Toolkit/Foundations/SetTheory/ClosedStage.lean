module

public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Stages that are closed under a function of countable sets

Let κ be a well-order with more than 𝔠 elements in which each element has at most 𝔠 predecessors,
such as the successor cardinal of 𝔠. Let F be a function that assigns an element of κ to each
countable subset of κ. This file proves that there is an arbitrarily large δ in κ such that F(A) < δ
for each countable set A of elements below δ (`exists_closed_stage`). This is the usual closure
argument for stages of cofinality ω₁. -/

@[expose] public section

open Set Cardinal

namespace Toolkit.Foundations.SetTheory

universe u

/-- Let [α have more than c elements](hyp:hα), such that [each of them has at most c
predecessors](hyp:hI). Then [a set of at most c elements](hyp:hS) [has a strict upper
bound](goal). -/
theorem exists_forall_lt_of_mk_le {α : Type u} [LinearOrder α] {c : Cardinal.{u}} (hc : ℵ₀ ≤ c)
    (hα : c < #α) (hI : ∀ a : α, #(Iic a) ≤ c) {S : Set α} (hS : #S ≤ c) : ∃ b, ∀ a ∈ S, a < b := by
  by_contra! hcon
  have h1 : (univ : Set α) ⊆ ⋃ a : S, Iic (a : α) := fun b _ ↦ by
    obtain ⟨a, ha, hb⟩ := hcon b
    exact mem_iUnion.2 ⟨⟨a, ha⟩, hb⟩
  have h2 : #α ≤ c := by
    rw [← mk_univ]
    refine (mk_le_mk_of_subset h1).trans ((mk_iUnion_le _).trans ?_)
    exact (mul_le_mul' hS (ciSup_le' fun a : S ↦ hI a)).trans_eq (mul_eq_self hc)
  exact hα.not_ge h2

/-- **Closed stages**: let κ be a well-order with [more than 𝔠 elements](hyp:hκ), such that [each of
them has at most 𝔠 predecessors](hyp:hI). For [each function F of countable subsets](hyp:F) [there
is a stage δ above a with F(A) < δ for all countable sets A of elements below δ](goal). -/
theorem exists_closed_stage {κ : Type u} [LinearOrder κ] [WellFoundedLT κ] (hκ : 𝔠 < #κ)
    (hI : ∀ a : κ, #(Iic a) ≤ 𝔠) (F : Set κ → κ) (a : κ) :
    ∃ δ, a < δ ∧ ∀ A ⊆ Iio δ, A.Countable → F A < δ := by
  classical
  have hb {S : Set κ} (hS : #S ≤ 𝔠) : ∃ b, ∀ a ∈ S, a < b :=
    exists_forall_lt_of_mk_le aleph0_le_continuum hκ hI hS
  -- one step of the closure
  have hG (s : κ) : ∃ t, s < t ∧ ∀ A ⊆ Iic s, A.Countable → F A < t := by
    have h1 : #{A : Set κ // A ⊆ Iic s ∧ #A ≤ ℵ₀} ≤ 𝔠 := by
      refine (mk_bounded_subset_le (Iic s) ℵ₀).trans ?_
      refine (power_le_power_right (max_le (hI s) aleph0_le_continuum)).trans_eq ?_
      exact continuum_power_aleph0
    obtain ⟨t, ht⟩ := hb (S := insert s (range fun A : {A : Set κ // A ⊆ Iic s ∧ #A ≤ ℵ₀} ↦ F A.1))
      ((mk_insert_le).trans (add_le_of_le aleph0_le_continuum (mk_range_le.trans h1)
        (one_le_aleph0.trans aleph0_le_continuum)))
    exact ⟨t, ht s (mem_insert _ _), fun A hA hA' ↦
      ht _ (mem_insert_of_mem _ ⟨⟨A, hA, le_aleph0_iff_set_countable.2 hA'⟩, rfl⟩)⟩
  choose G hG hG' using hG
  -- the iteration of length ω₁
  let W : Type u := (ℵ₁ : Cardinal.{u}).ord.ToType
  have hW : #W = ℵ₁ := mk_ord_toType _
  have hWI (ξ : W) : #(Iic ξ) ≤ ℵ₀ := by
    rw [← Order.lt_succ_iff, succ_aleph0]
    exact (mk_Iic_lt ξ (by simp [W]) (by simp [W])).trans_eq hW
  have hd : ∃ d : W → κ, ∀ ζ, ∃ s, a ≤ s ∧ (∀ η < ζ, d η ≤ s) ∧ G s ≤ d ζ := by
    have hstep (ζ : W) (f : ∀ η < ζ, κ) : ∃ s, a ≤ s ∧ ∀ η (h : η < ζ), f η h ≤ s := by
      have h1 : #(Iio ζ) ≤ 𝔠 :=
        ((mk_le_mk_of_subset Iio_subset_Iic_self).trans (hWI ζ)).trans aleph0_le_continuum
      obtain ⟨t, ht⟩ := hb (S := insert a (range fun η : Iio ζ ↦ f η.1 η.2))
        ((mk_insert_le).trans (add_le_of_le aleph0_le_continuum (mk_range_le.trans h1)
          (one_le_aleph0.trans aleph0_le_continuum)))
      exact ⟨t, (ht a (mem_insert _ _)).le, fun η h ↦
        (ht _ (mem_insert_of_mem _ ⟨⟨η, h⟩, rfl⟩)).le⟩
    choose sb hsb hsb' using hstep
    let d : W → κ := WellFounded.fix (wellFounded_lt (α := W)) fun ζ f ↦ G (sb ζ f)
    refine ⟨d, fun ζ ↦ ⟨sb ζ fun η _ ↦ d η, hsb _ _, hsb' ζ fun η _ ↦ d η, ?_⟩⟩
    exact (WellFounded.fix_eq (wellFounded_lt (α := W)) (fun ζ f ↦ G (sb ζ f)) ζ).ge
  obtain ⟨d, hd⟩ := hd
  have hne : {b | ∀ ξ, d ξ < b}.Nonempty := by
    obtain ⟨b, hb⟩ := hb (S := range d) (mk_range_le.trans (hW.trans_le aleph_one_le_continuum))
    exact ⟨b, fun ξ ↦ hb _ ⟨ξ, rfl⟩⟩
  obtain ⟨δ, hδ, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := κ)) _ hne
  have hcof (x : κ) (hx : x < δ) : ∃ ξ, x ≤ d ξ := by
    by_contra! hcon
    exact hmin x hcon hx
  have hA (A : Set κ) (hA : A ⊆ Iio δ) (hA' : A.Countable) : ∃ s, a ≤ s ∧ A ⊆ Iic s ∧ G s < δ := by
    choose ξ hξ using fun x : A ↦ hcof x (hA x.2)
    obtain ⟨ζ, hζ⟩ := exists_forall_lt_of_mk_le le_rfl (hW.symm ▸ aleph0_lt_aleph_one) hWI
      (S := range ξ) (mk_range_le.trans (le_aleph0_iff_set_countable.2 hA'))
    obtain ⟨s, has, hs, hs'⟩ := hd ζ
    exact ⟨s, has, fun x hx ↦ (hξ ⟨x, hx⟩).trans (hs _ (hζ _ ⟨_, rfl⟩)), hs'.trans_lt (hδ ζ)⟩
  obtain ⟨s, has, -, hs⟩ := hA ∅ (empty_subset _) countable_empty
  refine ⟨δ, (has.trans_lt (hG s)).trans hs, fun A hA₁ hA₂ ↦ ?_⟩
  obtain ⟨t, -, ht, ht'⟩ := hA A hA₁ hA₂
  exact (hG' t A ht hA₂).trans ht'

/-- [The well-order with more than 𝔠 elements](goal) given by the successor cardinal of 𝔠. -/
abbrev ContinuumSucc : Type := (Order.succ (𝔠 : Cardinal.{0})).ord.ToType

theorem continuum_lt_mk_continuumSucc : 𝔠 < #ContinuumSucc := by
  rw [ContinuumSucc, mk_ord_toType]
  exact Order.lt_succ _

theorem mk_Iic_continuumSucc_le (a : ContinuumSucc) : #(Iic a) ≤ 𝔠 := by
  rw [← Order.lt_succ_iff]
  exact (mk_Iic_lt a (by simp [ContinuumSucc])
    (by simpa [ContinuumSucc] using aleph0_le_continuum.trans (Order.le_succ 𝔠))).trans_eq
      (mk_ord_toType _)

end Toolkit.Foundations.SetTheory
