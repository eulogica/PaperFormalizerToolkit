module

public import Toolkit.Foundations.Topology.ContinuousCodes

/-!
# Continuous reading of functions with values in ℕ

Let J be a countable set. A function c from J to ℕ is coded by the real `graphReal c`. Let k be a
continuous map from C^I to the Cantor space. After composition with a projection-keeping map with
countable support, either no value of k codes a function that belongs to a given closed set E of
functions, or k(x) is the code of c(x) in E for some continuous map c (`exists_graphReal_reading`).
This is the continuous reading of names for elements of the Baire space, stated without forcing. -/

@[expose] public section

open Set Topology

namespace Toolkit.Foundations.Topology

universe u

variable {J : Type} [Encodable J]

/-- [The code of a function depends continuously on the function](goal). -/
theorem continuous_graphReal : Continuous (graphReal : (J → ℕ) → ℕ → Bool) := by
  refine continuous_pi fun n ↦ ?_
  by_cases h : ∃ y : J × ℕ, Encodable.encode y = n
  · obtain ⟨⟨j, y⟩, rfl⟩ := h
    have h1 : (fun a : J → ℕ ↦ graphReal a (Encodable.encode (j, y))) = fun a ↦ decide (a j = y) :=
      funext fun a ↦ by rw [Bool.eq_iff_iff, graphReal_encode, decide_eq_true_eq]
    rw [h1]
    exact (continuous_of_discreteTopology (f := fun m : ℕ ↦ decide (m = y))).comp
      (continuous_apply j)
  · have h1 : (fun a : J → ℕ ↦ graphReal a n) = fun _ ↦ false :=
      funext fun a ↦ by
        rw [graphReal, decide_eq_false_iff_not]
        exact fun ⟨j, hj⟩ ↦ h ⟨_, hj⟩
    rw [h1]
    exact continuous_const

variable {I : Type u} [Preorder I]

/-- Let k be [a continuous map](hyp:hk) from C^I to the Cantor space. [After composition with a
projection-keeping map with countable support, either no value of k codes a function, or k(x) is the
code of c(x) for a continuous map c](goal). -/
theorem exists_graphReal_reading_univ {k : CantorPower I → ℕ → Bool} (hk : Continuous k) :
    ∃ ψ : ProjectionKeeping I, ψ.CountablySupported ∧
      ((∀ x, k (ψ x) ∉ range (graphReal : (J → ℕ) → ℕ → Bool)) ∨
        ∃ c : CantorPower I → J → ℕ, Continuous c ∧ ∀ x, k (ψ x) = graphReal (c x)) := by
  classical
  let D (n : ℕ) (q : ProjectionKeeping I) (y : ℕ) : Prop :=
    ∀ j : J, Encodable.encode j = n → ∀ x, k (q x) (Encodable.encode (j, y)) = true
  by_cases hD : ∀ n (p : ProjectionKeeping I), p.CountablySupported →
      ∃ q y, q.CountablySupported ∧ D n (p.comp q) y
  · obtain ⟨q, hq, hqD⟩ := ProjectionKeeping.exists_reading (D := D)
      (fun n p q y _ _ h j hj x ↦ h j hj (q x)) hD ProjectionKeeping.CountablySupported.id
    choose F m hFm using hqD
    let G (n : ℕ) (p : ProjectionKeeping I) : ℕ := if h : ∃ y, D n p y then h.choose else 0
    let c (x : CantorPower I) (j : J) : ℕ := G (Encodable.encode j)
      (((ProjectionKeeping.id I).comp q).comp (.insert (F (Encodable.encode j))
        (m (Encodable.encode j)) x))
    have hc : Continuous c := by
      refine continuous_pi fun j ↦ continuous_iff_continuousAt.2 fun x ↦ ?_
      have h1 : ∀ᶠ y in 𝓝 x, c y j = c x j := by
        filter_upwards [(isOpen_sameCell (F (Encodable.encode j))
          (m (Encodable.encode j)) x).mem_nhds (SameCell.refl _ _ x)] with y hy
        simp only [c, ProjectionKeeping.insert_congr hy]
      exact (Filter.tendsto_congr' h1).2 tendsto_const_nhds
    have hkc (x : CantorPower I) (j : J) : k (q x) (Encodable.encode (j, c x j)) = true := by
      have h1 := hFm (Encodable.encode j) x
      have h2 : D (Encodable.encode j) (((ProjectionKeeping.id I).comp q).comp
          (.insert (F (Encodable.encode j)) (m (Encodable.encode j)) x)) (c x j) := by
        simp only [c, G, dif_pos h1]
        exact h1.choose_spec
      have h3 := h2 j rfl (ProjectionKeeping.shift (F (Encodable.encode j))
        (m (Encodable.encode j)) x)
      simpa only [ProjectionKeeping.comp_apply, ProjectionKeeping.id_apply,
        ProjectionKeeping.insert_shift (SameCell.refl _ _ x)] using h3
    by_cases hall : ∀ x, k (q x) = graphReal (c x)
    · exact ⟨q, hq, .inr ⟨c, hc, hall⟩⟩
    · push Not at hall
      obtain ⟨x₀, hx₀⟩ := hall
      have hop : IsOpen {x | k (q x) = graphReal (c x)}ᶜ :=
        (isClosed_eq (hk.comp q.continuous) (continuous_graphReal.comp hc)).isOpen_compl
      obtain ⟨χ, hχ, h⟩ := ProjectionKeeping.exists_forall_mem_of_isOpen continuous_id hop
        (u := x₀) hx₀
      refine ⟨q.comp χ, hq.comp hχ, .inl fun x ⟨c', hc'⟩ ↦ h x ?_⟩
      have h1 : c' = c (χ x) := funext fun j ↦ by
        have h2 := hkc (χ x) j
        rw [ProjectionKeeping.comp_apply] at hc'
        rw [← hc'] at h2
        exact (graphReal_encode c' j _).1 h2
      change k (q (χ x)) = graphReal (c (χ x))
      rw [← h1, hc', ProjectionKeeping.comp_apply]
  · push Not at hD
    obtain ⟨n, p, hp, h⟩ := hD
    refine ⟨p, hp, .inl fun x ⟨c, hc⟩ ↦ ?_⟩
    by_cases hn : ∃ j : J, Encodable.encode j = n
    · obtain ⟨j, rfl⟩ := hn
      have h1 : k (p x) (Encodable.encode (j, c j)) = true := by
        rw [← hc]
        exact (graphReal_encode c j _).2 rfl
      obtain ⟨q, hq, hq'⟩ := ProjectionKeeping.exists_forall_mem_of_isOpen
        ((continuous_apply (Encodable.encode (j, c j))).comp (hk.comp p.continuous))
        (isOpen_discrete {true}) (u := x) h1
      refine h q (c j) hq fun j' hj' y ↦ ?_
      obtain rfl := Encodable.encode_injective hj'
      exact hq' y
    · exact h (.id I) 0 .id fun j hj ↦ absurd ⟨j, hj⟩ hn

/-- **Continuous reading of functions**: let k be [a continuous map](hyp:hk) from C^I to the Cantor
space, and let E be [a closed set](hyp:hE) of functions from J to ℕ. [After composition with a
projection-keeping map with countable support, either no value of k codes an element of E, or k(x)
is the code of c(x) in E for a continuous map c](goal). -/
theorem exists_graphReal_reading {k : CantorPower I → ℕ → Bool} (hk : Continuous k)
    {E : Set (J → ℕ)} (hE : IsClosed E) :
    ∃ ψ : ProjectionKeeping I, ψ.CountablySupported ∧ ((∀ x, k (ψ x) ∉ graphReal '' E) ∨
      ∃ c : CantorPower I → J → ℕ, Continuous c ∧ (∀ x, c x ∈ E) ∧
        ∀ x, k (ψ x) = graphReal (c x)) := by
  obtain ⟨ψ, hψ, h | ⟨c, hc, h⟩⟩ := exists_graphReal_reading_univ (J := J) hk
  · exact ⟨ψ, hψ, .inl fun x hx ↦ h x (image_subset_range _ _ hx)⟩
  · by_cases hall : ∀ x, c x ∈ E
    · exact ⟨ψ, hψ, .inr ⟨c, hc, hall, h⟩⟩
    · push Not at hall
      obtain ⟨x₀, hx₀⟩ := hall
      obtain ⟨χ, hχ, h'⟩ := ProjectionKeeping.exists_forall_mem_of_isOpen hc hE.isOpen_compl
        (u := x₀) hx₀
      refine ⟨ψ.comp χ, hψ.comp hχ, .inl fun x ⟨a, ha, hax⟩ ↦ h' x ?_⟩
      rw [ProjectionKeeping.comp_apply, h (χ x)] at hax
      exact graphReal_injective hax ▸ ha

end Toolkit.Foundations.Topology
