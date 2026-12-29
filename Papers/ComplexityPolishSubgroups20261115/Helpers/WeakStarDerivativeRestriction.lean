module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorRanges
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Weak-star derived sets and restriction to a subspace

Restriction of functionals to a linear subspace `Z` of a normed space `X` carries the norm balls
of the dual of `X` onto those of the dual of `Z`, and it is continuous for the weak-star
topologies. The derived sets of the preimage of a set `L` of functionals on `Z` are therefore the
preimages of the derived sets of `L`.
-/

@[expose] public section

namespace WeakStarDerivative

open Set Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (Z : Submodule ℝ X)

/-- Restriction of a functional to a subspace, on the weak-star duals. -/
noncomputable def restrictWeak (h : WeakDual ℝ X) : WeakDual ℝ Z :=
  StrongDual.toWeakDual ((WeakDual.toStrongDual h).comp Z.subtypeL)

@[simp] theorem restrictWeak_apply (h : WeakDual ℝ X) (z : Z) :
    restrictWeak Z h z = h (z : X) := rfl

theorem continuous_restrictWeak : Continuous (restrictWeak Z) :=
  WeakDual.continuous_of_continuous_eval fun z ↦ WeakDual.eval_continuous (z : X)

theorem restrictWeak_mem_bounded {r : ℝ} {h : WeakDual ℝ X} (hh : h ∈ bounded r) :
    restrictWeak Z h ∈ bounded r := by
  have hr : ‖WeakDual.toStrongDual h‖ ≤ r := hh
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hr) fun z ↦ ?_
  exact ((WeakDual.toStrongDual h).le_opNorm (z : X)).trans
    (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

/-- Every functional on the subspace extends with the same norm bound. -/
theorem exists_restrictWeak_eq {r : ℝ} {l : WeakDual ℝ Z} (hl : l ∈ bounded r) :
    ∃ h : WeakDual ℝ X, h ∈ bounded r ∧ restrictWeak Z h = l := by
  obtain ⟨g, hg, hn⟩ := _root_.exists_extension_norm_eq Z (WeakDual.toStrongDual l)
  refine ⟨StrongDual.toWeakDual g, ?_, ?_⟩
  · change ‖g‖ ≤ r
    rw [hn]
    exact hl
  · exact DFunLike.ext _ _ fun z ↦ hg z

/-- The first derived set of a preimage under restriction. -/
theorem first_preimage_restrictWeak (L : Set (WeakDual ℝ Z)) :
    first (restrictWeak Z ⁻¹' L) = restrictWeak Z ⁻¹' first L := by
  ext h
  constructor
  · intro hh
    obtain ⟨n, hn⟩ := mem_iUnion.mp hh
    refine mem_iUnion.mpr ⟨n, ?_⟩
    exact map_mem_closure (continuous_restrictWeak Z) hn fun g hg ↦
      ⟨hg.1, restrictWeak_mem_bounded Z hg.2⟩
  · intro hh
    obtain ⟨n, hn⟩ := mem_iUnion.mp hh
    let r : ℝ := ((n + 1 : ℕ) : ℝ)
    let K : Set (WeakDual ℝ X) := closure (restrictWeak Z ⁻¹' L ∩ bounded r)
    have hball : IsCompact (bounded r : Set (WeakDual ℝ X)) := by
      have h := WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := X) 0 r
      convert h using 1
      ext φ
      simp [bounded]
    have hKc : IsCompact K :=
      hball.of_isClosed_subset isClosed_closure (closure_minimal inter_subset_right hball.isClosed)
    have hsub : L ∩ bounded r ⊆ restrictWeak Z '' K := by
      rintro l ⟨hl, hlr⟩
      obtain ⟨g, hg, hgl⟩ := exists_restrictWeak_eq Z hlr
      refine ⟨g, subset_closure ⟨?_, hg⟩, hgl⟩
      rw [mem_preimage, hgl]
      exact hl
    obtain ⟨g, hg, hgh⟩ := closure_minimal hsub (hKc.image (continuous_restrictWeak Z)).isClosed hn
    let t : WeakDual ℝ X := h - g
    have ht : restrictWeak Z t = 0 := by
      refine DFunLike.ext _ _ fun z ↦ ?_
      have hz : restrictWeak Z g z = restrictWeak Z h z := by rw [hgh]
      change h (z : X) - g (z : X) = 0
      exact sub_eq_zero.mpr hz.symm
    obtain ⟨m, hm⟩ := exists_nat_ge (r + ‖WeakDual.toStrongDual t‖)
    have hmaps : MapsTo (fun f : WeakDual ℝ X ↦ f + t) (restrictWeak Z ⁻¹' L ∩ bounded r)
        (restrictWeak Z ⁻¹' L ∩ bounded ((m + 1 : ℕ) : ℝ)) := by
      rintro f ⟨hf, hfr⟩
      refine ⟨?_, ?_⟩
      · have hsum : restrictWeak Z (f + t) = restrictWeak Z f := by
          refine DFunLike.ext _ _ fun z ↦ ?_
          have hz : restrictWeak Z t z = 0 := by rw [ht]; rfl
          change f (z : X) + t (z : X) = f (z : X)
          rw [show t (z : X) = 0 from hz, add_zero]
        rw [mem_preimage, hsum]
        exact hf
      · change ‖WeakDual.toStrongDual f + WeakDual.toStrongDual t‖ ≤ _
        have hfr' : ‖WeakDual.toStrongDual f‖ ≤ r := hfr
        have h1 := norm_add_le (WeakDual.toStrongDual f) (WeakDual.toStrongDual t)
        push_cast
        linarith
    refine mem_iUnion.mpr ⟨m, ?_⟩
    have hcont : Continuous fun f : WeakDual ℝ X ↦ f + t := continuous_id.add continuous_const
    have h2 : g + t = h := by
      change g + (h - g) = h
      abel
    have h1 : g + t ∈ closure (restrictWeak Z ⁻¹' L ∩ bounded ((m + 1 : ℕ) : ℝ)) :=
      map_mem_closure (f := fun f : WeakDual ℝ X ↦ f + t) hcont hg hmaps
    rwa [h2] at h1

/-- All derived stages of a preimage under restriction are the preimages of the derived stages. -/
theorem transfinite_preimage_restrictWeak (L : Set (WeakDual ℝ Z)) (a : CountableOrdinal) :
    transfinite (restrictWeak Z ⁻¹' L) a = restrictWeak Z ⁻¹' transfinite L a := by
  refine WellFoundedLT.induction (motive := fun b ↦
    transfinite (restrictWeak Z ⁻¹' L) b = restrictWeak Z ⁻¹' transfinite L b) a ?_
  intro b ih
  rw [transfinite_eq, transfinite_eq L b]
  by_cases hb : b.val = 0
  · rw [if_pos hb, if_pos hb]
  · rw [if_neg hb, if_neg hb, preimage_iUnion]
    refine iUnion_congr fun c ↦ ?_
    rw [ih c.val c.property, first_preimage_restrictWeak]

theorem restrictWeak_surjective : Function.Surjective (restrictWeak Z) := by
  intro l
  obtain ⟨g, -, hg⟩ := exists_restrictWeak_eq Z (r := ‖WeakDual.toStrongDual l‖) (l := l)
    (show ‖WeakDual.toStrongDual l‖ ≤ ‖WeakDual.toStrongDual l‖ from le_rfl)
  exact ⟨g, hg⟩

end WeakStarDerivative

#print axioms WeakStarDerivative.transfinite_preimage_restrictWeak
