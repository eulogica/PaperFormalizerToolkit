module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Papers.LiminaryCharacterization20261113.Helpers.UnitizationCharacter
public import Papers.LiminaryCharacterization20261113.Helpers.IdealSpectrumCorrespondence
public import Papers.LiminaryCharacterization20261113.Helpers.ScalarC0Characters

/-! # Scalar characters from irreducible representations -/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

open Set
open Complex
open scoped ZeroAtInfty CStarAlgebra ComplexStarModule
private lemma selfAdjoint_spectrum_nontrivial_of_not_scalar
    {A : Type*} [CStarAlgebra A] [Nontrivial A] (a : A) (ha : IsSelfAdjoint a)
    (hscalar : ∀ r : ℝ, a ≠ algebraMap ℝ A r) : (spectrum ℝ a).Nontrivial := by
  by_contra hspec
  have hsub : ∀ x ∈ spectrum ℝ a, ∀ y ∈ spectrum ℝ a, x = y := by
    intro x hx y hy
    by_contra hxy
    exact hspec ⟨x, hx, y, hy, hxy⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r ∈ spectrum ℝ a :=
    ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) a ha
  apply hscalar r
  apply CFC.eq_algebraMap_of_spectrum_subset_singleton a r
  intro x hx
  exact Set.mem_singleton_iff.mpr (hsub x hx r hr)

private def cfcRampAbove {S : Set ℝ} (c : ℝ) : C(S, ℝ) where
  toFun x := max (x.1 - c) 0
  continuous_toFun :=
    (continuous_subtype_val.sub continuous_const).max continuous_const

private def cfcRampBelow {S : Set ℝ} (c : ℝ) : C(S, ℝ) where
  toFun x := max (c - x.1) 0
  continuous_toFun :=
    (continuous_const.sub continuous_subtype_val).max continuous_const

private lemma exists_nonzero_disjoint_real_continuousMaps {S : Set ℝ} (hS : S.Nontrivial) :
    ∃ f g : C(S, ℝ), f ≠ 0 ∧ g ≠ 0 ∧ f * g = 0 := by
  obtain ⟨r, hr, s, hs, hrs⟩ := hS
  have hex : ∃ l u : ℝ, l ∈ S ∧ u ∈ S ∧ l < u := by
    rcases lt_or_gt_of_ne hrs with hlt | hlt
    · exact ⟨r, s, hr, hs, hlt⟩
    · exact ⟨s, r, hs, hr, hlt⟩
  obtain ⟨l, u, hl, hu, hlu⟩ := hex
  let c : ℝ := (l + u) / 2
  have hlc : l < c := by dsimp [c]; linarith
  have hcu : c < u := by dsimp [c]; linarith
  let f : C(S, ℝ) := cfcRampAbove (S := S) c
  let g : C(S, ℝ) := cfcRampBelow (S := S) c
  have hfval : f ⟨u, hu⟩ = u - c := by
    simp [f, cfcRampAbove, max_eq_left (le_of_lt (show 0 < u - c by linarith))]
  have hgval : g ⟨l, hl⟩ = c - l := by
    simp [g, cfcRampBelow, max_eq_left (le_of_lt (show 0 < c - l by linarith))]
  have hf : f ≠ 0 := by
    intro h
    have heval := congrArg (fun q : C(S, ℝ) ↦ q ⟨u, hu⟩) h
    rw [hfval] at heval
    exact (ne_of_gt (show 0 < u - c by linarith)) heval
  have hg : g ≠ 0 := by
    intro h
    have heval := congrArg (fun q : C(S, ℝ) ↦ q ⟨l, hl⟩) h
    rw [hgval] at heval
    exact (ne_of_gt (show 0 < c - l by linarith)) heval
  refine ⟨f, g, hf, hg, ?_⟩
  ext x
  by_cases hx : x.1 ≤ c
  · change max (x.1 - c) 0 * max (c - x.1) 0 = 0
    rw [max_eq_right (sub_nonpos.mpr hx)]
    simp
  · have hcx : c ≤ x.1 := le_of_not_ge hx
    change max (x.1 - c) 0 * max (c - x.1) 0 = 0
    rw [max_eq_right (sub_nonpos.mpr hcx)]
    simp

private lemma cfcHom_ranges_orthogonal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (f g : C(spectrum ℝ T, ℝ)) (hfg : f * g = 0) (x y : H) :
    inner ℂ ((cfcHom hT f) x) ((cfcHom hT g) y) = 0 := by
  let F := cfcHom hT f
  let G := cfcHom hT g
  have hFsa : IsSelfAdjoint F := cfcHom_predicate hT f
  have hFG : F * G = 0 := by
    calc
      F * G = cfcHom hT (f * g) := ((cfcHom hT).map_mul f g).symm
      _ = 0 := by rw [hfg, map_zero]
  calc
    inner ℂ (F x) (G y) = inner ℂ x (F.adjoint (G y)) := by
      rw [← F.adjoint_inner_right]
    _ = inner ℂ x (F (G y)) := by rw [hFsa.adjoint_eq]
    _ = 0 := by
      have hzero : F (G y) = 0 := by
        have h := congrArg (fun Q : H →L[ℂ] H ↦ Q y) hFG
        simpa only [mul_apply_eq_comp, zero_apply] using h
      simp [hzero]

private lemma commutative_irreducible_rep_selfAdjoint_scalar
    {A : Type*} [CStarAlgebra A] (π : Helpers.HilbertRepresentation A)
    (hmul : ∀ a b : A, a * b = b * a) (a : A) (ha : IsSelfAdjoint a) :
    ∃ r : ℝ, π.ρ a = algebraMap ℝ (π.H →L[ℂ] π.H) r := by
  classical
  by_contra hscalar
  have hnotScalar : ∀ r : ℝ, π.ρ a ≠ algebraMap ℝ (π.H →L[ℂ] π.H) r := by
    intro r hr
    exact hscalar ⟨r, hr⟩
  letI : Nontrivial π.H := π.nontrivial
  have hT : IsSelfAdjoint (π.ρ a) := by
    change star (π.ρ a) = π.ρ a
    rw [← map_star, ha]
  have hspec := selfAdjoint_spectrum_nontrivial_of_not_scalar (π.ρ a) hT hnotScalar
  obtain ⟨f, g, hf, hg, hfg⟩ :=
    exists_nonzero_disjoint_real_continuousMaps (S := spectrum ℝ (π.ρ a)) hspec
  let F : π.H →L[ℂ] π.H := cfcHom hT f
  let G : π.H →L[ℂ] π.H := cfcHom hT g
  have hF : F ≠ 0 := by
    intro h
    apply hf
    apply cfcHom_injective hT
    simpa [F] using h
  have hG : G ≠ 0 := by
    intro h
    apply hg
    apply cfcHom_injective hT
    simpa [G] using h
  let R := LinearMap.range F.toLinearMap
  let W := R.topologicalClosure
  have hRinvariant (b : A) : R ∈ Module.End.invtSubmodule (π.ρ b) := by
    have hab : Commute a b := hmul a b
    have hTb : Commute (π.ρ a) (π.ρ b) := hab.map π.ρ
    have hFb : Commute F (π.ρ b) := hT.commute_cfcHom hT hTb f
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro x hx
    rcases hx with ⟨y, rfl⟩
    refine ⟨π.ρ b y, ?_⟩
    have hpoint : π.ρ b (F y) = F (π.ρ b y) := by
      have h := congrArg (fun Q : π.H →L[ℂ] π.H ↦ Q y) hFb.eq.symm
      simpa only [mul_apply_eq_comp] using h
    exact hpoint.symm
  have hWinvariant : ∀ (b : A) (x : π.H), x ∈ W → π.ρ b x ∈ W := by
    intro b x hx
    have hWb := Submodule.topologicalClosure_mem_invtSubmodule
      (f := π.ρ b) (hRinvariant b)
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem] at hWb
    exact hWb x hx
  have hWclosed : IsClosed (W : Set π.H) := Submodule.isClosed_topologicalClosure R
  have hWnebot : W ≠ ⊥ := by
    intro hbot
    have hRW : R ≤ W := Submodule.le_topologicalClosure R
    have hRbot : R = ⊥ := by
      rw [hbot] at hRW
      exact le_antisymm hRW bot_le
    have hFzero : F = 0 := by
      ext x
      have hx : F x ∈ R := LinearMap.mem_range_self F.toLinearMap x
      rw [hRbot] at hx
      simpa using hx
    exact hF hFzero
  have hRangeOrth : LinearMap.range G.toLinearMap ≤ Rᗮ := by
    intro y hy
    rcases hy with ⟨v, rfl⟩
    rw [Submodule.mem_orthogonal]
    intro x hx
    rcases hx with ⟨u, rfl⟩
    exact cfcHom_ranges_orthogonal (π.ρ a) hT f g hfg u v
  have hRangeOrthW : LinearMap.range G.toLinearMap ≤ Wᗮ := by
    rw [Submodule.orthogonal_closure]
    exact hRangeOrth
  rcases π.irreducible W hWclosed hWinvariant with hbot | htop
  · exact hWnebot hbot
  · have hGzero : G = 0 := by
      ext x
      have hx : G x ∈ LinearMap.range G.toLinearMap := LinearMap.mem_range_self G.toLinearMap x
      have hxbot : G x ∈ (⊥ : Submodule ℂ π.H) := by
        simpa [htop] using hRangeOrthW hx
      simpa using hxbot
    exact hG hGzero

private lemma commutative_irreducible_rep_scalar
    {A : Type*} [CStarAlgebra A] (π : Helpers.HilbertRepresentation A)
    (hmul : ∀ a b : A, a * b = b * a) (a : A) :
    ∃ z : ℂ, π.ρ a = algebraMap ℂ (π.H →L[ℂ] π.H) z := by
  obtain ⟨r, hr⟩ := commutative_irreducible_rep_selfAdjoint_scalar π hmul
    (ℜ a : A) (ℜ a).property
  obtain ⟨s, hs⟩ := commutative_irreducible_rep_selfAdjoint_scalar π hmul
    (ℑ a : A) (ℑ a).property
  refine ⟨(r : ℂ) + I * (s : ℂ), ?_⟩
  calc
    π.ρ a = π.ρ ((ℜ a : A) + I • (ℑ a : A)) := by
      rw [realPart_add_I_smul_imaginaryPart]
    _ = algebraMap ℝ (π.H →L[ℂ] π.H) r +
        I • algebraMap ℝ (π.H →L[ℂ] π.H) s := by rw [map_add, map_smul, hr, hs]
    _ = algebraMap ℂ (π.H →L[ℂ] π.H) ((r : ℂ) + I * (s : ℂ)) := by
      simp only [Algebra.algebraMap_eq_smul_one]
      calc
        r • (1 : π.H →L[ℂ] π.H) + I • (s • (1 : π.H →L[ℂ] π.H)) =
            (r : ℂ) • (1 : π.H →L[ℂ] π.H) +
              I • ((s : ℂ) • (1 : π.H →L[ℂ] π.H)) := by
          rw [← Complex.coe_smul r, ← Complex.coe_smul s]
        _ = ((r : ℂ) + I * (s : ℂ)) • (1 : π.H →L[ℂ] π.H) := by
          rw [add_smul, smul_smul]

/-- If [multiplication in the unital C-star algebra A is commutative](hyp:hmul), then
[there is a unital complex star-algebra character χ such that the irreducible
representation π sends every a to multiplication by the scalar χ at a on every vector](goal). -/
lemma commutative_irreducible_rep_character
    {A : Type*} [CStarAlgebra A] (π : Helpers.HilbertRepresentation A)
    (hmul : ∀ a b : A, a * b = b * a) :
    ∃ χ : A →⋆ₐ[ℂ] ℂ, ∀ (a : A) (x : π.H), π.ρ a x = χ a • x := by
  classical
  letI : Nontrivial π.H := π.nontrivial
  let scalar : A → ℂ := fun a ↦ Classical.choose (commutative_irreducible_rep_scalar π hmul a)
  have hscalar (a : A) :
      π.ρ a = algebraMap ℂ (π.H →L[ℂ] π.H) (scalar a) :=
    Classical.choose_spec (commutative_irreducible_rep_scalar π hmul a)
  have hinj : Function.Injective (algebraMap ℂ (π.H →L[ℂ] π.H)) :=
    FaithfulSMul.algebraMap_injective ℂ (π.H →L[ℂ] π.H)
  let χAlg : A →ₐ[ℂ] ℂ :=
    { toFun := scalar
      map_one' := by
        apply hinj
        calc
          algebraMap ℂ (π.H →L[ℂ] π.H) (scalar 1) = π.ρ 1 := (hscalar 1).symm
          _ = 1 := representation_map_one π
          _ = algebraMap ℂ (π.H →L[ℂ] π.H) 1 := by simp
      map_mul' := by
        intro a b
        apply hinj
        calc
          algebraMap ℂ (π.H →L[ℂ] π.H) (scalar (a * b)) = π.ρ (a * b) :=
            (hscalar (a * b)).symm
          _ = π.ρ a * π.ρ b := map_mul _ _ _
          _ = algebraMap ℂ (π.H →L[ℂ] π.H) (scalar a * scalar b) := by
            rw [hscalar a, hscalar b, map_mul]
      map_zero' := by
        apply hinj
        calc
          algebraMap ℂ (π.H →L[ℂ] π.H) (scalar 0) = π.ρ 0 := (hscalar 0).symm
          _ = 0 := map_zero _
          _ = algebraMap ℂ (π.H →L[ℂ] π.H) 0 := by simp
      map_add' := by
        intro a b
        apply hinj
        calc
          algebraMap ℂ (π.H →L[ℂ] π.H) (scalar (a + b)) = π.ρ (a + b) :=
            (hscalar (a + b)).symm
          _ = π.ρ a + π.ρ b := map_add _ _ _
          _ = algebraMap ℂ (π.H →L[ℂ] π.H) (scalar a + scalar b) := by
            rw [hscalar a, hscalar b, map_add]
      commutes' r := by
        apply hinj
        calc
          algebraMap ℂ (π.H →L[ℂ] π.H) (scalar (algebraMap ℂ A r)) =
              π.ρ (algebraMap ℂ A r) := (hscalar _).symm
          _ = r • (π.ρ 1) := by
            rw [Algebra.algebraMap_eq_smul_one, map_smul]
          _ = algebraMap ℂ (π.H →L[ℂ] π.H) r := by
            rw [representation_map_one π]
            simpa only [Algebra.algebraMap_eq_smul_one]
    }
  let χ : A →⋆ₐ[ℂ] ℂ :=
    { χAlg with
      map_star' := by
        intro a
        apply hinj
        calc
          algebraMap ℂ (π.H →L[ℂ] π.H) (scalar (star a)) = π.ρ (star a) :=
            (hscalar (star a)).symm
          _ = star (π.ρ a) := map_star _ _
          _ = star (algebraMap ℂ (π.H →L[ℂ] π.H) (scalar a)) := by rw [hscalar a]
          _ = algebraMap ℂ (π.H →L[ℂ] π.H) (star (scalar a)) := by
            simp only [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
    }
  refine ⟨χ, ?_⟩
  intro a x
  change (π.ρ a) x = χ a • x
  calc
    π.ρ a x = (algebraMap ℂ (π.H →L[ℂ] π.H) (scalar a)) x := by rw [hscalar a]
    _ = scalar a • x := by simp [Algebra.algebraMap_eq_smul_one]
    _ = χ a • x := rfl

/-- [Every irreducible nondegenerate representation π of the continuous complex functions
vanishing at infinity on a locally compact Hausdorff space acts by evaluation at a single
point x: each function f sends every vector to that vector multiplied by f at x](goal). -/
theorem scalarC0_irreducible_representation_evaluation
    {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (C₀(X, ℂ))) :
    ∃ x : X, ∀ (f : C₀(X, ℂ)) (y : π.H), π.ρ f y = f x • y := by
  have hstarLiftInr (f : C₀(X, ℂ)) :
      (Unitization.starLift π.ρ).toNonUnitalStarAlgHom (Unitization.inr f) = π.ρ f := by
    change (Unitization.starLift.symm (Unitization.starLift π.ρ)) f = π.ρ f
    exact congrArg (fun φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (π.H →L[ℂ] π.H) ↦ φ f)
      (Unitization.starLift.left_inv π.ρ)
  let πu : Helpers.HilbertRepresentation (Unitization ℂ (C₀(X, ℂ))) := {
    H := π.H
    ρ := (Unitization.starLift π.ρ).toNonUnitalStarAlgHom
    nontrivial := π.nontrivial
    nondegenerate := by
      apply top_unique
      intro y hy
      apply Submodule.le_topologicalClosure
      apply Submodule.subset_span
      exact ⟨(1, y), by simp⟩
    irreducible := by
      intro W hclosed hinvariant
      apply π.irreducible W hclosed
      intro f y hy
      have h := hinvariant (Unitization.inr f) y hy
      change ((Unitization.starLift π.ρ).toNonUnitalStarAlgHom (Unitization.inr f)) y ∈ W at h
      rw [hstarLiftInr f] at h
      exact h
  }
  have hcomm (z z' : Unitization ℂ (C₀(X, ℂ))) : z * z' = z' * z := by
    ext <;> simp [mul_comm]
  obtain ⟨χu, hχu⟩ := commutative_irreducible_rep_character πu hcomm
  let χ : C₀(X, ℂ) →⋆ₙₐ[ℂ] ℂ :=
    χu.toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ (C₀(X, ℂ)))
  have hχ : χ ≠ 0 := by
    intro hzero
    obtain ⟨f, hf⟩ := π.exists_nonzero_action
    apply hf
    ext y
    have hχf : χu (Unitization.inr f) = 0 := by
      change χ f = 0
      exact congrArg (fun ψ : C₀(X, ℂ) →⋆ₙₐ[ℂ] ℂ ↦ ψ f) hzero
    have hrestrict : πu.ρ (Unitization.inr f) = π.ρ f := by
      change (Unitization.starLift π.ρ).toNonUnitalStarAlgHom (Unitization.inr f) = π.ρ f
      exact hstarLiftInr f
    calc
      π.ρ f y = πu.ρ (Unitization.inr f) y := by rw [hrestrict]
      _ = χu (Unitization.inr f) • y := hχu _ _
      _ = 0 := by rw [hχf, zero_smul]
  obtain ⟨x, hx⟩ := Helpers.ScalarC0.nonzero_character_evaluation χ hχ
  refine ⟨x, ?_⟩
  intro f y
  have hrestrict : πu.ρ (Unitization.inr f) = π.ρ f := by
    change (Unitization.starLift π.ρ).toNonUnitalStarAlgHom (Unitization.inr f) = π.ρ f
    exact hstarLiftInr f
  have hx' : χu (Unitization.inr f) = f x := by
    change χ f = f x
    exact hx f
  calc
    π.ρ f y = πu.ρ (Unitization.inr f) y := by rw [hrestrict]
    _ = χu (Unitization.inr f) • y := hχu _ _
    _ = f x • y := by rw [hx']

end Papers.LiminaryCharacterization20261113
