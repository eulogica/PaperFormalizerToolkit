module

public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.Normed.Operator.Extend
public import Papers.LiminaryCharacterization20261113.Helpers.HereditaryCorners
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.CyclicStateRepresentation
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStatePullback
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.UnitalStateExtension

/-!
# Inducing irreducible representations from hereditary subalgebras

Every irreducible representation of a full hereditary C*-subalgebra is the restriction, to the
essential space of the subalgebra, of an irreducible representation of the ambient algebra:
B. Blackadar, *Operator Algebras* (2006), II.7.6.13. The proof extends a vector state from the
subalgebra to the ambient algebra through the unitizations and compares the two cyclic
representations. Heredity makes the orbit of the subalgebra the whole essential space, and the
irreducibility of the induced representation follows from that of the given one. Fullness is not
needed for this direction.
-/

@[expose] public section

open Set
open scoped CStarAlgebra NNReal Topology ComplexOrder

universe u v

namespace Papers.LiminaryCharacterization20261113

namespace Helpers

/-- For [a star-algebra homomorphism from B to I](hyp:ι), [heredity means that every
positive element of I dominated by a positive element in its range also belongs to its
range](goal). -/
def IsHereditaryInclusion {B I : Type u} [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra I] (ι : B →⋆ₙₐ[ℂ] I) : Prop :=
  ∀ ⦃x y : I⦄, Positive x → Positive y →
    (CStarAlgebra.spectralOrder I).le y x → x ∈ Set.range ι →
    y ∈ Set.range ι

/-- For [a star-algebra homomorphism from B to I](hyp:ι), [fullness means that every
closed two-sided ideal of I containing its range is all of I](goal). -/
def IsFullInclusion {B I : Type u} [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra I] (ι : B →⋆ₙₐ[ℂ] I) : Prop :=
  ∀ J : TwoSidedIdeal I, IsClosed (J : Set I) → Set.range ι ⊆ (J : Set I) → J = ⊤

/-- Data saying an embedding is closed, full, and hereditary. -/
structure FullHereditaryInclusion {B I : Type u} [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra I] (ι : B →⋆ₙₐ[ℂ] I) : Prop where
  injective : Function.Injective ι
  closedRange : IsClosed (Set.range ι)
  hereditary : IsHereditaryInclusion ι
  full : IsFullInclusion ι

/-- For [a star-algebra homomorphism from B to I](hyp:ι) and [a Hilbert-space
representation of I](hyp:π), [the essential space is the closed linear span of the ranges
of the operators representing the images of elements of B](goal). -/
noncomputable def hereditaryEssentialSpace {B I : Type u} [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra I] (ι : B →⋆ₙₐ[ℂ] I)
    (π : HilbertRepresentation.{u, v} I) : Submodule ℂ π.H :=
  (⨆ b : B, LinearMap.range (π.ρ (ι b)).toLinearMap).topologicalClosure

/-- If [the inclusion is hereditary](hyp:h), then [the product b* z c lies in the subalgebra
whenever b and c do, for every z in the ambient algebra](goal). -/
lemma IsHereditaryInclusion.star_mul_mul_mem {B I : Type u} [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra I] {ι : B →⋆ₙₐ[ℂ] I} (h : IsHereditaryInclusion ι) (b c : B) (z : I) :
    star (ι b) * z * ι c ∈ LinearMap.range (ι : B →ₗ[ℂ] I) := by
  let : PartialOrder I := CStarAlgebra.spectralOrder I
  have := CStarAlgebra.spectralOrderedRing I
  let R : Submodule ℂ I := LinearMap.range (ι : B →ₗ[ℂ] I)
  have hdiag (z : I) (hz : 0 ≤ z) (b : B) : star (ι b) * z * ι b ∈ R := by
    have hle : star (ι b) * z * ι b ≤ ‖z‖ • (star (ι b) * ι b) :=
      CStarAlgebra.star_left_conjugate_le_norm_smul (hb := hz.isSelfAdjoint)
    have hpos : 0 ≤ star (ι b) * z * ι b := star_left_conjugate_nonneg hz _
    exact h (hpos.trans hle) hpos hle ⟨((‖z‖ : ℝ) : ℂ) • (star b * b), by
      rw [map_smul, map_mul, map_star, Complex.coe_smul]⟩
  have hpol (z : I) (hz : 0 ≤ z) : star (ι b) * z * ι c ∈ R := by
    have h0 := hdiag z hz (b + c)
    have h1 := hdiag z hz (b + Complex.I • c)
    have h2 := hdiag z hz (b - c)
    have h3 := hdiag z hz (b - Complex.I • c)
    have e0 : star (ι (b + c)) * z * ι (b + c) = star (ι b) * z * ι b + star (ι b) * z * ι c +
        star (ι c) * z * ι b + star (ι c) * z * ι c := by
      simp only [map_add, star_add, add_mul, mul_add]
      abel
    have e2 : star (ι (b - c)) * z * ι (b - c) = star (ι b) * z * ι b - star (ι b) * z * ι c -
        star (ι c) * z * ι b + star (ι c) * z * ι c := by
      simp only [map_sub, star_sub, sub_mul, mul_sub]
      abel
    have e1 : star (ι (b + Complex.I • c)) * z * ι (b + Complex.I • c) = star (ι b) * z * ι b +
        Complex.I • (star (ι b) * z * ι c) - Complex.I • (star (ι c) * z * ι b) +
        star (ι c) * z * ι c := by
      simp only [map_add, map_smul, star_add, star_smul, add_mul, mul_add, smul_mul_assoc,
        mul_smul_comm, smul_add, smul_sub, smul_smul, RCLike.star_def, Complex.conj_I]
      match_scalars <;> simp
    have e3 : star (ι (b - Complex.I • c)) * z * ι (b - Complex.I • c) = star (ι b) * z * ι b -
        Complex.I • (star (ι b) * z * ι c) + Complex.I • (star (ι c) * z * ι b) +
        star (ι c) * z * ι c := by
      simp only [map_sub, map_smul, star_sub, star_smul, sub_mul, mul_sub, smul_mul_assoc,
        mul_smul_comm, smul_add, smul_sub, smul_smul, RCLike.star_def, Complex.conj_I]
      match_scalars <;> simp
    have key : star (ι b) * z * ι c = (1 / 4 : ℂ) •
        (star (ι (b + c)) * z * ι (b + c)
          - Complex.I • (star (ι (b + Complex.I • c)) * z * ι (b + Complex.I • c))
          - star (ι (b - c)) * z * ι (b - c)
          + Complex.I • (star (ι (b - Complex.I • c)) * z * ι (b - Complex.I • c))) := by
      rw [e0, e1, e2, e3]
      simp only [smul_add, smul_sub, smul_smul, mul_assoc, Complex.I_mul_I]
      module
    rw [key]
    exact R.smul_mem _ (R.add_mem (R.sub_mem (R.sub_mem h0 (R.smul_mem _ h1)) h2)
      (R.smul_mem _ h3))
  let T : I →ₗ[ℂ] I := (LinearMap.mulRight ℂ (ι c)).comp (LinearMap.mulLeft ℂ (star (ι b)))
  have hspan : (Submodule.span ℂ {p : I | 0 ≤ p}) ≤ R.comap T :=
    Submodule.span_le.2 fun p hp ↦ hpol p hp
  rw [CStarAlgebra.span_nonneg] at hspan
  exact hspan (Submodule.mem_top (x := z))

/-- [Every vector state of a representation of B](hyp:σ,ξ,hξ) [extends to a quasi-state of I along
an injective homomorphism](goal). -/
lemma exists_quasiState_extending_vector {B I : Type u} [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra I] (ι : B →⋆ₙₐ[ℂ] I) (hι : Function.Injective ι)
    (σ : HilbertRepresentation.{u, v} B) (ξ : σ.H) (hξ : ‖ξ‖ = 1) :
    ∃ g ∈ Toolkit.Tricks.Analysis.Normed.quasiStateSpace I,
      ∀ b : B, g (ι b) = inner ℂ ξ (σ.ρ b ξ) := by
  let ι' : Unitization ℂ B →⋆ₐ[ℂ] Unitization ℂ I := Unitization.starMap ι
  have hι' : Function.Injective ι' := Unitization.starMap_injective hι
  let σ' : Unitization ℂ B →⋆ₐ[ℂ] (σ.H →L[ℂ] σ.H) := Unitization.starLift σ.ρ
  let F : Unitization ℂ B →ₗ[ℂ] ℂ :=
    { toFun := fun y ↦ inner ℂ ξ (σ' y ξ)
      map_add' := fun x y ↦ by simp [inner_add_right]
      map_smul' := fun c x ↦ by simp [inner_smul_right] }
  have hF (y : Unitization ℂ B) : ‖F y‖ ≤ ‖y‖ := by
    calc
      ‖F y‖ ≤ ‖ξ‖ * ‖σ' y ξ‖ := norm_inner_le_norm _ _
      _ ≤ ‖ξ‖ * (‖σ' y‖ * ‖ξ‖) := by gcongr; exact (σ' y).le_opNorm ξ
      _ = ‖σ' y‖ := by rw [hξ, mul_one, one_mul]
      _ ≤ ‖y‖ := NonUnitalStarAlgHom.norm_apply_le σ' y
  let E := LinearEquiv.ofInjective (ι' : Unitization ℂ B →ₗ[ℂ] Unitization ℂ I) hι'
  let S : Submodule ℂ (Unitization ℂ I) :=
    LinearMap.range (ι' : Unitization ℂ B →ₗ[ℂ] Unitization ℂ I)
  have hnorm (s : S) : ‖(F.comp E.symm.toLinearMap) s‖ ≤ 1 * ‖s‖ := by
    obtain ⟨y, rfl⟩ := E.surjective s
    have h1 : ‖E y‖ = ‖y‖ :=
      (AddMonoidHomClass.isometry_iff_norm ι').1 (NonUnitalStarAlgHom.isometry ι' hι') y
    simpa [h1] using hF y
  let f : S →L[ℂ] ℂ := (F.comp E.symm.toLinearMap).mkContinuous 1 hnorm
  have hS : (1 : Unitization ℂ I) ∈ S := ⟨1, map_one ι'⟩
  have hfE (y : Unitization ℂ B) : f (E y) = F y := by
    change F (E.symm (E y)) = F y
    rw [E.symm_apply_apply]
  have hone : f ⟨1, hS⟩ = 1 := by
    have h1 : (⟨1, hS⟩ : S) = E 1 := Subtype.ext (map_one ι').symm
    rw [h1, hfE]
    change inner ℂ ξ (σ' 1 ξ) = 1
    rw [map_one, ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K, hξ]
    norm_num
  obtain ⟨g, hg, hgf, -⟩ :=
    Toolkit.Tricks.Analysis.Normed.exists_quasiState_extension_of_apply_one_eq_one S hS f
      ((F.comp E.symm.toLinearMap).mkContinuous_norm_le zero_le_one hnorm) hone
  let j : I →⋆ₙₐ[ℂ] Unitization ℂ I := Unitization.inrNonUnitalStarAlgHom ℂ I
  refine ⟨Toolkit.Tricks.Analysis.Normed.quasiStatePullback j g,
    Toolkit.Tricks.Analysis.Normed.quasiStatePullback_mem j g hg, fun b ↦ ?_⟩
  have h1 : (E (b : Unitization ℂ B) : Unitization ℂ I) = j (ι b) := Unitization.starMap_inr ι b
  have h2 : g (j (ι b)) = f (E (b : Unitization ℂ B)) := by rw [← hgf, h1]
  change g (j (ι b)) = _
  rw [h2, hfE]
  change inner ℂ ξ (σ' (b : Unitization ℂ B) ξ) = _
  have h3 : σ' (b : Unitization ℂ B) = σ.ρ b := by
    rw [← Unitization.starLift_symm_apply_apply, Equiv.symm_apply_apply]
  rw [h3]

end Helpers

open Helpers Helpers.KernelModelPrototype

/-- [Every irreducible representation σ of B](hyp:σ), for [a full hereditary inclusion of B in
I](hyp:h), [is unitarily equivalent, through an isometry onto the essential space of B, to the
restriction of an irreducible representation of I](goal): Blackadar (2006), *Operator Algebras*,
II.7.6.13, DOI 10.1007/3-540-28517-2. -/
-- @node: blackadar_full_hereditary_representation_induction
theorem blackadar_full_hereditary_representation_induction
    {B I : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra I]
    (ι : B →⋆ₙₐ[ℂ] I) (h : Helpers.FullHereditaryInclusion ι)
    (σ : HilbertRepresentation.{u, v} B) :
    ∃ π : HilbertRepresentation.{u, u} I,
      ∃ U : σ.H →ₗᵢ[ℂ] π.H,
        Set.range U = (Helpers.hereditaryEssentialSpace ι π : Set π.H) ∧
          ∀ (b : B) (x : σ.H),
            U (σ.ρ b x) = π.ρ (ι b) (U x) := by
  have hnt := σ.nontrivial
  let : PartialOrder B := CStarAlgebra.spectralOrder B
  have := CStarAlgebra.spectralOrderedRing B
  obtain ⟨ξ, hξ⟩ := exists_norm_eq σ.H zero_le_one
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero)
  obtain ⟨g, hg, hgι⟩ := exists_quasiState_extending_vector ι h.injective σ ξ hξ
  obtain ⟨π, v, hvnorm, hv, hcyc⟩ :=
    Toolkit.Tricks.Analysis.Normed.exists_cyclicRepresentation_of_quasiState g hg
  -- The orbit maps of the two cyclic vectors.
  let p : B →ₗ[ℂ] σ.H := orbitLinearMap σ ξ
  let q : B →ₗ[ℂ] π.H :=
    { toFun := fun b ↦ π.hom (ι b) v
      map_add' := fun a b ↦ by simp
      map_smul' := fun c a ↦ by simp }
  have hp : DenseRange p := by
    have := orbitRange_topologicalClosure_eq_top σ ξ hξ0
    exact (Submodule.dense_iff_topologicalClosure_eq_top).2 this
  have hinner (a b : B) : inner ℂ (q a) (q b) = inner ℂ (p a) (p b) := by
    have h1 : inner ℂ (q a) (q b) = g (ι (star a * b)) := by
      rw [← hv, map_mul, map_star, map_mul, map_star, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      rfl
    rw [h1, hgι, map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hnormeq (b : B) : ‖q b‖ = ‖p b‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (q b), norm_eq_sqrt_re_inner (𝕜 := ℂ) (p b), hinner]
  have hbound : ∃ C : ℝ, ∀ b, ‖q b‖ ≤ C * ‖p b‖ := ⟨1, fun b ↦ by rw [one_mul, hnormeq]⟩
  let U₀ : σ.H →L[ℂ] π.H := q.extendOfNorm p
  have hU₀ (b : B) : U₀ (p b) = q b := LinearMap.extendOfNorm_eq hp hbound b
  have hU₀norm (x : σ.H) : ‖U₀ x‖ = ‖x‖ :=
    hp.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun b ↦ by rw [hU₀, hnormeq]
  let U : σ.H →ₗᵢ[ℂ] π.H := ⟨U₀.toLinearMap, hU₀norm⟩
  have hU (b : B) : U (p b) = q b := hU₀ b
  have hUcont : Continuous U := U.continuous
  have hint (b : B) (x : σ.H) : U (σ.ρ b x) = π.hom (ι b) (U x) := by
    refine hp.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun c ↦ ?_
    have h1 : σ.ρ b (p c) = p (b * c) := by simp [p, orbitLinearMap]
    rw [h1, hU, hU]
    simp [q]
  -- The cyclic vector of the extension is the image of the original vector.
  have hvU : v = U ξ := by
    have horth (x : σ.H) : inner ℂ v (U x) = inner ℂ ξ x := by
      refine hp.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun c ↦ ?_
      rw [hU]
      exact (hv (ι c)).trans (hgι c)
    have h1 : ‖v‖ ^ 2 ≤ 1 := hvnorm.trans_le hg.2
    have h2 : ‖v - U ξ‖ ^ 2 = ‖v‖ ^ 2 - 1 := by
      rw [@norm_sub_sq ℂ, horth, inner_self_eq_norm_sq_to_K, U.norm_map, hξ]
      norm_num
      ring
    have h3 : ‖v - U ξ‖ = 0 := by nlinarith [norm_nonneg (v - U ξ)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h3)
  have hUclosed : IsClosed (Set.range U) := U.isometry.isClosedEmbedding.isClosed_range
  -- Heredity: the subalgebra maps the whole space into the range of U.
  have hmaps (b : B) (y : π.H) : π.hom (ι b) y ∈ Set.range U := by
    have hbase (i : I) : π.hom (ι b) (π.hom i v) ∈ Set.range U := by
      rw [hvU]
      refine hp.induction_on (p := fun x ↦ π.hom (ι b) (π.hom i (U x)) ∈ Set.range U) ξ
        (hUclosed.preimage (by fun_prop)) fun c ↦ ?_
      obtain ⟨d, hd⟩ := h.hereditary.star_mul_mul_mem (star b) c i
      have hd' : ι d = ι b * i * ι c := by
        rw [map_star, star_star] at hd
        exact hd
      refine ⟨p d, ?_⟩
      rw [hU, hU]
      change π.hom (ι d) v = π.hom (ι b) (π.hom i (π.hom (ι c) v))
      rw [hd']
      simp
    have hsub : Submodule.span ℂ (Set.range fun a : I ↦ π.hom a v) ≤
        (LinearMap.range U.toLinearMap).comap (π.hom (ι b)).toLinearMap :=
      Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hbase i)
    have hcl : IsClosed {y : π.H | π.hom (ι b) y ∈ Set.range U} :=
      hUclosed.preimage (by fun_prop)
    exact hcl.closure_subset_iff.2 (fun x hx ↦ hsub hx) (hcyc y)
  -- The induced representation is irreducible.
  have hv0 : v ≠ 0 := by
    rw [hvU]
    exact norm_ne_zero_iff.mp (by rw [U.norm_map, hξ]; exact one_ne_zero)
  let π' : HilbertRepresentation.{u, u} I :=
    { H := π.H
      ρ := π.hom
      nontrivial := ⟨v, 0, hv0⟩
      nondegenerate := by
        rw [← Submodule.dense_iff_topologicalClosure_eq_top]
        exact hcyc.mono (Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨(a, v), rfl⟩))
      irreducible := by
        intro W hW hinv
        have hW' := σ.irreducible (W.comap U.toLinearMap) (hW.preimage hUcont) (by
          intro b x hx
          change U (σ.ρ b x) ∈ W
          rw [hint]
          exact hinv _ _ hx)
        rcases hW' with hbot | htop
        · left
          have hkill (b : B) (w : π.H) (hw : w ∈ W) : π.hom (ι b) w = 0 := by
            obtain ⟨x, hx⟩ := hmaps b w
            have hxW : x ∈ W.comap U.toLinearMap := by
              change U x ∈ W
              rw [hx]
              exact hinv _ _ hw
            rw [hbot, Submodule.mem_bot] at hxW
            rw [← hx, hxW, map_zero]
          refine (Submodule.eq_bot_iff W).2 fun w hw ↦ ?_
          have horb (a : I) : inner ℂ w (π.hom a v) = 0 := by
            have hzero : ∀ y : σ.H, inner ℂ (π.hom (star a) w) (U y) = 0 := by
              intro y
              have hw' : π.hom (star a) w ∈ W := hinv _ _ hw
              have hkill' (b : B) : π.hom (ι b) (π.hom (star a) w) = 0 := hkill b _ hw'
              refine hp.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun b ↦ ?_
              rw [hU]
              change inner ℂ (π.hom (star a) w) (π.hom (ι b) v) = 0
              rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
                ← map_star, ← map_star, hkill', inner_zero_left]
            rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
              ← map_star, hvU]
            exact hzero ξ
          have hall (y : π.H) : inner ℂ w y = 0 := by
            have hker : Submodule.span ℂ (Set.range fun a : I ↦ π.hom a v) ≤
                (innerSL ℂ w : π.H →L[ℂ] ℂ).ker :=
              Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact horb a)
            exact (innerSL ℂ w : π.H →L[ℂ] ℂ).isClosed_ker.closure_subset_iff.2
              (fun x hx ↦ hker hx) (hcyc y)
          exact inner_self_eq_zero.mp (hall w)
        · right
          have hvW : v ∈ W := by
            have : ξ ∈ W.comap U.toLinearMap := htop ▸ Submodule.mem_top
            rw [hvU]
            exact this
          refine top_unique fun y _ ↦ ?_
          exact hW.closure_subset_iff.2 (fun x hx ↦
            (Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hinv a v hvW)) hx) (hcyc y) }
  refine ⟨π', U, ?_, hint⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    have hcl : IsClosed {x : σ.H | U x ∈ (hereditaryEssentialSpace ι π' : Set π.H)} :=
      (Submodule.isClosed_topologicalClosure _).preimage hUcont
    refine hp.induction_on (p := fun x ↦ U x ∈ (hereditaryEssentialSpace ι π' : Set π.H)) x hcl
      fun b ↦ ?_
    rw [hU]
    exact Submodule.le_topologicalClosure _
      (Submodule.mem_iSup_of_mem b (LinearMap.mem_range_self _ v))
  · refine closure_minimal ?_ hUclosed
    have : (⨆ b : B, LinearMap.range (π'.ρ (ι b)).toLinearMap) ≤ LinearMap.range U.toLinearMap :=
      iSup_le fun b ↦ by
        rintro _ ⟨y, rfl⟩
        exact hmaps b y
    exact this

end Papers.LiminaryCharacterization20261113
