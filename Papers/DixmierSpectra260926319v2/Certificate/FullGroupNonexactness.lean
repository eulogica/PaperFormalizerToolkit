module

public import Papers.DixmierSpectra260926319v2.Certificate.DiscreteFullGroupCStar
public import Papers.DixmierSpectra260926319v2.Certificate.KernelSequence
public import Papers.DixmierSpectra260926319v2.Certificate.CrossedRegularCommutant
public import Papers.DixmierSpectra260926319v2.Certificate.RegularHilbertCovariance
public import Toolkit.Staging.CStarTensorNorms.StateExtension

/-!
# Full group C*-algebras which are not exact

Let p be a homomorphism of a discrete group G₀ into a group Γ whose finite subsets are separated by
finite quotients. The functional ψ(u(g) ⊗ u(h)) = 1 if p(g) = p(h), and 0 otherwise, on the tensor
product of the full group C*-algebra A = C*(G₀) with itself is bounded by the least C*-norm: for a
finite quotient it is a vector functional of the tensor product of two regular representations. If A
is exact, then ψ is bounded by the least norm of the image in A ⊗ B(ℓ²(Γ)), where A acts on ℓ²(Γ) by
p and the regular representation. So ψ extends to a state, whose restriction to the bounded
functions on Γ is invariant under the translations by p(G₀). This is the argument of S. Wassermann,
*On tensor products of certain group C*-algebras* (1976). -/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator Toolkit.Foundations.Operator.Nuclearity
open DiscreteFullGroupCStar Toolkit.Tricks.Analysis.Normed
open scoped CStarAlgebra TensorProduct InnerProductSpace ENNReal

universe u

namespace FullGroupNonexactness

variable {G₀ Γ : Type u} [Group G₀] [Group Γ]

local notation "A" => MaximalGroupCStar G₀

/-- The generators of the full group C*-algebra. -/
local notation "gen" => maximalGroupCStarGenerator G₀

lemma gen_mul (g h : G₀) : gen g * gen h = gen (g * h) :=
  (congrArg Subtype.val (map_mul (maximalGroupCStarUnitaryHom G₀) g h)).symm

lemma gen_one : gen 1 = 1 := congrArg Subtype.val (map_one (maximalGroupCStarUnitaryHom G₀))

lemma star_gen (g : G₀) : star (gen g) = gen g⁻¹ :=
  (congrArg Subtype.val (map_inv (maximalGroupCStarUnitaryHom G₀) g)).symm

lemma norm_gen_le (g : G₀) : ‖gen g‖ ≤ 1 := by
  have h1 := CStarRing.norm_star_mul_self (x := gen g)
  rw [star_gen, gen_mul, inv_mul_cancel, gen_one] at h1
  have h2 : ‖(1 : A)‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial A with h | h
    · rw [Subsingleton.elim (1 : A) 0, norm_zero]
      exact zero_le_one
    · exact norm_one.le
  by_contra! h3
  nlinarith

variable (G₀) in
/-- The linear span of the generators. -/
def genSpan : Submodule ℂ A := Submodule.span ℂ (Set.range (maximalGroupCStarGenerator G₀))

/-- The span of the generators is dense. -/
lemma dense_genSpan : Dense (genSpan G₀ : Set A) := by
  have h1 : ∀ x ∈ StarAlgebra.adjoin ℂ (Set.range fun g : G₀ ↦
      (maximalGroupCStarAmbientRepresentation G₀ g : MaximalGroupCStarAmbient G₀)),
      ∃ y ∈ genSpan G₀, (y : MaximalGroupCStarAmbient G₀) = x := by
    intro x hx
    induction hx using StarAlgebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      exact ⟨gen g, Submodule.subset_span ⟨g, rfl⟩, rfl⟩
    | algebraMap c =>
      refine ⟨c • gen 1, Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩), ?_⟩
      rw [gen_one, Algebra.algebraMap_eq_smul_one]
      rfl
    | add x y _ _ hx hy =>
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact ⟨x' + y', add_mem hx' hy', rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      refine ⟨x' * y', ?_, rfl⟩
      have h2 : genSpan G₀ * genSpan G₀ ≤ genSpan G₀ := by
        rw [genSpan, Submodule.span_mul_span]
        refine Submodule.span_mono ?_
        rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨h, rfl⟩, rfl⟩
        exact ⟨g * h, (gen_mul g h).symm⟩
      exact h2 (Submodule.mul_mem_mul hx' hy')
    | star x _ hx =>
      obtain ⟨x', hx', rfl⟩ := hx
      refine ⟨star x', ?_, rfl⟩
      refine Submodule.span_induction (p := fun x _ ↦ star x ∈ genSpan G₀) ?_ ?_ ?_ ?_ hx'
      · rintro _ ⟨g, rfl⟩
        rw [star_gen]
        exact Submodule.subset_span ⟨g⁻¹, rfl⟩
      · rw [star_zero]
        exact zero_mem _
      · intro x y _ _ hx hy
        rw [star_add]
        exact add_mem hx hy
      · intro c x _ hx
        rw [star_smul]
        exact Submodule.smul_mem _ _ hx
  intro x
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp x.2 ε hε
  obtain ⟨y', hy', rfl⟩ := h1 y hy
  exact ⟨y', hy', hxy⟩

section Regular

variable (p : G₀ →* Γ)

/-- The representation of the full group C*-algebra on ℓ²(Γ) given by the homomorphism p and the
regular representation. -/
def regularLift : A →⋆ₐ[ℂ] (CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ) :=
  (maximalGroupCStar_existsUnique_lift G₀
    ((Unitary.linearIsometryEquiv.symm.toMonoidHom.comp (regularPointLeftShift Γ)).comp p)).choose

lemma regularLift_gen (g : G₀) (f : CrossedPointL2 Γ) :
    regularLift p (gen g) f = regularPointLeftShift Γ (p g) f :=
  congrArg (fun T : CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ ↦ T f)
    ((maximalGroupCStar_existsUnique_lift G₀ ((Unitary.linearIsometryEquiv.symm.toMonoidHom.comp
      (regularPointLeftShift Γ)).comp p)).choose_spec.1 g)

variable [DecidableEq Γ]

/-- The basis vectors of ℓ²(Γ). -/
def basisVector (x : Γ) : CrossedPointL2 Γ := lp.single 2 x (1 : ℂ)

omit [Group Γ] in
lemma inner_basisVector (x : Γ) (f : CrossedPointL2 Γ) : ⟪basisVector x, f⟫_ℂ = f x := by
  rw [basisVector, lp.inner_single_left]
  simp

omit [Group Γ] in
lemma basisVector_apply (x y : Γ) : basisVector x y = if x = y then (1 : ℂ) else 0 := by
  by_cases h : x = y
  · rw [if_pos h, h]
    exact lp.single_apply_self (E := fun _ : Γ ↦ ℂ) 2 y 1
  · rw [if_neg h]
    exact lp.single_apply_ne (E := fun _ : Γ ↦ ℂ) 2 x 1 (Ne.symm h)

omit [Group Γ] in
lemma norm_basisVector (x : Γ) : ‖basisVector x‖ = 1 := by
  rw [basisVector, lp.norm_single (by norm_num), norm_one]

lemma regularLift_gen_basisVector (g : G₀) (x : Γ) :
    regularLift p (gen g) (basisVector x) = basisVector (p g * x) := by
  rw [regularLift_gen]
  exact regularPointLeftShift_apply_single _ _ _

/-- The functional which is 1 at (g, h) if p(g) = p(h), and 0 otherwise. -/
def diagonalSum : (G₀ × G₀ →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.lsum ℂ fun x ↦ if p x.1 = p x.2 then LinearMap.id else 0

lemma diagonalSum_single (x : G₀ × G₀) (c : ℂ) :
    diagonalSum p (Finsupp.single x c) = if p x.1 = p x.2 then c else 0 := by
  rw [diagonalSum, Finsupp.lsum_single]
  split_ifs <;> rfl

variable (G₀) in
/-- The tensor Σ c(g, h) u(g) ⊗ u(h). -/
def genTensor : (G₀ × G₀ →₀ ℂ) →ₗ[ℂ] A ⊗[ℂ] A :=
  Finsupp.lsum ℂ fun x ↦ LinearMap.toSpanSingleton ℂ _ (gen x.1 ⊗ₜ[ℂ] gen x.2)

lemma genTensor_single (x : G₀ × G₀) (c : ℂ) :
    genTensor G₀ (Finsupp.single x c) = c • (gen x.1 ⊗ₜ[ℂ] gen x.2) := by
  rw [genTensor, Finsupp.lsum_single]
  rfl

/-- **Finite groups**: the functional is a vector functional of the tensor product of two regular
representations. -/
lemma norm_diagonalSum_le_of_finite [Finite Γ] (c : G₀ × G₀ →₀ ℂ) :
    ‖diagonalSum p c‖ ≤ minimalCStarTensorNorm A A (genTensor G₀ c) := by
  let _ := Fintype.ofFinite Γ
  let L : A →⋆ₙₐ[ℂ] (CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ) :=
    (regularLift p).toNonUnitalStarAlgHom
  let ξ : CrossedPointL2 Γ ⊗[ℂ] CrossedPointL2 Γ := ∑ x, basisVector x ⊗ₜ[ℂ] basisVector x
  have h1 (T : CrossedPointL2 Γ ⊗[ℂ] CrossedPointL2 Γ) (g h : G₀) :
      ⟪ξ, ∑ x, basisVector (p g * x) ⊗ₜ[ℂ] basisVector (p h * x)⟫_ℂ =
        (Fintype.card Γ : ℂ) * if p g = p h then 1 else 0 := by
    rw [inner_sum]
    have h2 (x : Γ) : ⟪ξ, basisVector (p g * x) ⊗ₜ[ℂ] basisVector (p h * x)⟫_ℂ =
        if p g = p h then 1 else 0 := by
      rw [sum_inner]
      have h3 (y : Γ) : ⟪basisVector y ⊗ₜ[ℂ] basisVector y,
          basisVector (p g * x) ⊗ₜ[ℂ] basisVector (p h * x)⟫_ℂ =
          if p g * x = y then (if p g = p h then 1 else 0) else 0 := by
        rw [TensorProduct.inner_tmul, inner_basisVector, inner_basisVector, basisVector_apply,
          basisVector_apply]
        by_cases h4 : p g * x = y
        · rw [if_pos h4, if_pos h4, one_mul, ← h4]
          exact if_congr ⟨fun h ↦ (mul_right_cancel h).symm, fun h ↦ by rw [h]⟩ rfl rfl
        · rw [if_neg h4, if_neg h4, zero_mul]
      rw [Finset.sum_congr rfl fun y _ ↦ h3 y, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    rw [Finset.sum_congr rfl fun x _ ↦ h2 x, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have h2 (c : G₀ × G₀ →₀ ℂ) : ⟪ξ, tensorAction L L (genTensor G₀ c) ξ⟫_ℂ =
      (Fintype.card Γ : ℂ) * diagonalSum p c := by
    induction c using Finsupp.induction_linear with
    | zero => simp only [map_zero, zero_apply, inner_zero_right, mul_zero]
    | add c d hc hd =>
      simp only [map_add, add_apply, inner_add_right, mul_add, hc, hd]
    | single x c =>
      rw [genTensor_single, diagonalSum_single, map_smul, smul_apply, inner_smul_right, map_sum]
      have h3 : ∑ y, tensorAction L L (gen x.1 ⊗ₜ[ℂ] gen x.2) (basisVector y ⊗ₜ[ℂ] basisVector y) =
          ∑ y, basisVector (p x.1 * y) ⊗ₜ[ℂ] basisVector (p x.2 * y) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [tensorAction_tmul_tmul]
        exact congrArg₂ (· ⊗ₜ[ℂ] ·) (regularLift_gen_basisVector p x.1 y)
          (regularLift_gen_basisVector p x.2 y)
      rw [h3, h1 ξ]
      split_ifs <;> ring
  have hξ : ‖ξ‖ ^ 2 = Fintype.card Γ := by
    have h3 := h1 ξ 1 1
    simp only [map_one, one_mul, if_true, mul_one] at h3
    have h4 : ⟪ξ, ξ⟫_ℂ = (Fintype.card Γ : ℂ) := h3
    rw [inner_self_eq_norm_sq_to_K] at h4
    have h5 : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = ((Fintype.card Γ : ℝ) : ℂ) := by
      push_cast
      exact h4
    exact Complex.ofReal_injective h5
  have hpos : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have h3 : ‖tensorAction L L (genTensor G₀ c)‖ ≤ minimalCStarTensorNorm A A (genTensor G₀ c) :=
    (isLeast_minimalCStarTensorNorm A A).1.spatialSeminorm_le L L _
  have h4 : (Fintype.card Γ : ℝ) * ‖diagonalSum p c‖ ≤
      Fintype.card Γ * ‖tensorAction L L (genTensor G₀ c)‖ := by
    calc (Fintype.card Γ : ℝ) * ‖diagonalSum p c‖ =
        ‖⟪ξ, tensorAction L L (genTensor G₀ c) ξ⟫_ℂ‖ := by
          rw [h2, norm_mul, Complex.norm_natCast]
      _ ≤ ‖ξ‖ * (‖tensorAction L L (genTensor G₀ c)‖ * ‖ξ‖) :=
          (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ = _ := by
          rw [← hξ]
          ring
  exact (le_of_mul_le_mul_left h4 hpos).trans h3

/-- **Residually finite groups**: the functional is bounded by the least C*-norm if finite sets of
elements are separated by finite quotients. -/
lemma norm_diagonalSum_le (hfin : ∀ E : Finset Γ, ∃ (G : Type u) (_ : Group G) (_ : Finite G)
      (r : Γ →* G), Set.InjOn r E) (c : G₀ × G₀ →₀ ℂ) :
    ‖diagonalSum p c‖ ≤ minimalCStarTensorNorm A A (genTensor G₀ c) := by
  classical
  obtain ⟨G, _, _, r, hr⟩ := hfin (c.support.image (fun x ↦ p x.1) ∪ c.support.image fun x ↦ p x.2)
  have h1 : diagonalSum p c = diagonalSum (r.comp p) c := by
    rw [diagonalSum, diagonalSum, Finsupp.lsum_apply, Finsupp.lsum_apply]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have h2 : p x.1 = p x.2 ↔ (r.comp p) x.1 = (r.comp p) x.2 := by
      refine ⟨fun h ↦ congrArg r h, fun h ↦ hr ?_ ?_ h⟩
      · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
      · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
    exact congrArg (fun F : ℂ →ₗ[ℂ] ℂ ↦ F (c x)) (if_congr h2 rfl rfl)
  rw [h1]
  exact norm_diagonalSum_le_of_finite (r.comp p) c

/-- The functional on A ⊗ A which pairs the values of two elements at the basis vector of the unit.
-/
def pairing : A ⊗[ℂ] A →ₗ[ℂ] ℂ :=
  TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun a d ↦ ⟪star (regularLift p a (basisVector 1)), regularLift p d (basisVector 1)⟫_ℂ)
    (fun a b d ↦ by rw [map_add, add_apply, star_add, inner_add_left])
    (fun c a d ↦ by
      rw [map_smul, smul_apply, star_smul, inner_smul_left, RCLike.star_def, starRingEnd_self_apply]
      rfl)
    (fun a d e ↦ by rw [map_add, add_apply, inner_add_right])
    (fun c a d ↦ by
      rw [map_smul, smul_apply, inner_smul_right]
      rfl))

lemma pairing_tmul (a d : A) : pairing p (a ⊗ₜ d) =
    ⟪star (regularLift p a (basisVector 1)), regularLift p d (basisVector 1)⟫_ℂ := rfl

lemma pairing_gen (g h : G₀) : pairing p (gen g ⊗ₜ gen h) = if p g = p h then 1 else 0 := by
  have h1 (x : Γ) : star (basisVector x) = basisVector x := lp.ext (funext fun y ↦ by
    change star (basisVector x y) = basisVector x y
    rw [basisVector_apply]
    split_ifs
    · exact star_one ℂ
    · exact star_zero ℂ)
  rw [pairing_tmul, regularLift_gen_basisVector, regularLift_gen_basisVector, h1, mul_one, mul_one,
    inner_basisVector, basisVector_apply]
  exact if_congr ⟨Eq.symm, Eq.symm⟩ rfl rfl

lemma pairing_genTensor (c : G₀ × G₀ →₀ ℂ) : pairing p (genTensor G₀ c) = diagonalSum p c := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add c d hc hd => rw [map_add, map_add, map_add, hc, hd]
  | single x c =>
    rw [genTensor_single, map_smul, pairing_gen, diagonalSum_single, smul_eq_mul]
    split_ifs <;> ring

lemma norm_pairing_tmul_le (a d : A) : ‖pairing p (a ⊗ₜ d)‖ ≤ ‖a‖ * ‖d‖ := by
  have h1 (a : A) : ‖regularLift p a (basisVector 1)‖ ≤ ‖a‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_basisVector, mul_one]
    exact NonUnitalStarAlgHom.norm_apply_le (regularLift p).toNonUnitalStarAlgHom a
  rw [pairing_tmul]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_star]
  exact mul_le_mul (h1 a) (h1 d) (norm_nonneg _) (norm_nonneg _)

/-- The functional is bounded by the least C*-norm. -/
theorem norm_pairing_le (hfin : ∀ E : Finset Γ, ∃ (G : Type u) (_ : Group G) (_ : Finite G)
      (r : Γ →* G), Set.InjOn r E) (y : A ⊗[ℂ] A) :
    ‖pairing p y‖ ≤ minimalCStarTensorNorm A A y := by
  refine norm_apply_le_of_dense dense_genSpan dense_genSpan (pairing p) (norm_pairing_tmul_le p)
    (fun y hy ↦ ?_) y
  have h1 : Submodule.map₂ (TensorProduct.mk ℂ A A) (genSpan G₀) (genSpan G₀) ≤
      LinearMap.range (genTensor G₀) := by
    rw [genSpan, Submodule.map₂_span_span, Submodule.span_le]
    rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨h, rfl⟩, rfl⟩
    exact ⟨Finsupp.single (g, h) 1, by rw [genTensor_single, one_smul]; rfl⟩
  obtain ⟨c, rfl⟩ := h1 hy
  rw [pairing_genTensor]
  exact norm_diagonalSum_le p hfin c

/-- If the full group C*-algebra is exact, then the functional is bounded by the least C*-norm of
the image in A ⊗ B(ℓ²(Γ)). -/
theorem norm_pairing_le_of_exact (hA : CStarExact.{u + 1, u + 1} A)
    (hfin : ∀ E : Finset Γ, ∃ (G : Type u) (_ : Group G) (_ : Finite G) (r : Γ →* G), Set.InjOn r E)
    (y : A ⊗[ℂ] A) : ‖pairing p y‖ ≤
      minimalCStarTensorNorm A (CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ)
        (LinearMap.lTensor A ((regularLift p).toNonUnitalStarAlgHom :
          A →ₗ[ℂ] (CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ)) y) := by
  refine norm_apply_le_of_exact hA _ (pairing p) (norm_pairing_le p hfin) (fun a d hd ↦ ?_) y
  have h1 : regularLift p d = 0 := hd
  rw [pairing_tmul, h1, zero_apply, inner_zero_right]

end Regular

section Mean

local notation "𝓑" => CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ

omit [Group Γ] in
open Classical in
/-- The projection of ℓ²(Γ) onto the functions supported in a set. -/
def setProjection (S : Set Γ) : 𝓑 :=
  boundedComplexDiagonal (fun t ↦ if t ∈ S then 1 else 0) 1 zero_le_one fun t ↦ by
    split_ifs
    · exact norm_one.le
    · rw [norm_zero]
      exact zero_le_one

omit [Group Γ] in
open Classical in
lemma setProjection_apply (S : Set Γ) (f : CrossedPointL2 Γ) (t : Γ) :
    setProjection S f t = if t ∈ S then f t else 0 := by
  change (if t ∈ S then (1 : ℂ) else 0) * f t = _
  split_ifs
  · exact one_mul _
  · exact zero_mul _

omit [Group Γ] in
lemma setProjection_univ : setProjection (Set.univ : Set Γ) = 1 :=
  ContinuousLinearMap.ext fun f ↦ lp.ext (funext fun t ↦ by
    rw [setProjection_apply, if_pos (Set.mem_univ t)]
    rfl)

omit [Group Γ] in
lemma setProjection_union {S T : Set Γ} (h : Disjoint S T) :
    setProjection (S ∪ T) = setProjection S + setProjection T :=
  ContinuousLinearMap.ext fun f ↦ lp.ext (funext fun t ↦ by
    change setProjection (S ∪ T) f t = setProjection S f t + setProjection T f t
    rw [setProjection_apply, setProjection_apply, setProjection_apply]
    by_cases h1 : t ∈ S
    · rw [if_pos (Set.mem_union_left _ h1), if_pos h1, if_neg (Set.disjoint_left.mp h h1), add_zero]
    · by_cases h2 : t ∈ T
      · rw [if_pos (Set.mem_union_right _ h2), if_neg h1, if_pos h2, zero_add]
      · rw [if_neg (fun h ↦ h.elim h1 h2), if_neg h1, if_neg h2, add_zero])

omit [Group Γ] in
lemma star_setProjection_mul (S : Set Γ) : star (setProjection S) * setProjection S =
    setProjection S := by
  have h1 : star (setProjection S) = setProjection S := by
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (fun f g ↦ ?_) |>.symm
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun t ↦ ?_
    rw [setProjection_apply, setProjection_apply]
    split_ifs
    · rfl
    · rw [inner_zero_left, inner_zero_right]
  rw [h1]
  refine ContinuousLinearMap.ext fun f ↦ lp.ext (funext fun t ↦ ?_)
  change setProjection S (setProjection S f) t = setProjection S f t
  rw [setProjection_apply, setProjection_apply]
  split_ifs <;> rfl

/-- The regular representation translates the projections. -/
lemma regularLift_conj_setProjection (p : G₀ →* Γ) (g : G₀) (S : Set Γ) :
    regularLift p (gen g) * setProjection S * regularLift p (gen g⁻¹) =
      setProjection {t | (p g)⁻¹ * t ∈ S} :=
  ContinuousLinearMap.ext fun f ↦ lp.ext (funext fun t ↦ by
    change regularLift p (gen g) (setProjection S (regularLift p (gen g⁻¹) f)) t = _
    rw [regularLift_gen, regularPointLeftShift_apply, setProjection_apply, regularLift_gen,
      regularPointLeftShift_apply, setProjection_apply, map_inv, inv_inv, mul_inv_cancel_left]
    rfl)

/-- Let T be a *-homomorphism of A₁ ⊗ D, L a *-homomorphism of A₁ into D and φ a functional on A₁ ⊗
A₁ with φ(1 ⊗ 1) = 1 which is bounded by the norm of T ∘ (1 ⊗ L). Then D has a positive functional m
with m(1) = 1 which is invariant under conjugation by L(u) for each unitary u with φ(u ⊗ u) = 1. -/
theorem exists_invariant_functional {A₁ D B : Type*} [CStarAlgebra A₁] [CStarAlgebra D]
    [CStarAlgebra B]
    (T : A₁ ⊗[ℂ] D →⋆ₙₐ[ℂ] B) (hT : ∀ a d, ‖T (a ⊗ₜ d)‖ ≤ ‖a‖ * ‖d‖) (L : A₁ →⋆ₐ[ℂ] D)
    (φ : A₁ ⊗[ℂ] A₁ →ₗ[ℂ] ℂ) (hφ : ∀ y, ‖φ y‖ ≤ ‖T (LinearMap.lTensor A₁
      (L.toNonUnitalStarAlgHom : A₁ →ₗ[ℂ] D) y)‖) (h1 : φ (1 ⊗ₜ 1) = 1) :
    ∃ m : D →ₗ[ℂ] ℂ, m 1 = 1 ∧ (∀ d, 0 ≤ (m (star d * d)).re) ∧
      ∀ u : A₁, u * star u = 1 → ‖u‖ ≤ 1 → φ (u ⊗ₜ u) = 1 →
        ∀ d, m (L u * d * star (L u)) = m d := by
  let T₀ : A₁ ⊗[ℂ] A₁ →ₗ[ℂ] B :=
    (T : A₁ ⊗[ℂ] D →ₗ[ℂ] B).comp (LinearMap.lTensor A₁ (L.toNonUnitalStarAlgHom : A₁ →ₗ[ℂ] D))
  have hT₀ (a d : A₁) : T₀ (a ⊗ₜ d) = T (a ⊗ₜ L d) := rfl
  have he : T₀ (1 ⊗ₜ 1) = T 1 := by
    rw [hT₀, map_one, Algebra.TensorProduct.one_def]
  obtain ⟨f, hf, hfT⟩ := exists_state_comp_eq T₀ φ hφ (e := 1 ⊗ₜ 1)
    (by rw [he, ← map_star, ← map_mul, star_one, one_mul])
    (fun x ↦ by
      rw [he]
      change T 1 * T (LinearMap.lTensor A₁ (L.toNonUnitalStarAlgHom : A₁ →ₗ[ℂ] D) x) * T 1 = _
      rw [← map_mul, ← map_mul, one_mul, mul_one]
      rfl) h1
  let m : D →ₗ[ℂ] ℂ :=
    { toFun := fun d ↦ f (T (1 ⊗ₜ d))
      map_add' := fun x y ↦ by rw [TensorProduct.tmul_add, map_add, map_add]
      map_smul' := fun c x ↦ by
        rw [TensorProduct.tmul_smul, map_smul, map_smul]
        rfl }
  have hm (d : D) : m d = f (T (1 ⊗ₜ d)) := rfl
  refine ⟨m, ?_, fun d ↦ ?_, fun u hu hu1 hφu d ↦ ?_⟩
  · have h2 := hfT (1 ⊗ₜ 1)
    rwa [hT₀, map_one, h1] at h2
  · have h2 : T (1 ⊗ₜ (star d * d)) = star (T (1 ⊗ₜ d)) * T (1 ⊗ₜ d) := by
      rw [← map_star, ← map_mul, TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        star_one, one_mul]
    rw [hm, h2]
    exact (hf.1 _).1
  · have h2 : T (u ⊗ₜ L u) * T (1 ⊗ₜ d) * star (T (u ⊗ₜ L u)) =
        T (1 ⊗ₜ (L u * d * star (L u))) := by
      rw [← map_star, ← map_mul, ← map_mul, TensorProduct.star_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hu]
    have h3 : f (T (u ⊗ₜ L u)) = 1 := by rw [← hT₀, hfT, hφu]
    have h4 : ‖T (u ⊗ₜ L u)‖ ≤ 1 := (hT _ _).trans (mul_le_one₀ hu1 (norm_nonneg _)
      ((NonUnitalStarAlgHom.norm_apply_le L.toNonUnitalStarAlgHom u).trans hu1))
    rw [hm, hm, ← h2]
    exact quasiState_conj_eq hf h4 h3 (T (1 ⊗ₜ d))

/-- If the full group C*-algebra is exact, then the bounded operators on ℓ²(Γ) have a positive
functional which is invariant under conjugation by the regular representation. -/
theorem exists_invariant_functional_of_exact (hA : CStarExact.{u + 1, u + 1} A) (p : G₀ →* Γ)
    (hfin : ∀ E : Finset Γ, ∃ (G : Type u) (_ : Group G) (_ : Finite G) (r : Γ →* G),
      Set.InjOn r E) :
    ∃ m : 𝓑 →ₗ[ℂ] ℂ, m 1 = 1 ∧ (∀ d, 0 ≤ (m (star d * d)).re) ∧
      ∀ u : A, u * star u = 1 → ‖u‖ ≤ 1 → (haveI := Classical.decEq Γ; pairing p (u ⊗ₜ u) = 1) →
        ∀ d, m (regularLift p u * d * star (regularLift p u)) = m d := by
  classical
  obtain ⟨⟨K, π⟩, hπ⟩ := exists_faithful_hilbertRepresentation A
  have hT (x : A ⊗[ℂ] 𝓑) : ‖spatialRepresentation π (NonUnitalStarAlgHom.id ℂ 𝓑) x‖ =
      minimalCStarTensorNorm A 𝓑 x := norm_spatial_of hπ Function.injective_id x
  have h1 : pairing p (1 ⊗ₜ 1) = 1 := by
    rw [← gen_one, pairing_gen, if_pos rfl]
  have h2 := exists_invariant_functional (spatialRepresentation π (NonUnitalStarAlgHom.id ℂ 𝓑))
    (fun a d ↦ (hT _).trans_le ((isLeast_minimalCStarTensorNorm A 𝓑).1.isCStarSeminorm.tmul_le a d))
    (regularLift p) (pairing p)
    (fun y ↦ (norm_pairing_le_of_exact p hA hfin y).trans_eq (hT _).symm) h1
  convert h2

/-- **Exact full group C*-algebras and invariant means**: let p be a homomorphism of G₀ into a group
Γ whose finite subsets are separated by finite quotients. If the full group C*-algebra of G₀ is
exact, then there is a finitely additive probability measure on the subsets of Γ which is invariant
under the left translations by the elements of the image of p. -/
theorem exists_invariant_mean (hA : CStarExact.{u + 1, u + 1} A) (p : G₀ →* Γ)
    (hfin : ∀ E : Finset Γ, ∃ (G : Type u) (_ : Group G) (_ : Finite G) (r : Γ →* G),
      Set.InjOn r E) :
    ∃ μ : Set Γ → ℝ, μ Set.univ = 1 ∧ (∀ S, 0 ≤ μ S) ∧
      (∀ S T, Disjoint S T → μ (S ∪ T) = μ S + μ T) ∧
        ∀ g S, μ {t | p g * t ∈ S} = μ S := by
  classical
  obtain ⟨m, h1, hpos, hinv⟩ := exists_invariant_functional_of_exact hA p hfin
  refine ⟨fun S ↦ (m (setProjection S)).re, ?_, fun S ↦ ?_, fun S S' h ↦ ?_, fun g S ↦ ?_⟩
  · change (m (setProjection Set.univ)).re = 1
    rw [setProjection_univ, h1, Complex.one_re]
  · have h2 := hpos (setProjection S)
    rwa [star_setProjection_mul] at h2
  · change (m (setProjection (S ∪ S'))).re = _
    rw [setProjection_union h, map_add, Complex.add_re]
  · have h2 := hinv (gen g⁻¹) (by rw [star_gen, inv_inv, gen_mul, inv_mul_cancel, gen_one])
      (norm_gen_le _) (by
        convert (pairing_gen p g⁻¹ g⁻¹).trans (if_pos rfl)) (setProjection S)
    have h3 := regularLift_conj_setProjection p g⁻¹ S
    rw [inv_inv, map_inv, inv_inv] at h3
    rw [← map_star, star_gen, inv_inv, h3] at h2
    exact congrArg Complex.re h2

end Mean

end FullGroupNonexactness

end Papers.DixmierSpectra260926319v2.Certificate
