module

public import Toolkit.Staging.UnitaryCocycles.CoordinateFlips
public import Toolkit.Staging.UnitaryCocycles.Mixing
public import Toolkit.Foundations.Operator.Intertwiners

/-!
# Cocycles of eventual equality with values in a locally finite group

Let g₀, g₁, … be a sequence in a countable group Λ. For a sequence x of zeros and ones let ψ_k(x) be
the product of the elements g_i for i < k with x_i = 1, in increasing order of i. If x and y agree
from the place k on, then the element ψ_k(y)ψ_k(x)⁻¹ does not depend on k. This gives a cocycle c of
eventual equality with values in Λ. Suppose that Λ is locally finite. For a suitable sequence, every
bounded measurable field T of operators with π'(c(x, y))T(x) = T(y)π(c(x, y)) almost everywhere is
constant, for all unitary representations π and π' of Λ. Hence the unitary equivalence of the
irreducible unitary representations of Λ on a Hilbert space H reduces to the equivalence of the
irreducible unitary cocycles of eventual equality with values in the unitary group of H.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.UnitaryCocycles

open MeasureTheory TopologicalSpace Filter Topology
open Toolkit.Foundations.Operator.MeasurableFields Toolkit.Foundations.Operator.FreeGroupInduction

universe u v

variable {Λ : Type u} [Group Λ]

/-! ### The cocycle -/

/-- [The product of the elements g_i for i < k with x_i = 1](goal), for [a sequence in a
group](hyp:g). -/
def subproduct (g : ℕ → Λ) : ℕ → (ℕ → Bool) → Λ
  | 0, _ => 1
  | k + 1, x => subproduct g k x * bif x k then g k else 1

theorem subproduct_congr (g : ℕ → Λ) {k : ℕ} {x y : ℕ → Bool} (h : ∀ i, i < k → x i = y i) :
    subproduct g k x = subproduct g k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [subproduct, subproduct, ih fun i hi ↦ h i (hi.trans (Nat.lt_succ_self k)),
      h k (Nat.lt_succ_self k)]

theorem subproduct_mul_inv_eq (g : ℕ → Λ) {k l : ℕ} (hkl : k ≤ l) {x y : ℕ → Bool}
    (h : ∀ i, k ≤ i → x i = y i) :
    subproduct g l y * (subproduct g l x)⁻¹ = subproduct g k y * (subproduct g k x)⁻¹ := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    rw [subproduct, subproduct, h l hl, mul_inv_rev, mul_assoc, mul_inv_cancel_left, ih]

/-- [The cocycle c(x, y) = ψ_k(y)ψ_k(x)⁻¹ of eventual equality](goal), where k is the first place
from which x and y agree. -/
noncomputable def productCocycle (g : ℕ → Λ) (x y : ℕ → Bool) : Λ :=
  subproduct g (sInf {k | ∀ i, k ≤ i → x i = y i}) y *
    (subproduct g (sInf {k | ∀ i, k ≤ i → x i = y i}) x)⁻¹

theorem productCocycle_eq (g : ℕ → Λ) {k : ℕ} {x y : ℕ → Bool} (h : ∀ i, k ≤ i → x i = y i) :
    productCocycle g x y = subproduct g k y * (subproduct g k x)⁻¹ := by
  have h1 : sInf {k | ∀ i, k ≤ i → x i = y i} ∈ {k | ∀ i, k ≤ i → x i = y i} := Nat.sInf_mem ⟨k, h⟩
  have h2 : k ∈ {k | ∀ i, k ≤ i → x i = y i} := h
  exact (subproduct_mul_inv_eq g (Nat.sInf_le h2) h1).symm

theorem productCocycle_mul (g : ℕ → Λ) {x y z : ℕ → Bool} (h : EventuallyEqual x y)
    (h' : EventuallyEqual y z) :
    productCocycle g x z = productCocycle g y z * productCocycle g x y := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := h'
  have h1 : ∀ i, max k l ≤ i → x i = y i := fun i hi ↦ hk i (le_of_max_le_left hi)
  have h2 : ∀ i, max k l ≤ i → y i = z i := fun i hi ↦ hl i (le_of_max_le_right hi)
  rw [productCocycle_eq g h1, productCocycle_eq g h2,
    productCocycle_eq g fun i hi ↦ (h1 i hi).trans (h2 i hi)]
  group

section Measurability

variable [Countable Λ]

theorem measurable_subproduct (g : ℕ → Λ) (k : ℕ) :
    @Measurable _ Λ _ ⊤ (subproduct g k) := by
  let _ : MeasurableSpace Λ := ⊤
  have : DiscreteMeasurableSpace Λ := ⟨fun _ ↦ trivial⟩
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact (Measurable.of_discrete (f := fun p : Λ × Bool ↦ p.1 * bif p.2 then g k else 1)).comp
      (ih.prodMk (measurable_pi_apply k))

theorem measurable_productCocycle (g : ℕ → Λ) :
    @Measurable _ Λ _ ⊤ fun p : {p : (ℕ → Bool) × (ℕ → Bool) // EventuallyEqual p.1 p.2} ↦
      productCocycle g p.val.1 p.val.2 := by
  let _ : MeasurableSpace Λ := ⊤
  have : DiscreteMeasurableSpace Λ := ⟨fun _ ↦ trivial⟩
  refine measurable_to_countable' fun h ↦ ?_
  have h1 : (fun p : {p : (ℕ → Bool) × (ℕ → Bool) // EventuallyEqual p.1 p.2} ↦
      productCocycle g p.val.1 p.val.2) ⁻¹' {h} = Subtype.val ⁻¹' ⋃ k : ℕ,
        ((⋂ i : {i : ℕ // k ≤ i}, {p : (ℕ → Bool) × (ℕ → Bool) | p.1 i = p.2 i}) ∩
          {p | subproduct g k p.2 * (subproduct g k p.1)⁻¹ = h}) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_singleton_iff]
    constructor
    · intro hp
      obtain ⟨k, hk⟩ := p.property
      exact ⟨k, fun i ↦ hk i i.property, by rwa [productCocycle_eq g hk] at hp⟩
    · rintro ⟨k, hk, hp⟩
      rw [productCocycle_eq g fun i hi ↦ hk ⟨i, hi⟩]
      exact hp
  rw [h1]
  refine measurable_subtype_coe (MeasurableSet.iUnion fun k ↦ MeasurableSet.inter
    (MeasurableSet.iInter fun i ↦ measurableSet_eq_fun
      ((measurable_pi_apply (i : ℕ)).comp measurable_fst)
      ((measurable_pi_apply (i : ℕ)).comp measurable_snd)) ?_)
  exact (Measurable.of_discrete (f := fun p : Λ × Λ ↦ p.2 * p.1⁻¹)).comp
    (((measurable_subproduct g k).comp measurable_fst).prodMk
      ((measurable_subproduct g k).comp measurable_snd)) (measurableSet_singleton h)

end Measurability

/-! ### Rigidity -/

section Rigidity

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- [The operator of a unitary map](goal). -/
noncomputable def unitaryOp (U : H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H :=
  U.toContinuousLinearEquiv.toContinuousLinearMap

theorem unitaryOp_apply (U : H ≃ₗᵢ[ℂ] H) (v : H) : unitaryOp U v = U v := rfl

theorem norm_unitaryOp_comp_le {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (U : H ≃ₗᵢ[ℂ] H) (A : L →L[ℂ] H) : ‖(unitaryOp U).comp A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ by
    rw [ContinuousLinearMap.comp_apply, unitaryOp_apply, LinearIsometryEquiv.norm_map]
    exact A.le_opNorm v

theorem norm_comp_unitaryOp_le {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (A : H →L[ℂ] L) (U : H ≃ₗᵢ[ℂ] H) : ‖A.comp (unitaryOp U)‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ by
    rw [ContinuousLinearMap.comp_apply, unitaryOp_apply]
    exact (A.le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

/-- [The action h ↦ (A ↦ π'(h)Aπ(h)⁻¹) on the operators](goal), for [two unitary
representations](hyp:π,π'). -/
noncomputable def conjAction (π : Λ →* (H ≃ₗᵢ[ℂ] H)) (π' : Λ →* (K ≃ₗᵢ[ℂ] K)) :
    Λ →* ((H →L[ℂ] K) →ₗ[ℂ] (H →L[ℂ] K)) where
  toFun h :=
    { toFun := fun A ↦ (unitaryOp (π' h)).comp (A.comp (unitaryOp (π h⁻¹)))
      map_add' := fun A B ↦ by rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      map_smul' := fun c A ↦ by
        rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
        rfl }
  map_one' := by
    ext A v
    change π' 1 (A (π 1⁻¹ v)) = A v
    rw [inv_one, map_one, map_one]
    rfl
  map_mul' h k := by
    ext A v
    change π' (h * k) (A (π (h * k)⁻¹ v)) = π' h (π' k (A (π k⁻¹ (π h⁻¹ v))))
    rw [mul_inv_rev, rep_mul_apply, rep_mul_apply]

theorem conjAction_apply (π : Λ →* (H ≃ₗᵢ[ℂ] H)) (π' : Λ →* (K ≃ₗᵢ[ℂ] K)) (h : Λ) (A : H →L[ℂ] K)
    (v : H) : conjAction π π' h A v = π' h (A (π h⁻¹ v)) := rfl

theorem norm_conjAction (π : Λ →* (H ≃ₗᵢ[ℂ] H)) (π' : Λ →* (K ≃ₗᵢ[ℂ] K)) (h : Λ) (A : H →L[ℂ] K) :
    ‖conjAction π π' h A‖ = ‖A‖ := by
  have h1 (h : Λ) (A : H →L[ℂ] K) : ‖conjAction π π' h A‖ ≤ ‖A‖ :=
    (norm_unitaryOp_comp_le _ _).trans (norm_comp_unitaryOp_le _ _)
  refine le_antisymm (h1 h A) ?_
  have h2 : conjAction π π' h⁻¹ (conjAction π π' h A) = A := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  conv_lhs => rw [← h2]
  exact h1 h⁻¹ _

theorem integrable_field {T : (ℕ → Bool) → H →L[ℂ] K} (hT : IsBoundedField cantorMeasure T)
    (v : H) : Integrable (fun x ↦ T x v) cantorMeasure := by
  obtain ⟨C, hC⟩ := hT.bounded
  refine Integrable.of_bound (hT.measurable v).aestronglyMeasurable (C * ‖v‖) ?_
  filter_upwards [hC] with x hx
  exact (T x).le_of_opNorm_le hx v

theorem norm_integral_field_le {T : (ℕ → Bool) → H →L[ℂ] K} {C : ℝ}
    (hC : ∀ᵐ x ∂cantorMeasure, ‖T x‖ ≤ C) (v : H) :
    ‖∫ x, T x v ∂cantorMeasure‖ ≤ C * ‖v‖ := by
  refine (norm_integral_le_of_norm_le_const (C := C * ‖v‖) ?_).trans_eq
    (by rw [probReal_univ, mul_one])
  filter_upwards [hC] with x hx
  exact (T x).le_of_opNorm_le hx v

/-- [The integral of a bounded measurable field over the sequence space](goal), as an operator. -/
noncomputable def meanOperator {T : (ℕ → Bool) → H →L[ℂ] K} (hT : IsBoundedField cantorMeasure T) :
    H →L[ℂ] K :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ x, T x v ∂cantorMeasure
      map_add' := fun v w ↦ by
        simp only [map_add]
        exact integral_add (integrable_field hT v) (integrable_field hT w)
      map_smul' := fun c v ↦ by
        simp only [map_smul, RingHom.id_apply]
        exact integral_smul c _ }
    hT.bounded.choose fun v ↦ norm_integral_field_le hT.bounded.choose_spec v

theorem meanOperator_apply {T : (ℕ → Bool) → H →L[ℂ] K} (hT : IsBoundedField cantorMeasure T)
    (v : H) : meanOperator hT v = ∫ x, T x v ∂cantorMeasure := rfl

theorem norm_meanOperator_le {T : (ℕ → Bool) → H →L[ℂ] K} (hT : IsBoundedField cantorMeasure T)
    {C : ℝ} (hC : ∀ᵐ x ∂cantorMeasure, ‖T x‖ ≤ C) : ‖meanOperator hT‖ ≤ C := by
  obtain ⟨x, hx⟩ := hC.exists
  exact ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hx)
    (norm_integral_field_le hC)

variable [Countable Λ] [SeparableSpace H] [SeparableSpace K] [CompleteSpace K]

/-- **Rigidity**: let π and π' be unitary representations of a countable group, let c be the cocycle
given by [a mixing sequence](hyp:hg), and let [T be a bounded measurable field of
operators](hyp:hT) with [π'(c(x, y))T(x) = T(y)π(c(x, y)) for almost every x and all y eventually
equal to x](hyp:h). Then [T is almost everywhere equal to one operator, and this operator
intertwines π and π'](goal). -/
theorem exists_const_of_productCocycle {g : ℕ → Λ} {n : ℕ → ℕ} (hg : IsMixingSequence.{u, v} g n)
    (π : Λ →* (H ≃ₗᵢ[ℂ] H)) (π' : Λ →* (K ≃ₗᵢ[ℂ] K)) {T : (ℕ → Bool) → H →L[ℂ] K}
    (hT : IsBoundedField cantorMeasure T)
    (h : ∀ᵐ x ∂cantorMeasure, ∀ y, EventuallyEqual x y → ∀ v,
      π' (productCocycle g x y) (T x v) = T y (π (productCocycle g x y) v)) :
    ∃ A : H →L[ℂ] K, (∀ h v, π' h (A v) = A (π h v)) ∧ ∀ᵐ x ∂cantorMeasure, T x = A := by
  obtain ⟨C, hC⟩ := hT.bounded
  let α := conjAction π π'
  -- the field seen from the first k coordinates
  let S (k : ℕ) (x : ℕ → Bool) : H →L[ℂ] K := α (subproduct g k x)⁻¹ (T x)
  have hSC (k : ℕ) : ∀ᵐ x ∂cantorMeasure, ‖S k x‖ ≤ C := by
    filter_upwards [hC] with x hx
    exact (norm_conjAction π π' _ _).trans_le hx
  have hS (k : ℕ) : IsBoundedField cantorMeasure (S k) := by
    refine ⟨fun v ↦ ?_, C, hSC k⟩
    let _ : MeasurableSpace Λ := ⊤
    have : DiscreteMeasurableSpace Λ := ⟨fun _ ↦ trivial⟩
    have h1 : StronglyMeasurable fun x ↦ T x (π (subproduct g k x)⁻¹⁻¹ v) :=
      stronglyMeasurable_apply hT.measurable
        ((StronglyMeasurable.of_discrete (f := fun h : Λ ↦ π h⁻¹⁻¹ v)).comp_measurable
          (measurable_subproduct g k))
    exact stronglyMeasurable_apply (T := fun x ↦ unitaryOp (π' (subproduct g k x)⁻¹))
      (fun w ↦ (StronglyMeasurable.of_discrete (f := fun h : Λ ↦ π' h⁻¹ w)).comp_measurable
        (measurable_subproduct g k)) h1
  have hflip (k i : ℕ) (hi : i < k) : ∀ᵐ x ∂cantorMeasure, S k (flipAt i • x) = S k x := by
    filter_upwards [h] with x hx
    have h1 : ∀ j, k ≤ j → x j = (flipAt i • x) j := fun j hj ↦
      (flipAt_smul_of_ne (by omega) x).symm
    ext v
    change π' _ (T _ (π _ v)) = π' _ (T x (π _ v))
    have h2 := hx _ ⟨k, h1⟩ (π (subproduct g k x) v)
    rw [productCocycle_eq g h1, ← rep_mul_apply π, inv_mul_cancel_right] at h2
    rw [inv_inv, inv_inv, ← h2, ← rep_mul_apply π', inv_mul_cancel_left]
  let M (k : ℕ) : H →L[ℂ] K := meanOperator (hS k)
  -- the recursion for the mean operators
  have hM (k : ℕ) : M k = (2⁻¹ : ℂ) • (M (k + 1) + α (g k) (M (k + 1))) := by
    have h1 (w : H) (b : Bool) : ∫ x in {x | x k = b}, S (k + 1) x w ∂cantorMeasure =
        (2⁻¹ : ℂ) • M (k + 1) w := by
      have h2 := setIntegral_inter_coordinate (integrable_field (hS (k + 1)) w) k (A := Set.univ)
        (fun _ ↦ Iff.rfl) ((hflip (k + 1) k (Nat.lt_succ_self k)).mono fun x hx ↦ by rw [hx]) b
      rwa [Set.univ_inter, setIntegral_univ] at h2
    ext v
    have h3 : M k v = ∫ x, S k x v ∂cantorMeasure := rfl
    have h4 : {x : ℕ → Bool | x k = true}ᶜ = {x | x k = false} := by
      ext x
      simp
    rw [h3, ← integral_add_compl (measurableSet_coordinate k true) (integrable_field (hS k) v), h4]
    have h5 : ∫ x in {x | x k = false}, S k x v ∂cantorMeasure = (2⁻¹ : ℂ) • M (k + 1) v := by
      rw [← h1 v false]
      refine setIntegral_congr_fun (measurableSet_coordinate k false) fun x hx ↦ ?_
      have h6 : x k = false := hx
      have h7 : subproduct g (k + 1) x = subproduct g k x := by
        rw [subproduct, h6, cond_false, mul_one]
      simp only [S, h7]
    have h6 : ∫ x in {x | x k = true}, S k x v ∂cantorMeasure =
        (2⁻¹ : ℂ) • α (g k) (M (k + 1)) v := by
      have h7 : ∫ x in {x | x k = true}, S k x v ∂cantorMeasure =
          ∫ x in {x | x k = true}, unitaryOp (π' (g k)) (S (k + 1) x (π (g k)⁻¹ v))
            ∂cantorMeasure := by
        refine setIntegral_congr_fun (measurableSet_coordinate k true) fun x hx ↦ ?_
        have h8 : x k = true := hx
        have h9 : subproduct g (k + 1) x = subproduct g k x * g k := by
          rw [subproduct, h8, cond_true]
        change π' (subproduct g k x)⁻¹ (T x (π (subproduct g k x)⁻¹⁻¹ v)) =
          π' (g k) (π' (subproduct g (k + 1) x)⁻¹
            (T x (π (subproduct g (k + 1) x)⁻¹⁻¹ (π (g k)⁻¹ v))))
        rw [h9, ← rep_mul_apply π', ← rep_mul_apply π, inv_inv, inv_inv, mul_inv_rev,
          mul_inv_cancel_left, mul_inv_cancel_right]
      rw [h7, ContinuousLinearMap.integral_comp_comm _
        (integrable_field (hS (k + 1)) _).integrableOn, h1, map_smul]
      rfl
    rw [h5, h6]
    simp only [smul_apply, add_apply]
    rw [smul_add, add_comm]
  obtain ⟨A, hA, hαA⟩ := hg.2 (H →L[ℂ] K) α (norm_conjAction π π') M C
    (fun k ↦ norm_meanOperator_le (hS k) (hSC k)) hM
  refine ⟨A, fun h v ↦ ?_, ?_⟩
  · have h1 : α h A (π h v) = A (π h v) := by rw [hαA]
    rw [← h1]
    change _ = π' h (A (π h⁻¹ (π h v)))
    rw [rep_inv_apply_apply]
  -- the integrals of the field over the cylinders
  have hcyl (v : H) (k : ℕ) (a : ℕ → Bool) :
      ∫ x in initialCylinder a k, T x v ∂cantorMeasure =
        ((2⁻¹ : ℂ) ^ k) • α (subproduct g k a) (M k) v := by
    have h1 : ∫ x in initialCylinder a k, T x v ∂cantorMeasure =
        ∫ x in initialCylinder a k, unitaryOp (π' (subproduct g k a))
          (S k x (π (subproduct g k a)⁻¹ v)) ∂cantorMeasure := by
      refine setIntegral_congr_fun (measurableSet_initialCylinder a k) fun x hx ↦ ?_
      change T x v = π' (subproduct g k a) (π' (subproduct g k x)⁻¹
        (T x (π (subproduct g k x)⁻¹⁻¹ (π (subproduct g k a)⁻¹ v))))
      rw [subproduct_congr g hx, rep_apply_inv_apply, ← rep_mul_apply π, inv_mul_cancel, map_one]
      rfl
    rw [h1, ContinuousLinearMap.integral_comp_comm _ (integrable_field (hS k) _).integrableOn,
      setIntegral_initialCylinder (integrable_field (hS k) _)
        (fun i hi ↦ (hflip k i hi).mono fun x hx ↦ by rw [hx]) a, map_smul]
    rfl
  have hbound (v : H) (l k : ℕ) (hkl : k ≤ l) (a : ℕ → Bool) :
      ‖∫ x in initialCylinder a k, T x v ∂cantorMeasure - ((2⁻¹ : ℂ) ^ k) • A v‖ ≤
        (2⁻¹ : ℝ) ^ k * (‖M l - A‖ * ‖v‖) := by
    induction hkl using Nat.decreasingInduction generalizing a with
    | self =>
      have h1 : α (subproduct g l a) (M l) - A = α (subproduct g l a) (M l - A) := by
        rw [map_sub, hαA]
      rw [hcyl, ← smul_sub, ← sub_apply, h1, norm_smul, norm_pow, norm_inv,
        Complex.norm_ofNat]
      refine mul_le_mul_of_nonneg_left (((α _ (M l - A)).le_opNorm v).trans_eq ?_) (by positivity)
      rw [norm_conjAction]
    | of_succ k hk ih =>
      have h1 (b : Bool) : initialCylinder a k ∩ {x | x k = b} =
          initialCylinder (Function.update a k b) (k + 1) := by
        rw [initialCylinder_succ, Function.update_self]
        congr 1
        ext x
        refine forall₂_congr fun i hi ↦ ?_
        rw [Function.update_of_ne hi.ne]
      have h2 : initialCylinder a k \ {x | x k = true} =
          initialCylinder a k ∩ {x | x k = false} := by
        ext x
        simp
      have h3 := integral_inter_add_sdiff (s := initialCylinder a k)
        (measurableSet_coordinate k true) ((integrable_field hT v).integrableOn)
      rw [h2, h1, h1] at h3
      rw [← h3]
      have h4 : ((2⁻¹ : ℂ) ^ k) • A v =
          ((2⁻¹ : ℂ) ^ (k + 1)) • A v + ((2⁻¹ : ℂ) ^ (k + 1)) • A v := by
        rw [pow_succ]
        module
      rw [h4, add_sub_add_comm]
      refine (norm_add_le _ _).trans ((add_le_add (ih _) (ih _)).trans (le_of_eq ?_))
      ring
  have hlim (v : H) (k : ℕ) (a : ℕ → Bool) :
      ∫ x in initialCylinder a k, T x v ∂cantorMeasure = ((2⁻¹ : ℂ) ^ k) • A v := by
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    have h1 : Tendsto (fun j ↦ (2⁻¹ : ℝ) ^ k * (‖M (n j) - A‖ * ‖v‖)) atTop (𝓝 0) := by
      have h2 := ((tendsto_iff_norm_sub_tendsto_zero.mp hA).mul_const ‖v‖).const_mul
        ((2⁻¹ : ℝ) ^ k)
      rwa [zero_mul, mul_zero] at h2
    refine ge_of_tendsto h1 ?_
    filter_upwards [eventually_ge_atTop k] with j hj
    exact hbound v (n j) k (hj.trans (hg.1.id_le j)) a
  obtain ⟨d, hd⟩ := exists_dense_seq H
  have hae : ∀ᵐ x ∂cantorMeasure, ∀ i, T x (d i) = A (d i) := ae_all_iff.mpr fun i ↦
    ae_eq_const_of_setIntegral_initialCylinder (integrable_field hT (d i))
      fun a k ↦ hlim (d i) k a
  filter_upwards [hae] with x hx
  exact ContinuousLinearMap.coeFn_injective
    (hd.equalizer (T x).continuous A.continuous (funext hx))

end Rigidity

/-! ### The cocycle of a representation -/

section Representation

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Countable Λ]

/-- [The unitary cocycle x, y ↦ π(c(x, y)) of eventual equality](goal), for [a sequence in
Λ](hyp:g) and [a unitary representation of Λ](hyp:π). -/
noncomputable def repProductCocycle (g : ℕ → Λ) (π : Λ →* (H ≃ₗᵢ[ℂ] H)) :
    UnitaryCocycle EventuallyEqual cantorMeasure H where
  toFun x y := π (productCocycle g x y)
  measurable' v := by
    let _ : MeasurableSpace Λ := ⊤
    have : DiscreteMeasurableSpace Λ := ⟨fun _ ↦ trivial⟩
    exact (StronglyMeasurable.of_discrete (f := fun h : Λ ↦ π h v)).comp_measurable
      (measurable_productCocycle g)
  cocycle' := by
    refine ⟨Set.univ, MeasurableSet.univ, by rw [Set.compl_univ, measure_empty],
      fun _ _ _ ↦ Iff.rfl, fun x _ y z hxy hyz v ↦ ?_⟩
    rw [productCocycle_mul g hxy hyz, rep_mul_apply]

variable [SeparableSpace H] [CompleteSpace H] {g : ℕ → Λ} {n : ℕ → ℕ}

/-- For [a mixing sequence](hyp:hg), [the cocycle of an irreducible representation](hyp:hπ) [is
irreducible](goal). -/
theorem repProductCocycle_isIrreducible [Nontrivial H] (hg : IsMixingSequence.{u, v} g n)
    {π : Λ →* (H ≃ₗᵢ[ℂ] H)} (hπ : ∀ V : Submodule ℂ H, IsClosed (V : Set H) →
      (∀ g, ∀ v ∈ V, π g v ∈ V) → V = ⊥ ∨ V = ⊤) : (repProductCocycle g π).IsIrreducible := by
  intro T hT h
  obtain ⟨A, hA, hTA⟩ := exists_const_of_productCocycle hg π π hT h
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_commute (fun h ↦ unitaryOp (π h)) hπ (fun h ↦ ⟨h⁻¹, by
      rw [ContinuousLinearMap.star_eq_adjoint]
      refine (LinearIsometryEquiv.adjoint_eq_symm (π h)).trans ?_
      ext v
      change (π h).symm v = π h⁻¹ v
      rw [map_inv]
      rfl⟩) A fun h ↦ ContinuousLinearMap.ext fun v ↦ (hA h v).symm
  refine ⟨c, ?_⟩
  filter_upwards [hTA] with x hx v
  rw [hx, hc]
  rfl

/-- For [a mixing sequence](hyp:hg), [the cocycles of two representations are equivalent if and only
if the representations are](goal). -/
theorem repProductCocycle_equivalent_iff (hg : IsMixingSequence.{u, v} g n)
    (π π' : Λ →* (H ≃ₗᵢ[ℂ] H)) :
    (repProductCocycle g π).Equivalent (repProductCocycle g π') ↔
      ∃ U : H ≃ₗᵢ[ℂ] H, ∀ h v, U (π h v) = π' h (U v) := by
  constructor
  · rintro ⟨v, hv, h1⟩
    have hT : IsBoundedField cantorMeasure fun x ↦ unitaryOp (v x) := ⟨hv, 1, .of_forall fun x ↦
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
        rw [one_mul]
        exact ((v x).norm_map w).le⟩
    obtain ⟨A, hA, hvA⟩ := exists_const_of_productCocycle hg π π' hT h1
    obtain ⟨x, hx⟩ := hvA.exists
    refine ⟨v x, fun h w ↦ ?_⟩
    have h2 := hA h w
    rw [← hx] at h2
    exact h2.symm
  · rintro ⟨U, hU⟩
    exact ⟨fun _ ↦ U, fun _ ↦ stronglyMeasurable_const, .of_forall fun x y _ w ↦ (hU _ w).symm⟩

end Representation

end Toolkit.Foundations.Operator.UnitaryCocycles
