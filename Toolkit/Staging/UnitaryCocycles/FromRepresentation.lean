module

public import Toolkit.Staging.UnitaryCocycles.Representation
public import Toolkit.Foundations.Operator.Intertwiners
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Cocycles given by unitary representations

Let a countable group G act on a probability space X by measure-preserving Borel automorphisms,
freely almost everywhere. A unitary representation π of G gives the cocycle σ(x, gx) = π(g) of the
orbit equivalence relation. Suppose that G is the free group on two generators, that one of them
acts ergodically, and that π and π' are induced from representations of the free group of infinite
rank. Then every bounded measurable field T with T(gx)π(g) = π'(g)T(x) is constant. Hence the
cocycles are equivalent if and only if the representations are, and the cocycle of π is irreducible
if π is.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.UnitaryCocycles

open MeasureTheory TopologicalSpace Filter
open Toolkit.Foundations.Operator.MeasurableFields Toolkit.Foundations.Operator.FreeGroupInduction
open scoped ENNReal InnerProductSpace

universe u v v' w w'

section Selector

variable {G : Type w} {X : Type u} [Group G] [Countable G] [MulAction G X]

/-- [A group element that sends x to y](goal), for [two points x and y](hyp:x,y) of the same orbit.
It is the first one in a fixed enumeration of the group. -/
noncomputable def orbitSelector (G : Type w) {X : Type u} [Group G] [Countable G] [MulAction G X]
    (x y : X) : G :=
  (exists_surjective_nat G).choose (sInf {n | (exists_surjective_nat G).choose n • x = y})

theorem orbitSelector_smul {x y : X} (h : OrbitPair G x y) : orbitSelector G x y • x = y := by
  have h1 : {n | (exists_surjective_nat G).choose n • x = y}.Nonempty := by
    obtain ⟨g, hg⟩ := h
    obtain ⟨n, hn⟩ := (exists_surjective_nat G).choose_spec g
    exact ⟨n, by rw [Set.mem_ofPred_eq, hn, hg]⟩
  exact Nat.sInf_mem h1

/-- [At a point with trivial stabiliser](hyp:hx), [the selected element is the only one](goal). -/
theorem orbitSelector_eq {x : X} (hx : ∀ g : G, g • x = x → g = 1) (g : G) :
    orbitSelector G x (g • x) = g := by
  have h1 : orbitSelector G x (g • x) • x = g • x := orbitSelector_smul ⟨g, rfl⟩
  have h2 := hx (g⁻¹ * orbitSelector G x (g • x)) (by rw [mul_smul, h1, inv_smul_smul])
  exact (inv_mul_eq_one.mp h2).symm

variable [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul G X]

theorem measurable_orbitSelector :
    @Measurable _ G _ ⊤ fun p : {p : X × X // OrbitPair G p.1 p.2} ↦
      orbitSelector G p.val.1 p.val.2 := by
  classical
  let _ : MeasurableSpace G := ⊤
  let s := (exists_surjective_nat G).choose
  have hs : Function.Surjective s := (exists_surjective_nat G).choose_spec
  have h1 (p : {p : X × X // OrbitPair G p.1 p.2}) : ∃ n, s n • p.val.1 = p.val.2 := by
    obtain ⟨g, hg⟩ := p.property
    obtain ⟨n, hn⟩ := hs g
    exact ⟨n, by rw [hn, hg]⟩
  have h2 : Measurable fun p : {p : X × X // OrbitPair G p.1 p.2} ↦ Nat.find (h1 p) := by
    refine measurable_find h1 fun n ↦ ?_
    exact measurableSet_eq_fun
      ((measurable_const_smul (s n)).comp (measurable_fst.comp measurable_subtype_coe))
      (measurable_snd.comp measurable_subtype_coe)
  have h3 : (fun p : {p : X × X // OrbitPair G p.1 p.2} ↦ orbitSelector G p.val.1 p.val.2) =
      s ∘ fun p ↦ Nat.find (h1 p) := by
    ext p
    refine congrArg s ((Nat.sInf_def (h1 p)).trans ?_)
    congr!
  rw [h3]
  exact (Measurable.of_discrete (f := s)).comp h2

end Selector

section Cocycle

variable {G : Type w} {X : Type u} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstSMul G X] {μ : Measure X}
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : Type v'} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem measurableSet_free : MeasurableSet {x : X | ∀ g : G, g • x = x → g = 1} := by
  have h1 : {x : X | ∀ g : G, g • x = x → g = 1} = ⋂ g : G, {x | g • x = x → g = 1} := by
    ext x
    simp
  rw [h1]
  refine MeasurableSet.iInter fun g ↦ ?_
  by_cases hg : g = 1
  · simp [hg]
  · simp only [hg, imp_false]
    exact (measurableSet_eq_fun (measurable_const_smul g) measurable_id).compl

/-- [The cocycle σ(x, gx) = π(g)](goal) of [a unitary representation π](hyp:π), for an action that
is [free almost everywhere](hyp:hfree). -/
noncomputable def repCocycle (hfree : ∀ᵐ x ∂μ, ∀ g : G, g • x = x → g = 1)
    (π : G →* (H ≃ₗᵢ[ℂ] H)) : UnitaryCocycle (OrbitPair G) μ H where
  toFun x y := π (orbitSelector G x y)
  measurable' v := by
    let _ : MeasurableSpace G := ⊤
    exact (StronglyMeasurable.of_discrete (f := fun g : G ↦ π g v)).comp_measurable
      measurable_orbitSelector
  cocycle' := by
    refine ⟨{x | ∀ g : G, g • x = x → g = 1}, measurableSet_free, ae_iff.mp hfree, ?_, ?_⟩
    · have h1 (x : X) (h : G) (hx : ∀ g : G, g • x = x → g = 1) (g : G) (hg : g • h • x = h • x) :
          g = 1 := by
        have h2 := hx (h⁻¹ * g * h) (by rw [mul_smul, mul_smul, hg, inv_smul_smul])
        have h3 : g * h = h := by rwa [mul_assoc, inv_mul_eq_one, eq_comm] at h2
        exact mul_eq_right.mp h3
      rintro x _ ⟨h, rfl⟩
      refine ⟨h1 x h, fun hx ↦ ?_⟩
      have h2 := h1 (h • x) h⁻¹ hx
      rwa [inv_smul_smul] at h2
    · rintro x hx _ _ ⟨g, rfl⟩ ⟨h, rfl⟩ v
      have hx' : ∀ k : G, k • g • x = g • x → k = 1 := fun k hk ↦ by
        have h2 := hx (g⁻¹ * k * g) (by rw [mul_smul, mul_smul, hk, inv_smul_smul])
        have h3 : k * g = g := by rwa [mul_assoc, inv_mul_eq_one, eq_comm] at h2
        exact mul_eq_right.mp h3
      rw [← mul_smul, orbitSelector_eq hx, orbitSelector_eq hx, mul_smul, orbitSelector_eq hx',
        rep_mul_apply]

theorem repCocycle_apply (hfree : ∀ᵐ x ∂μ, ∀ g : G, g • x = x → g = 1)
    (π : G →* (H ≃ₗᵢ[ℂ] H)) {x : X} (hx : ∀ g : G, g • x = x → g = 1) (g : G) :
    (repCocycle hfree π).toFun x (g • x) = π g :=
  congrArg π (orbitSelector_eq hx g)

/-- [Rigidity of a pair of representations](goal) for an action: every bounded measurable field T
with T(gx)π(g) = π'(g)T(x) almost everywhere is constant almost everywhere. -/
def IsRigidPair (μ : Measure X) (π : G →* (H ≃ₗᵢ[ℂ] H)) (π' : G →* (K ≃ₗᵢ[ℂ] K)) : Prop :=
  ∀ T : X → H →L[ℂ] K, IsBoundedField μ T →
    (∀ g, ∀ᵐ x ∂μ, ∀ v, π' g (T x v) = T (g • x) (π g v)) → ∃ T₀, ∀ᵐ x ∂μ, T x = T₀

omit [Countable G] [StandardBorelSpace X] [MeasurableConstSMul G X] in
/-- [Rigidity](hyp:h) [passes to unitarily equivalent representations](goal), for [unitary
intertwiners](hyp:hW,hW'). -/
theorem IsRigidPair.conj {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    {K₁ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] {π : G →* (H ≃ₗᵢ[ℂ] H)}
    {π' : G →* (K ≃ₗᵢ[ℂ] K)} (h : IsRigidPair μ π π') (W : H ≃ₗᵢ[ℂ] H₁) (W' : K ≃ₗᵢ[ℂ] K₁)
    {π₁ : G →* (H₁ ≃ₗᵢ[ℂ] H₁)} {π₁' : G →* (K₁ ≃ₗᵢ[ℂ] K₁)}
    (hW : ∀ g v, π₁ g (W v) = W (π g v)) (hW' : ∀ g v, π₁' g (W' v) = W' (π' g v)) :
    IsRigidPair μ π₁ π₁' := by
  intro T hT h1
  let A : H →L[ℂ] H₁ := W.toContinuousLinearEquiv.toContinuousLinearMap
  let B : K₁ →L[ℂ] K := W'.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hA (v : H) : A v = W v := rfl
  have hB (v : K₁) : B v = W'.symm v := rfl
  obtain ⟨C, hC⟩ := hT.bounded
  obtain ⟨T₀, hT₀⟩ := h (fun x ↦ B.comp ((T x).comp A))
    ⟨fun v ↦ B.continuous.comp_stronglyMeasurable (hT.measurable (A v)), ‖B‖ * (C * ‖A‖), by
      filter_upwards [hC] with x hx
      refine (B.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact ((T x).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))⟩
    fun g ↦ by
      filter_upwards [h1 g] with x hx v
      change π' g (B (T x (A v))) = B (T (g • x) (A (π g v)))
      rw [hA, hA, ← hW, ← hx, hB, hB, LinearIsometryEquiv.eq_symm_apply, ← hW',
        LinearIsometryEquiv.apply_symm_apply]
  refine ⟨W'.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T₀.comp W.symm.toContinuousLinearEquiv.toContinuousLinearMap), ?_⟩
  filter_upwards [hT₀] with x hx
  ext v
  change T x v = W' (T₀ (W.symm v))
  rw [← hx]
  change T x v = W' (W'.symm (T x (W (W.symm v))))
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

variable [SMulInvariantMeasure G X μ] [NeZero μ]

/-- For [a rigid pair](hyp:h), [the cocycle of an irreducible representation](hyp:hπ) [is
irreducible](goal). -/
theorem repCocycle_isIrreducible [CompleteSpace H] [Nontrivial H]
    (hfree : ∀ᵐ x ∂μ, ∀ g : G, g • x = x → g = 1) {π : G →* (H ≃ₗᵢ[ℂ] H)}
    (h : IsRigidPair μ π π) (hπ : ∀ V : Submodule ℂ H, IsClosed (V : Set H) →
      (∀ g, ∀ v ∈ V, π g v ∈ V) → V = ⊥ ∨ V = ⊤) : (repCocycle hfree π).IsIrreducible := by
  intro T hT hT1
  have h1 (g : G) : ∀ᵐ x ∂μ, ∀ v, π g (T x v) = T (g • x) (π g v) := by
    filter_upwards [hT1, hfree] with x h2 h3 v
    have h4 := h2 (g • x) ⟨g, rfl⟩ v
    rwa [repCocycle_apply hfree π h3] at h4
  obtain ⟨T₀, hT₀⟩ := h T hT h1
  have h2 (g : G) (v : H) : π g (T₀ v) = T₀ (π g v) := by
    obtain ⟨x, hx1, hx2, hx3⟩ := ((h1 g).and (hT₀.and (ae_smul hT₀ g))).exists
    rw [← hx2, hx1, hx3, hx2]
  let ρ (g : G) : H →L[ℂ] H := (π g).toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_commute ρ hπ (fun g ↦ ⟨g⁻¹, by
      rw [ContinuousLinearMap.star_eq_adjoint]
      refine (LinearIsometryEquiv.adjoint_eq_symm (π g)).trans ?_
      ext v
      change (π g).symm v = π g⁻¹ v
      rw [map_inv]
      rfl⟩) T₀ fun g ↦ ContinuousLinearMap.ext fun v ↦ (h2 g v).symm
  refine ⟨c, ?_⟩
  filter_upwards [hT₀] with x hx v
  rw [hx, hc]
  rfl

/-- For [a rigid pair](hyp:h), [the cocycles are equivalent if and only if the representations
are](goal). -/
theorem repCocycle_equivalent_iff (hfree : ∀ᵐ x ∂μ, ∀ g : G, g • x = x → g = 1)
    {π π' : G →* (H ≃ₗᵢ[ℂ] H)} (h : IsRigidPair μ π π') :
    (repCocycle hfree π).Equivalent (repCocycle hfree π') ↔
      ∃ U : H ≃ₗᵢ[ℂ] H, ∀ g v, U (π g v) = π' g (U v) := by
  constructor
  · rintro ⟨v, hv, h1⟩
    let T (x : X) : H →L[ℂ] H := (v x).toContinuousLinearEquiv.toContinuousLinearMap
    have hT : IsBoundedField μ T := ⟨hv, 1, .of_forall fun x ↦
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
        rw [one_mul]
        exact ((v x).norm_map w).le⟩
    have h2 (g : G) : ∀ᵐ x ∂μ, ∀ w, π' g (T x w) = T (g • x) (π g w) := by
      filter_upwards [h1, hfree] with x h3 h4 w
      have h5 := h3 (g • x) ⟨g, rfl⟩ w
      rwa [repCocycle_apply hfree π h4, repCocycle_apply hfree π' h4] at h5
    obtain ⟨T₀, hT₀⟩ := h T hT h2
    obtain ⟨x, hx, hx1⟩ := (hT₀.and (ae_all_iff.mpr fun g ↦ (h2 g).and (ae_smul hT₀ g))).exists
    refine ⟨v x, fun g w ↦ ?_⟩
    have h3 := (hx1 g).1 w
    rw [(hx1 g).2, ← hx] at h3
    exact h3.symm
  · rintro ⟨U, hU⟩
    exact ⟨fun _ ↦ U, fun _ ↦ stronglyMeasurable_const,
      .of_forall fun x y _ w ↦ (hU _ w).symm⟩

end Cocycle

/-! ### Rigidity of the induced representations -/

section Rigidity

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [SeparableSpace H]
  {K : Type v'} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- **Rigidity**: let [a and b be measure-preserving maps](hyp:ha,hb), with [b ergodic](hyp:hb). [A
bounded measurable field of operators from ℓ²(ℤ, H) to ℓ²(ℤ, K)](hyp:hT) that is [equivariant for
the shifts along a](hyp:h1) and [for the diagonal operators along b](hyp:h2) [is constant almost
everywhere](goal). -/
theorem ae_const_of_equivariant {a b : X → X} (ha : MeasurePreserving a μ μ) (hb : Ergodic b μ)
    {u : ℕ → H ≃ₗᵢ[ℂ] H} {u' : ℕ → K ≃ₗᵢ[ℂ] K}
    {T : X → lp (fun _ : ℤ ↦ H) 2 →L[ℂ] lp (fun _ : ℤ ↦ K) 2} (hT : IsBoundedField μ T)
    (h1 : ∀ᵐ x ∂μ, ∀ f, shift K (T x f) = T (a x) (shift H f))
    (h2 : ∀ᵐ x ∂μ, ∀ f, diagonal u' (T x f) = T (b x) (diagonal u f)) :
    ∃ T₀, ∀ᵐ x ∂μ, T x = T₀ := by
  have hm (n m : ℤ) (y : H) : StronglyMeasurable fun x ↦ T x (lp.single 2 n y) m :=
    (lp.evalCLM ℂ (fun _ : ℤ ↦ K) 2 m).continuous.comp_stronglyMeasurable (hT.measurable _)
  -- the entries at negative places are constant
  have h3 (n m : ℤ) (hn : n < 0) (hm0 : m < 0) (y : H) :
      ∃ c, ∀ᵐ x ∂μ, T x (lp.single 2 n y) m = c := by
    refine hb.ae_eq_const_of_ae_eq_comp_ae (hm n m y).aestronglyMeasurable ?_
    filter_upwards [h2] with x hx
    have h4 := congrArg (fun f : lp (fun _ : ℤ ↦ K) 2 ↦ f m) (hx (lp.single 2 n y))
    simp only [diagonal_single, diagonal_apply] at h4
    rw [diagonalEntry_of_neg _ hm0, diagonalEntry_of_neg _ hn] at h4
    exact h4.symm
  -- hence all entries are constant
  have h4 (k : ℕ) (n m : ℤ) (hn : n < k) (hm0 : m < k) (y : H) :
      ∃ c, ∀ᵐ x ∂μ, T x (lp.single 2 n y) m = c := by
    induction k generalizing n m with
    | zero => exact h3 n m (by simpa using hn) (by simpa using hm0) y
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih (n - 1) (m - 1) (by push_cast at hn; omega) (by push_cast at hm0; omega)
      refine ⟨c, ?_⟩
      have h5 : ∀ᵐ x ∂μ, T (a x) (lp.single 2 n y) m = c := by
        filter_upwards [hc, h1] with x hx hx1
        have h6 := congrArg (fun f : lp (fun _ : ℤ ↦ K) 2 ↦ f m) (hx1 (lp.single 2 (n - 1) y))
        simp only [shift_single, shift_apply, sub_add_cancel] at h6
        rw [← h6, hx]
      have h7 : MeasurableSet {x | T x (lp.single 2 n y) m = c} :=
        (hm n m y).measurableSet_eq_fun stronglyMeasurable_const
      rw [ae_iff] at h5 ⊢
      exact (ha.measure_preimage h7.compl.nullMeasurableSet).symm.trans h5
  have h5 (n m : ℤ) (y : H) : ∃ c, ∀ᵐ x ∂μ, T x (lp.single 2 n y) m = c :=
    h4 (n.toNat + m.toNat + 1) n m (by omega) (by omega) y
  obtain ⟨d, hd⟩ := exists_dense_seq H
  choose c hc using h5
  have h6 : ∀ᵐ x ∂μ, ∀ n m : ℤ, ∀ i, T x (lp.single 2 n (d i)) m = c n m (d i) :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun i ↦ hc n m (d i)
  obtain ⟨x₀, hx₀⟩ := h6.exists
  refine ⟨T x₀, ?_⟩
  filter_upwards [h6] with x hx
  refine lp.ext_continuousLinearMap (by norm_num) fun n ↦ ?_
  refine ContinuousLinearMap.coeFn_injective (hd.equalizer (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) (funext fun i ↦ lp.ext (funext fun m ↦ ?_)))
  exact (hx n m i).trans (hx₀ n m i).symm

/-- **Rigidity of the induced representations** of the free group on two generators, for an action
of [a group that maps to the free group](hyp:e), in which [an element over the generator `false`
acts ergodically](hyp:hbe,hb) and [some element lies over the generator `true`](hyp:hae). -/
theorem isRigidPair_inducedRep {G : Type w} [Group G] [MulAction G X] [MeasurableConstSMul G X]
    [SMulInvariantMeasure G X μ] (e : G →* FreeGroup Bool) {a b : G}
    (hae : e a = FreeGroup.of true) (hbe : e b = FreeGroup.of false)
    (hb : Ergodic (fun x : X ↦ b • x) μ) (ρ : FreeGroup ℕ →* (H ≃ₗᵢ[ℂ] H))
    (ρ' : FreeGroup ℕ →* (K ≃ₗᵢ[ℂ] K)) :
    IsRigidPair μ ((inducedRep ρ).comp e) ((inducedRep ρ').comp e) := by
  intro T hT h
  refine ae_const_of_equivariant (u := fun k ↦ ρ (FreeGroup.of k))
    (u' := fun k ↦ ρ' (FreeGroup.of k)) (measurePreserving_smul a μ) hb hT ?_ ?_
  · filter_upwards [h a] with x hx f
    have h1 := hx f
    rwa [MonoidHom.comp_apply, MonoidHom.comp_apply, hae, inducedRep_true, inducedRep_true] at h1
  · filter_upwards [h b] with x hx f
    have h1 := hx f
    rwa [MonoidHom.comp_apply, MonoidHom.comp_apply, hbe, inducedRep_false, inducedRep_false] at h1

end Rigidity

end Toolkit.Foundations.Operator.UnitaryCocycles
