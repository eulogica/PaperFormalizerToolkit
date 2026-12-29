module

public import Toolkit.Staging.UnitaryCocycles.Basic
public import Toolkit.Staging.FreeGroupInduction.InducedRepresentation
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Group.Action

/-!
# The unitary representation given by a cocycle

Let a countable group G act on a probability space X by measure-preserving Borel automorphisms, and
let N be a group of Borel functions from X to {1, −1} that is invariant under G and separates the
Borel structure. A unitary cocycle σ of the orbit equivalence relation gives a unitary
representation of the semidirect product of N and G on L²(X, H): a function n acts by
multiplication, and g sends f to the function x ↦ σ(g⁻¹x, x)f(g⁻¹x).
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.UnitaryCocycles

open MeasureTheory TopologicalSpace Filter
open Toolkit.Foundations.Operator.MeasurableFields Toolkit.Foundations.Operator.FreeGroupInduction
open scoped ENNReal InnerProductSpace

universe u v w w'

/-- [The orbit equivalence relation](goal) of an action of [a group G](hyp:G). -/
def OrbitPair (G : Type w) {X : Type u} [SMul G X] (x y : X) : Prop := ∃ g : G, g • x = y

/-- [A sign system](goal) for an action of a group G on X: a group N of functions from X to {1, −1},
on which G acts by automorphisms with (gn)(x) = n(g⁻¹x). The sets on which the functions are 1 form
a π-system that generates the σ-algebra. -/
structure SignSystem (G : Type w) (X : Type u) (N : Type w') [Group G] [mX : MeasurableSpace X]
    [MulAction G X] [Group N] where
  /-- The function given by an element of N. -/
  sign : N →* (X → ℤˣ)
  /-- The action of G on N. -/
  act : G →* MulAut N
  sign_act : ∀ g n x, sign (act g n) x = sign n (g⁻¹ • x)
  isPiSystem : ∀ n m, ∃ k, {x | sign k x = 1} = {x | sign n x = 1} ∩ {x | sign m x = 1}
  generateFrom_eq : mX = MeasurableSpace.generateFrom (Set.range fun n ↦ {x | sign n x = 1})

variable {G : Type w} {X : Type u} {N : Type w'} [Group G] [mX : MeasurableSpace X] [MulAction G X]
  [Group N]

/-- [The sign as a complex number](goal). -/
def SignSystem.scalar (S : SignSystem G X N) (n : N) (x : X) : ℂ := ((S.sign n x : ℤ) : ℂ)

theorem SignSystem.measurableSet (S : SignSystem G X N) (n : N) :
    MeasurableSet {x | S.sign n x = 1} :=
  le_of_eq S.generateFrom_eq.symm _ (MeasurableSpace.measurableSet_generateFrom ⟨n, rfl⟩)

theorem SignSystem.scalar_eq (S : SignSystem G X N) (n : N) (x : X) :
    S.scalar n x = 1 ∧ S.sign n x = 1 ∨ S.scalar n x = -1 ∧ S.sign n x ≠ 1 := by
  rcases Int.units_eq_one_or (S.sign n x) with h | h
  · left
    exact ⟨by simp [scalar, h], h⟩
  · right
    exact ⟨by simp [scalar, h], by rw [h]; decide⟩

theorem SignSystem.norm_scalar (S : SignSystem G X N) (n : N) (x : X) : ‖S.scalar n x‖ = 1 := by
  rcases S.scalar_eq n x with h | h
  · rw [h.1, norm_one]
  · rw [h.1, norm_neg, norm_one]

theorem SignSystem.stronglyMeasurable_scalar (S : SignSystem G X N) (n : N) :
    StronglyMeasurable (S.scalar n) := by
  classical
  have h1 : S.scalar n = {x | S.sign n x = 1}.piecewise (fun _ ↦ 1) fun _ ↦ -1 := by
    ext x
    rcases S.scalar_eq n x with h | h
    · exact h.1.trans
        (Set.piecewise_eq_of_mem {x | S.sign n x = 1} (fun _ ↦ (1 : ℂ)) (fun _ ↦ -1) h.2).symm
    · exact h.1.trans
        (Set.piecewise_eq_of_notMem {x | S.sign n x = 1} (fun _ ↦ (1 : ℂ)) (fun _ ↦ -1) h.2).symm
  rw [h1]
  exact stronglyMeasurable_const.piecewise (S.measurableSet n) stronglyMeasurable_const

variable {μ : Measure X} {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

section Field

/-- [The field x ↦ n(x)σ(g⁻¹x, x)](goal) for [a cocycle σ](hyp:σ), [a function n](hyp:n) and [a
group element g](hyp:g). -/
noncomputable def cocycleField (S : SignSystem G X N) (σ : UnitaryCocycle (OrbitPair G) μ H)
    (n : N) (g : G) (x : X) : H →L[ℂ] H :=
  S.scalar n x • (σ.toFun (g⁻¹ • x) x).toContinuousLinearEquiv.toContinuousLinearMap

theorem cocycleField_apply (S : SignSystem G X N) (σ : UnitaryCocycle (OrbitPair G) μ H) (n : N)
    (g : G) (x : X) (v : H) :
    cocycleField S σ n g x v = S.scalar n x • σ.toFun (g⁻¹ • x) x v := rfl

theorem norm_cocycleField_apply (S : SignSystem G X N) (σ : UnitaryCocycle (OrbitPair G) μ H)
    (n : N) (g : G) (x : X) (v : H) : ‖cocycleField S σ n g x v‖ = ‖v‖ := by
  rw [cocycleField_apply, norm_smul, S.norm_scalar, one_mul, LinearIsometryEquiv.norm_map]

theorem isBoundedField_cocycleField [MeasurableConstSMul G X] (S : SignSystem G X N)
    (σ : UnitaryCocycle (OrbitPair G) μ H) (n : N) (g : G) :
    IsBoundedField μ (cocycleField S σ n g) := by
  refine ⟨fun v ↦ ?_, 1, .of_forall fun x ↦ ?_⟩
  · have h1 : Measurable fun x : X ↦
        (⟨(g⁻¹ • x, x), g, smul_inv_smul g x⟩ : {p : X × X // OrbitPair G p.1 p.2}) :=
      ((measurable_const_smul g⁻¹).prodMk measurable_id).subtype_mk
    exact (S.stronglyMeasurable_scalar n).smul ((σ.measurable' v).comp_measurable h1)
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [norm_cocycleField_apply, one_mul]

end Field

variable [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ] [SeparableSpace H]

/-- [The operator of the pair (n, g)](goal) on L²(X, H), which sends f to the function
x ↦ n(x)σ(g⁻¹x, x)f(g⁻¹x), for [a cocycle σ](hyp:σ). -/
noncomputable def cocycleOperator (S : SignSystem G X N) (σ : UnitaryCocycle (OrbitPair G) μ H)
    (n : N) (g : G) : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  (fieldOperator (isBoundedField_cocycleField S σ n g)).comp
    (Lp.compMeasurePreservingₗᵢ ℂ (g⁻¹ • ·)
      (measurePreserving_smul g⁻¹ μ)).toContinuousLinearMap

theorem coeFn_cocycleOperator (S : SignSystem G X N) (σ : UnitaryCocycle (OrbitPair G) μ H)
    (n : N) (g : G) (f : Lp H 2 μ) : cocycleOperator S σ n g f =ᵐ[μ] fun x ↦
      S.scalar n x • σ.toFun (g⁻¹ • x) x (f (g⁻¹ • x)) := by
  filter_upwards [coeFn_fieldOperator (isBoundedField_cocycleField S σ n g)
      (Lp.compMeasurePreserving (g⁻¹ • ·) (measurePreserving_smul g⁻¹ μ) f),
    Lp.coeFn_compMeasurePreserving f (measurePreserving_smul g⁻¹ μ)] with x h1 h2
  refine h1.trans ?_
  rw [h2]
  rfl

theorem norm_cocycleOperator (S : SignSystem G X N) (σ : UnitaryCocycle (OrbitPair G) μ H)
    (n : N) (g : G) (f : Lp H 2 μ) : ‖cocycleOperator S σ n g f‖ = ‖f‖ := by
  refine (norm_fieldOperator_of_isometry (isBoundedField_cocycleField S σ n g)
    (.of_forall fun x v ↦ norm_cocycleField_apply S σ n g x v) _).trans ?_
  exact LinearIsometry.norm_map _ f

omit [SeparableSpace H] in
/-- [A property that holds almost everywhere](hyp:h) [holds almost everywhere at gx](goal). -/
theorem ae_smul {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) (g : G) : ∀ᵐ x ∂μ, p (g • x) :=
  (measurePreserving_smul g μ).quasiMeasurePreserving.ae h

omit [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]
  [SeparableSpace H] in
/-- [A cocycle is trivial on the diagonal](goal), almost everywhere. -/
theorem ae_cocycle_self (σ : UnitaryCocycle (OrbitPair G) μ H) :
    ∀ᵐ x ∂μ, ∀ v, σ.toFun x x v = v := by
  obtain ⟨C, -, hC, -, h⟩ := σ.cocycle'
  filter_upwards [compl_mem_ae_iff.mpr hC] with x hx v
  rw [compl_compl] at hx
  exact (σ.toFun x x).injective (h x hx x x ⟨1, one_smul G x⟩ ⟨1, one_smul G x⟩ v).symm

theorem cocycleOperator_one (S : SignSystem G X N) (σ : UnitaryCocycle (OrbitPair G) μ H)
    (f : Lp H 2 μ) : cocycleOperator S σ 1 1 f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_cocycleOperator S σ 1 1 f, ae_cocycle_self σ] with x h1 h2
  rw [h1, inv_one, one_smul, h2]
  simp [SignSystem.scalar]

/-- [The operators are multiplicative on the semidirect product](goal). -/
theorem cocycleOperator_mul (S : SignSystem G X N) (σ : UnitaryCocycle (OrbitPair G) μ H)
    (n m : N) (g h : G) (f : Lp H 2 μ) : cocycleOperator S σ (n * S.act g m) (g * h) f =
      cocycleOperator S σ n g (cocycleOperator S σ m h f) := by
  obtain ⟨C, -, hC, hCE, hC1⟩ := σ.cocycle'
  have hC2 : ∀ᵐ x ∂μ, x ∈ C := by
    filter_upwards [compl_mem_ae_iff.mpr hC] with x hx
    rwa [compl_compl] at hx
  refine Lp.ext ?_
  filter_upwards [coeFn_cocycleOperator S σ (n * S.act g m) (g * h) f,
    coeFn_cocycleOperator S σ n g (cocycleOperator S σ m h f),
    ae_smul (coeFn_cocycleOperator S σ m h f) g⁻¹, ae_smul hC2 (g * h)⁻¹] with x h1 h2 h3 h4
  rw [h1, h2, h3, map_smul, smul_smul]
  have h5 : (g * h)⁻¹ • x = h⁻¹ • g⁻¹ • x := by rw [mul_inv_rev, mul_smul]
  have h6 : S.scalar (n * S.act g m) x = S.scalar n x * S.scalar m (g⁻¹ • x) := by
    simp only [SignSystem.scalar, map_mul, Pi.mul_apply, S.sign_act]
    push_cast
    rfl
  rw [h6, hC1 _ h4 (g⁻¹ • x) x ⟨h, by rw [h5, smul_inv_smul]⟩ ⟨g, smul_inv_smul g x⟩, h5]

/-- [The unitary representation of the semidirect product of N and G on L²(X, H)](goal) given by [a
cocycle σ](hyp:σ). -/
noncomputable def cocycleRep (S : SignSystem G X N) (σ : UnitaryCocycle (OrbitPair G) μ H) :
    N ⋊[S.act] G →* (Lp H 2 μ ≃ₗᵢ[ℂ] Lp H 2 μ) where
  toFun k := LinearIsometryEquiv.ofSurjective
    ⟨(cocycleOperator S σ k.left k.right).toLinearMap, norm_cocycleOperator S σ k.left k.right⟩
    fun f ↦ ⟨cocycleOperator S σ k⁻¹.left k⁻¹.right f, by
      have h1 := cocycleOperator_mul S σ k.left k⁻¹.left k.right k⁻¹.right f
      have h2 : k.left * S.act k.right k⁻¹.left = 1 :=
        congrArg SemidirectProduct.left (mul_inv_cancel k)
      have h3 : k.right * k⁻¹.right = 1 := congrArg SemidirectProduct.right (mul_inv_cancel k)
      rw [h2, h3, cocycleOperator_one] at h1
      exact h1.symm⟩
  map_one' := by
    ext1 f
    exact cocycleOperator_one S σ f
  map_mul' k l := by
    ext1 f
    exact cocycleOperator_mul S σ k.left l.left k.right l.right f

theorem cocycleRep_apply (S : SignSystem G X N) (σ : UnitaryCocycle (OrbitPair G) μ H)
    (k : N ⋊[S.act] G) (f : Lp H 2 μ) :
    cocycleRep S σ k f = cocycleOperator S σ k.left k.right f := rfl

end Toolkit.Foundations.Operator.UnitaryCocycles
