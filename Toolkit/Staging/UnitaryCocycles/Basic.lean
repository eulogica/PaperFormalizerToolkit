module

public import Toolkit.Staging.MeasurableFields.Generators

/-!
# Unitary cocycles of a measured equivalence relation

Let E be an equivalence relation with countable classes on a probability space (X, μ), and let H be
a separable Hilbert space. A unitary cocycle is a Borel map σ from E to the unitary group of H with
σ(x, z) = σ(y, z)σ(x, y) for all equivalent x, y, z in a conull invariant Borel set. Two cocycles
are identified if they agree at almost all pairs, that is, if for almost every x they agree at
(x, y) for all y equivalent to x. A cocycle σ is irreducible if every bounded measurable field T
with σ(x, y)T(x) = T(y)σ(x, y) almost everywhere is a constant scalar. Two cocycles σ and τ are
equivalent if τ(x, y) = v(y)σ(x, y)v(x)* almost everywhere, for a Borel map v from X to the unitary
group of H.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.UnitaryCocycles

open MeasureTheory TopologicalSpace Filter
open Toolkit.Foundations.Operator.MeasurableFields
open scoped ENNReal InnerProductSpace

universe u v

variable {X : Type u} [MeasurableSpace X]

/-- [A unitary cocycle](goal) of [a relation E](hyp:E) on [a measure space](hyp:μ) with values in
the unitary group of [a Hilbert space H](hyp:H). The map is Borel for the strong operator topology,
and the cocycle identity holds on a conull invariant Borel set. -/
structure UnitaryCocycle (E : X → X → Prop) (μ : Measure X) (H : Type v) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] where
  /-- The unitary operator σ(x, y). -/
  toFun : X → X → (H ≃ₗᵢ[ℂ] H)
  measurable' : ∀ v, StronglyMeasurable fun p : {p : X × X // E p.1 p.2} ↦ toFun p.1.1 p.1.2 v
  cocycle' : ∃ C : Set X, MeasurableSet C ∧ μ Cᶜ = 0 ∧ (∀ x y, E x y → (x ∈ C ↔ y ∈ C)) ∧
    ∀ x ∈ C, ∀ y z, E x y → E y z → ∀ v, toFun x z v = toFun y z (toFun x y v)

variable {E : X → X → Prop} {μ : Measure X} {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- [The inverses of a measurable field of unitary operators](hyp:hv) [form a measurable
field](goal). -/
theorem stronglyMeasurable_symm [CompleteSpace H] [SeparableSpace H] {v : X → H ≃ₗᵢ[ℂ] H}
    (hv : ∀ w, StronglyMeasurable fun x ↦ v x w) (w : H) :
    StronglyMeasurable fun x ↦ (v x).symm w := by
  have h1 := stronglyMeasurable_adjoint
    (T := fun x ↦ (v x).toContinuousLinearEquiv.toContinuousLinearMap) hv w
  have h2 : (fun x ↦ (v x).symm w) = fun x ↦ ContinuousLinearMap.adjoint
      ((v x).toContinuousLinearEquiv.toContinuousLinearMap : H →L[ℂ] H) w := by
    funext x
    exact congrArg (fun A : H →L[ℂ] H ↦ A w) (LinearIsometryEquiv.adjoint_eq_symm (v x)).symm
  rw [h2]
  exact h1

namespace UnitaryCocycle

/-- [Agreement almost everywhere](goal) of two cocycles: for almost every x, the cocycles agree at
(x, y) for all y equivalent to x. -/
def AEEqual (σ τ : UnitaryCocycle E μ H) : Prop :=
  ∀ᵐ x ∂μ, ∀ y, E x y → σ.toFun x y = τ.toFun x y

/-- [The irreducibility of a cocycle](goal): every essentially bounded Borel field T of operators
with σ(x, y)T(x) = T(y)σ(x, y) almost everywhere is almost everywhere equal to a constant
scalar. -/
def IsIrreducible (σ : UnitaryCocycle E μ H) : Prop :=
  ∀ T : X → H →L[ℂ] H, IsBoundedField μ T →
    (∀ᵐ x ∂μ, ∀ y, E x y → ∀ v, σ.toFun x y (T x v) = T y (σ.toFun x y v)) →
      ∃ c : ℂ, ∀ᵐ x ∂μ, ∀ v, T x v = c • v

/-- [The equivalence of two cocycles](goal): there is a Borel map v from X to the unitary group of H
with τ(x, y)v(x) = v(y)σ(x, y) almost everywhere. -/
def Equivalent (σ τ : UnitaryCocycle E μ H) : Prop :=
  ∃ v : X → (H ≃ₗᵢ[ℂ] H), (∀ w, StronglyMeasurable fun x ↦ v x w) ∧
    ∀ᵐ x ∂μ, ∀ y, E x y → ∀ w, τ.toFun x y (v x w) = v y (σ.toFun x y w)

theorem AEEqual.symm {σ τ : UnitaryCocycle E μ H} (h : σ.AEEqual τ) : τ.AEEqual σ := by
  filter_upwards [h] with x hx y hy using (hx y hy).symm

/-- [Irreducibility depends only on the class of a cocycle](goal). -/
theorem AEEqual.isIrreducible {σ τ : UnitaryCocycle E μ H} (h : σ.AEEqual τ)
    (hσ : σ.IsIrreducible) : τ.IsIrreducible := by
  refine fun T hT hτ ↦ hσ T hT ?_
  filter_upwards [h, hτ] with x h1 h2 y hy v
  rw [h1 y hy, h2 y hy]

/-- [Equivalence depends only on the classes of the cocycles](goal). -/
theorem AEEqual.equivalent {σ σ' τ τ' : UnitaryCocycle E μ H} (h : σ.AEEqual σ')
    (h' : τ.AEEqual τ') (hστ : σ.Equivalent τ) : σ'.Equivalent τ' := by
  obtain ⟨v, hv, h1⟩ := hστ
  refine ⟨v, hv, ?_⟩
  filter_upwards [h, h', h1] with x h2 h3 h4 y hy w
  rw [← h2 y hy, ← h3 y hy, h4 y hy]

/-- [The equivalence of cocycles is an equivalence relation](goal). -/
theorem equivalent_equivalence [CompleteSpace H] [SeparableSpace H] :
    Equivalence (Equivalent (E := E) (μ := μ) (H := H)) := by
  refine ⟨fun σ ↦ ⟨fun _ ↦ LinearIsometryEquiv.refl ℂ H, fun _ ↦ stronglyMeasurable_const,
    .of_forall fun _ _ _ _ ↦ rfl⟩, ?_, ?_⟩
  · rintro σ τ ⟨v, hv, h⟩
    refine ⟨fun x ↦ (v x).symm, stronglyMeasurable_symm hv, ?_⟩
    filter_upwards [h] with x hx y hy w
    rw [LinearIsometryEquiv.eq_symm_apply, ← hx y hy, LinearIsometryEquiv.apply_symm_apply]
  · rintro ρ σ τ ⟨v, hv, h⟩ ⟨v', hv', h'⟩
    refine ⟨fun x ↦ (v x).trans (v' x), fun w ↦ stronglyMeasurable_apply
      (T := fun x ↦ (v' x).toContinuousLinearEquiv.toContinuousLinearMap) hv' (hv w), ?_⟩
    filter_upwards [h, h'] with x h1 h2 y hy w
    change τ.toFun x y (v' x (v x w)) = v' y (v y (ρ.toFun x y w))
    rw [h2 y hy, h1 y hy]

end UnitaryCocycle

variable (E μ H) in
/-- [The identification of the irreducible cocycles that agree almost everywhere](goal). -/
def cocycleSetoid : Setoid {σ : UnitaryCocycle E μ H // σ.IsIrreducible} where
  r σ τ := σ.val.AEEqual τ.val
  iseqv := ⟨fun _ ↦ .of_forall fun _ _ _ ↦ rfl, fun h ↦ h.symm, fun h h' ↦ by
    filter_upwards [h, h'] with x h1 h2 y hy
    rw [h1 y hy, h2 y hy]⟩

variable (E μ H) in
/-- [The space of the irreducible unitary cocycles](goal), up to equality almost everywhere. -/
def IrreducibleCocycle : Type (max u v) := Quotient (cocycleSetoid E μ H)

namespace IrreducibleCocycle

/-- [The class](goal) of [an irreducible cocycle](hyp:σ,hσ). -/
def mk (σ : UnitaryCocycle E μ H) (hσ : σ.IsIrreducible) : IrreducibleCocycle E μ H :=
  Quotient.mk (cocycleSetoid E μ H) ⟨σ, hσ⟩

/-- [A cocycle in the given class](goal). -/
noncomputable def rep (q : IrreducibleCocycle E μ H) : UnitaryCocycle E μ H :=
  (Quotient.out (s := cocycleSetoid E μ H) q).val

theorem rep_isIrreducible (q : IrreducibleCocycle E μ H) : q.rep.IsIrreducible :=
  (Quotient.out (s := cocycleSetoid E μ H) q).property

theorem rep_mk (σ : UnitaryCocycle E μ H) (hσ : σ.IsIrreducible) : (mk σ hσ).rep.AEEqual σ :=
  Quotient.mk_out (s := cocycleSetoid E μ H) ⟨σ, hσ⟩

theorem mk_rep (q : IrreducibleCocycle E μ H) : mk q.rep q.rep_isIrreducible = q :=
  Quotient.out_eq (s := cocycleSetoid E μ H) q

/-- [The coefficient ∫_A ⟨w, σ(x, φ(x))v⟩ dμ(x)](goal) of a class of cocycles, for [a function φ on
X](hyp:φ) with φ(x) equivalent to x, [a set A](hyp:A) and [vectors v and w](hyp:v,w). -/
noncomputable def coefficient (φ : X → X) (A : Set X) (v w : H) (q : IrreducibleCocycle E μ H) :
    ℂ :=
  ∫ x in A, ⟪w, q.rep.toFun x (φ x) v⟫_ℂ ∂μ

/-- [The coefficient of the class of a cocycle does not depend on the cocycle](goal). -/
theorem coefficient_mk (σ : UnitaryCocycle E μ H) (hσ : σ.IsIrreducible) {φ : X → X}
    (hφ : ∀ x, E x (φ x)) (A : Set X) (v w : H) :
    coefficient φ A v w (mk σ hσ) = ∫ x in A, ⟪w, σ.toFun x (φ x) v⟫_ℂ ∂μ := by
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [rep_mk σ hσ] with x hx
  change ⟪w, (mk σ hσ).rep.toFun x (φ x) v⟫_ℂ = _
  rw [hx _ (hφ x)]

/-- [The Borel structure of the space of cocycles](goal). It is generated by the coefficients
∫_A ⟨w, σ(x, φ(x))v⟩ dμ(x), for the Borel functions φ from X to X with φ(x) equivalent to x, the
Borel sets A and the vectors v and w. -/
noncomputable instance : MeasurableSpace (IrreducibleCocycle E μ H) :=
  ⨆ p : {p : (X → X) × Set X × H × H //
      Measurable p.1 ∧ (∀ x, E x (p.1 x)) ∧ MeasurableSet p.2.1},
    MeasurableSpace.comap (coefficient p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2) (borel ℂ)

/-- [The coefficients](goal) are Borel functions, for [a Borel function φ](hyp:hφ) with [φ(x)
equivalent to x](hyp:hE) and [a Borel set A](hyp:hA). -/
theorem measurable_coefficient {φ : X → X} (hφ : Measurable φ) (hE : ∀ x, E x (φ x)) {A : Set X}
    (hA : MeasurableSet A) (v w : H) :
    Measurable (coefficient φ A v w : IrreducibleCocycle E μ H → ℂ) := by
  rw [measurable_iff_comap_le]
  exact le_iSup (fun p : {p : (X → X) × Set X × H × H //
      Measurable p.1 ∧ (∀ x, E x (p.1 x)) ∧ MeasurableSet p.2.1} ↦
    MeasurableSpace.comap (coefficient p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2 :
      IrreducibleCocycle E μ H → ℂ) (borel ℂ)) ⟨(φ, A, v, w), hφ, hE, hA⟩

/-- [A map into the space of cocycles for which the coefficients are measurable](hyp:h) [is
measurable](goal). -/
theorem measurable_of_coefficient {Y : Type*} [MeasurableSpace Y]
    {f : Y → IrreducibleCocycle E μ H} (h : ∀ (φ : X → X), Measurable φ → (∀ x, E x (φ x)) →
      ∀ A : Set X, MeasurableSet A → ∀ v w, Measurable fun y ↦ coefficient φ A v w (f y)) :
    Measurable f := by
  refine measurable_iff_comap_le.mpr ?_
  rw [instMeasurableSpace, MeasurableSpace.comap_iSup]
  refine iSup_le fun p ↦ ?_
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (h _ p.property.1 p.property.2.1 _ p.property.2.2 _ _)

/-- [The equivalence of irreducible cocycles](goal), on the space of their classes. -/
def Equivalent (q r : IrreducibleCocycle E μ H) : Prop := q.rep.Equivalent r.rep

/-- [The equivalence of the classes is the equivalence of the cocycles](goal). -/
theorem equivalent_mk_iff {σ τ : UnitaryCocycle E μ H} (hσ : σ.IsIrreducible)
    (hτ : τ.IsIrreducible) : Equivalent (mk σ hσ) (mk τ hτ) ↔ σ.Equivalent τ :=
  ⟨(rep_mk σ hσ).equivalent (rep_mk τ hτ), (rep_mk σ hσ).symm.equivalent (rep_mk τ hτ).symm⟩

/-- [The equivalence of irreducible cocycles is an equivalence relation](goal). -/
theorem equivalent_equivalence [CompleteSpace H] [SeparableSpace H] :
    Equivalence (Equivalent (E := E) (μ := μ) (H := H)) :=
  UnitaryCocycle.equivalent_equivalence.comap rep

end IrreducibleCocycle

end Toolkit.Foundations.Operator.UnitaryCocycles
