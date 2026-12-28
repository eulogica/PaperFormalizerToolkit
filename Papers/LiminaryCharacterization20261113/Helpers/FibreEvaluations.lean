module

public import Papers.LiminaryCharacterization20261113.Helpers.FiniteRepresentationImage
public import Papers.LiminaryCharacterization20261113.Helpers.IrreducibleIntertwiners
public import Papers.LiminaryCharacterization20261113.Helpers.ScalarC0Characters
public import Papers.LiminaryCharacterization20261113.Helpers.Sections
public import Papers.LiminaryCharacterization20261113.Helpers.SpectrumLocalCompact
public import Papers.LiminaryCharacterization20261113.Helpers.SpectrumNorms
public import Papers.LiminaryCharacterization20261113.Helpers.UnitizationCharacter
public import Mathlib.Topology.UrysohnsLemma

/-! # The spectrum of a unital algebra with finite-dimensional fibres over a compact space

Let a separable unital C*-algebra contain a central copy of the continuous functions on a compact
Hausdorff space, and let it have, at every point of the space, a finite-dimensional irreducible
representation which evaluates the central functions at that point and is determined by germs. Then
these representations are all the irreducible representations up to unitary equivalence, and the
spectrum of the algebra is homeomorphic to the space.
-/

@[expose] public section

universe u v

namespace Papers.LiminaryCharacterization20261113

open Set Filter Helpers Topology
open scoped CStarAlgebra InnerProductSpace ComplexConjugate

/-- [A star homomorphism onto all bounded operators of a nonzero finite-dimensional Hilbert
space](hyp:hρ), viewed as [an irreducible representation](goal). -/
noncomputable def Helpers.HilbertRepresentation.ofSurjective {A : Type u} [NonUnitalCStarAlgebra A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [hn : Nontrivial H] (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (hρ : Function.Surjective ρ) :
    HilbertRepresentation.{u, v} A where
  H := H
  ρ := ρ
  nontrivial := hn
  nondegenerate := by
    obtain ⟨a, ha⟩ := hρ 1
    have h1 : Submodule.span ℂ (range fun p : A × H ↦ ρ p.1 p.2) = ⊤ := by
      refine eq_top_iff.mpr fun x _ ↦ Submodule.subset_span ⟨(a, x), ?_⟩
      change ρ a x = x
      rw [ha]
      rfl
    rw [h1]
    exact eq_top_iff.mpr (Submodule.le_topologicalClosure _)
  irreducible := fun W _ hW ↦ by
    by_cases h : W = ⊥
    · exact Or.inl h
    · right
      obtain ⟨w, hw, hw0⟩ := W.ne_bot_iff.mp h
      refine eq_top_iff.mpr fun x _ ↦ ?_
      obtain ⟨a, ha⟩ := hρ (((‖w‖ : ℂ) ^ 2)⁻¹ • InnerProductSpace.rankOne ℂ x w)
      have h2 := hW a w hw
      rw [ha] at h2
      have h3 : (((‖w‖ : ℂ) ^ 2)⁻¹ • InnerProductSpace.rankOne ℂ x w) w = x := by
        have h4 : (‖w‖ : ℂ) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0))
        rw [_root_.smul_apply, InnerProductSpace.rankOne_apply,
          inner_self_eq_norm_sq_to_K, smul_smul]
        exact (congrArg (· • x) (inv_mul_cancel₀ h4)).trans (one_smul ℂ x)
      rwa [h3] at h2

/-- A [family of fibre evaluations](goal) for [a unital C*-algebra](hyp:B) over [a compact
space](hyp:X) consists of a central copy of the continuous functions and, for each point, a
finite-dimensional irreducible representation which evaluates central functions at the point. An
element vanishing in the fibre at a point is small near the point, and the points at which an
element does not vanish form an open set. -/
structure FibreEvaluation (X : Type v) [TopologicalSpace X] [CompactSpace X] (B : Type u)
    [CStarAlgebra B] where
  /-- The central copy of the continuous functions. -/
  central : C(X, ℂ) →⋆ₐ[ℂ] B
  commute : ∀ (f : C(X, ℂ)) (b : B), Commute (central f) b
  /-- The irreducible representation at each point. -/
  fibre : X → HilbertRepresentation.{u, u} B
  finite : ∀ x : X, FiniteDimensional ℂ (fibre x).H
  fibre_central : ∀ (x : X) (f : C(X, ℂ)), (fibre x).ρ (central f) = f x • 1
  small : ∀ (x : X) (b : B), (fibre x).ρ b = 0 → ∀ ε : ℝ, 0 < ε →
    ∃ f : C(X, ℂ), f x = 1 ∧ ‖central f * b‖ < ε
  isOpen_ne_zero : ∀ b : B, IsOpen {x : X | (fibre x).ρ b ≠ 0}

namespace FibreEvaluation

variable {X : Type v} [TopologicalSpace X] [CompactSpace X] {B : Type u} [CStarAlgebra B]
  (E : FibreEvaluation X B)

/-- [An operator commuting, together with its adjoint, with an irreducible representation](hyp:h,h')
[is a scalar](goal). -/
lemma exists_eq_smul_one_of_commute (π : HilbertRepresentation.{u, u} B) (T : π.H →L[ℂ] π.H)
    (h : ∀ b, Commute T (π.ρ b)) (h' : ∀ b, Commute (star T) (π.ρ b)) :
    ∃ c : ℂ, T = c • (1 : π.H →L[ℂ] π.H) := by
  obtain ⟨c, hc⟩ := π.exists_eq_smul_one_of_commute (T + star T)
    (IsSelfAdjoint.add_star_self T) fun b ↦ (h b).add_left (h' b)
  obtain ⟨d, hd⟩ := π.exists_eq_smul_one_of_commute (Complex.I • (T - star T))
    (by
      change star (Complex.I • (T - star T)) = _
      rw [star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
        neg_sub]) fun b ↦ ((h b).sub_left (h' b)).smul_left Complex.I
  refine ⟨(1 / 2 : ℂ) * (c - Complex.I * d), ?_⟩
  have h1 : T = (1 / 2 : ℂ) • ((T + star T) - Complex.I • (Complex.I • (T - star T))) := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_add_sub_cancel, ← two_smul ℂ T,
      smul_smul]
    norm_num
  rw [h1, hc, hd, smul_smul, ← sub_smul, smul_smul]

include E in
/-- [Every irreducible representation of the algebra evaluates the central functions at some
point](goal). -/
lemma exists_central_evaluation [T2Space X] (π : HilbertRepresentation.{u, u} B) :
    ∃ x : X, ∀ f : C(X, ℂ), π.ρ (E.central f) = f x • 1 := by
  have := π.nontrivial
  have hscalar (f : C(X, ℂ)) : ∃ c : ℂ, π.ρ (E.central f) = c • (1 : π.H →L[ℂ] π.H) := by
    refine exists_eq_smul_one_of_commute π _ (fun b ↦ (E.commute f b).map π.ρ) fun b ↦ ?_
    rw [← map_star, ← map_star]
    exact (E.commute (star f) b).map π.ρ
  choose χ hχ using hscalar
  have hinj {c d : ℂ} (h : c • (1 : π.H →L[ℂ] π.H) = d • 1) : c = d :=
    smul_left_injective ℂ (one_ne_zero (α := π.H →L[ℂ] π.H)) h
  let χ' : C(X, ℂ) →⋆ₐ[ℂ] ℂ :=
    { toFun := χ
      map_one' := hinj (by rw [← hχ, map_one, representation_map_one, one_smul])
      map_mul' := fun f g ↦ hinj (by
        rw [← hχ, map_mul, map_mul, hχ f, hχ g, smul_mul_smul_comm, one_mul])
      map_zero' := hinj (by rw [← hχ, map_zero, map_zero, zero_smul])
      map_add' := fun f g ↦ hinj (by rw [← hχ, map_add, map_add, hχ f, hχ g, add_smul])
      commutes' := fun c ↦ hinj (by
        rw [← hχ, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_one,
          representation_map_one, Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one])
      map_star' := fun f ↦ hinj (by
        rw [← hχ, map_star, map_star, hχ f, star_smul, star_one]) }
  obtain ⟨x, hx⟩ := ScalarC0.compact_character_evaluation X χ'
  exact ⟨x, fun f ↦ by rw [hχ f]; exact congrArg (· • (1 : π.H →L[ℂ] π.H)) (hx f)⟩

/-- [If an irreducible representation evaluates the central functions at a point](hyp:hx), then
[it vanishes on every element that vanishes in the fibre at that point](goal). -/
lemma rho_eq_zero_of_fibre_eq_zero {π : HilbertRepresentation.{u, u} B} {x : X}
    (hx : ∀ f : C(X, ℂ), π.ρ (E.central f) = f x • 1) {b : B} (hb : (E.fibre x).ρ b = 0) :
    π.ρ b = 0 := by
  refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
  obtain ⟨f, hf, hfb⟩ := E.small x b hb ε hε
  have h1 : π.ρ b = π.ρ (E.central f * b) := by
    rw [map_mul, hx f, hf, one_smul, one_mul]
  rw [zero_add, h1]
  exact (NonUnitalStarAlgHom.norm_apply_le π.ρ _).trans hfb.le

include E in
/-- [All irreducible representations of the algebra are finite-dimensional](goal). -/
lemma finiteDimensional [T2Space X] (π : HilbertRepresentation.{u, u} B) :
    FiniteDimensional ℂ π.H := by
  have := π.nontrivial
  obtain ⟨x, hx⟩ := E.exists_central_evaluation π
  have := E.finite x
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : π.H)
  let q : B →ₗ[ℂ] ((E.fibre x).H →L[ℂ] (E.fibre x).H) :=
    { toFun := (E.fibre x).ρ
      map_add' := map_add _
      map_smul' := map_smul _ }
  let o : B →ₗ[ℂ] π.H := KernelModelPrototype.orbitLinearMap π ξ
  have hle : LinearMap.ker q ≤ LinearMap.ker o := by
    intro b hb
    change π.ρ b ξ = 0
    rw [E.rho_eq_zero_of_fibre_eq_zero hx (LinearMap.mem_ker.mp hb)]
    rfl
  have h1 : Module.Finite ℂ (B ⧸ LinearMap.ker q) :=
    Module.Finite.equiv q.quotKerEquivRange.symm
  have h2 : LinearMap.range o = LinearMap.range ((LinearMap.ker q).liftQ o hle) :=
    (Submodule.range_liftQ _ _ _).symm
  have h3 : FiniteDimensional ℂ (LinearMap.range o) := by
    rw [h2]
    infer_instance
  have h4 := KernelModelPrototype.orbitRange_topologicalClosure_eq_top π ξ hξ
  change (LinearMap.range o).topologicalClosure = ⊤ at h4
  rw [(Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq] at h4
  rw [h4] at h3
  exact Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := π.H))

include E in
/-- [The algebra is preliminary](goal). -/
lemma isPreliminary [T2Space X] : IsPreliminary B := by
  have hf : FiniteWeight (dimensionWeight B) := by
    intro t
    induction t using Quotient.inductionOn with
    | h π =>
      have := E.finiteDimensional π
      change hilbertDimension π.H ≠ ⊤
      rw [hilbertDimension, if_pos this]
      exact ENat.natCast_ne_top _
  exact ⟨isTypeI_of_finiteWeight hf, hf⟩

/-- The [point of the spectrum](goal) given by the fibre at [a point of the space](hyp:x). -/
noncomputable def point (x : X) : Spectrum B := Quotient.mk _ (E.fibre x)

/-- [The fibre points at which an element does not vanish](goal) are those in its open set. -/
lemma point_mem_kernelOpen_iff (x : X) (b : B) :
    E.point x ∈ kernelOpen b ↔ (E.fibre x).ρ b ≠ 0 := Iff.rfl

/-- [The fibre points depend continuously on the point of the space](goal). -/
lemma continuous_point : Continuous E.point := by
  have h : @Continuous X (Spectrum B) _
      (TopologicalSpace.generateFrom (range (kernelOpen (A := B)))) E.point := by
    refine continuous_generateFrom_iff.mpr ?_
    rintro _ ⟨b, rfl⟩
    exact E.isOpen_ne_zero b
  rwa [← algebraDualTopology_eq_generateFrom.{u, u} B] at h

/-- [Distinct points of a compact Hausdorff space give distinct points of the spectrum](goal). -/
lemma point_injective [T2Space X] : Function.Injective E.point := by
  intro x y hxy
  by_contra hne
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := x))
    (isClosed_singleton (x := y)) (disjoint_singleton.mpr hne)
  let g : C(X, ℂ) := ⟨fun z ↦ (f z : ℂ), by fun_prop⟩
  have h1 : E.point y ∈ kernelOpen (E.central g) := by
    rw [E.point_mem_kernelOpen_iff, E.fibre_central]
    have := (E.fibre y).nontrivial
    have h2 : g y = 1 := by
      change ((f y : ℝ) : ℂ) = 1
      rw [hf1 rfl]
      exact Complex.ofReal_one
    rw [h2, one_smul]
    exact one_ne_zero
  rw [← hxy, E.point_mem_kernelOpen_iff, E.fibre_central] at h1
  refine h1 ?_
  have h2 : g x = 0 := by
    change ((f x : ℝ) : ℂ) = 0
    rw [hf0 rfl]
    exact Complex.ofReal_zero
  rw [h2, zero_smul]

/-- If [the algebra is separable](hyp:hSep), then [every point of the spectrum comes from a point
of the space](goal). -/
lemma point_surjective [T2Space X] (hSep : Separability B) : Function.Surjective E.point := by
  intro t
  induction t using Quotient.inductionOn with
  | h π =>
    obtain ⟨x, hx⟩ := E.exists_central_evaluation π
    refine ⟨x, ?_⟩
    have := spectrum_t1_of_finite_dimensionWeight (dimensionWeight_isWeight_of_separable hSep)
      E.isPreliminary.2
    refine (t1Space_iff_specializes_imp_eq.mp this ?_)
    refine specializes_iff_pure.mpr ?_
    have h := TopologicalSpace.nhds_generateFrom (g := range (kernelOpen (A := B)))
      (a := (Quotient.mk _ π : Spectrum B))
    rw [← algebraDualTopology_eq_generateFrom.{u, u} B] at h
    refine le_of_le_of_eq ?_ h.symm
    refine le_iInf₂ fun U hU ↦ ?_
    obtain ⟨hU1, b, rfl⟩ := hU
    refine le_principal_iff.mpr (mem_pure.mpr ?_)
    rw [E.point_mem_kernelOpen_iff]
    exact fun h0 ↦ hU1 (E.rho_eq_zero_of_fibre_eq_zero hx h0)

/-- If [the algebra is separable](hyp:hSep), then [the map sending a point to its fibre is
open](goal). -/
lemma isOpenMap_point [T2Space X] (hSep : Separability B) : IsOpenMap E.point := by
  intro U hU
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
    (isClosed_singleton (x := x)) (disjoint_singleton_right.mpr fun h ↦ h hx)
  let g : C(X, ℂ) := ⟨fun z ↦ (f z : ℂ), by fun_prop⟩
  refine mem_of_superset ((isOpen_kernelOpen (E.central g)).mem_nhds ?_) ?_
  · change E.point x ∈ kernelOpen (E.central g)
    rw [E.point_mem_kernelOpen_iff, E.fibre_central]
    have := (E.fibre x).nontrivial
    have h2 : g x = 1 := by
      change ((f x : ℝ) : ℂ) = 1
      rw [hf1 rfl]
      exact Complex.ofReal_one
    rw [h2, one_smul]
    exact one_ne_zero
  · intro t ht
    obtain ⟨y, rfl⟩ := E.point_surjective hSep t
    refine ⟨y, ?_, rfl⟩
    by_contra hy
    rw [E.point_mem_kernelOpen_iff, E.fibre_central] at ht
    refine ht ?_
    have h2 : g y = 0 := by
      change ((f y : ℝ) : ℂ) = 0
      rw [hf0 hy]
      exact Complex.ofReal_zero
    rw [h2, zero_smul]

/-- If [the algebra is separable](hyp:hSep), then [the space is homeomorphic to the spectrum of
the algebra](goal) by the map sending a point to its fibre. -/
noncomputable def homeomorph [T2Space X] (hSep : Separability B) : X ≃ₜ Spectrum B :=
  (Equiv.ofBijective E.point
    ⟨E.point_injective, E.point_surjective hSep⟩).toHomeomorphOfContinuousOpen
    E.continuous_point (E.isOpenMap_point hSep)

/-- [The homeomorphism onto the spectrum sends a point to its fibre](goal). -/
lemma homeomorph_apply [T2Space X] (hSep : Separability B) (x : X) :
    E.homeomorph hSep x = E.point x := rfl

end FibreEvaluation

end Papers.LiminaryCharacterization20261113
