module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSPureVectorState
public import Papers.DixmierSpectra260926319v2.Certificate.IrreducibleCommutingIdempotents
public import Papers.DixmierSpectra260926319v2.Certificate.UniversalSimpleSpectrum
public import Toolkit.Staging.NuclearTensorPowers.ExcisingSequences
public import Toolkit.Staging.NuclearTensorPowers.InfiniteTensorPower
public import Toolkit.Staging.NuclearTensorPowers.ProductRepresentation

/-!
# The spectrum of a tensor product

Let A and R be unital C*-algebras with commuting images that generate E, and let ρ be an irreducible
representation of R on K. We suppose that each representation π of A gives a representation π ⊗ ρ
of E. Let η be a unit vector of K. Then the pure state of a unit vector ξ gives the pure state of ξ
⊗ η. This map is continuous for the weak* topologies, and it preserves and reflects the equivalence
of the GNS representations. If A and E are separable, it follows that the spectrum of A embeds in
the spectrum of E, with Borel lifts. The hypothesis holds if E is the tensor product of A with a
tensor power of a simple nuclear C*-algebra. -/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open TopologicalSpace Toolkit.Foundations.Operator Toolkit.Foundations.Operator.Nuclearity
  Toolkit.Tricks.Analysis.Normed Toolkit.Staging.NuclearTensorPowers
  Toolkit.Staging.NuclearCompressions UniformSpace
open CollapseS2FixedDimensionRepresentationSpace CollapseS2IrreducibleRepresentationGDelta
open scoped CStarAlgebra TensorProduct InnerProductSpace

universe u i

local notation "Pure[" B "]" => {f : WeakDual ℂ B // IsPureState f}

/-! ### GNS data of irreducible representations -/

section Data

variable {A : Type u} [CStarAlgebra A]

/-- [The GNS representation of a pure state is irreducible](goal). -/
lemma PureStateGNSData.isIrreducibleAction {f : Pure[A]} (d : PureStateGNSData f) :
    IsIrreducibleAction d.unitalHom.toNonUnitalStarAlgHom := by
  refine ⟨d.rep.property.1, fun V hV hinv ↦ ?_⟩
  rcases d.rep.property.2 ⟨V, hV⟩ (fun a v hv ↦ hinv a v hv) with h | h
  · exact Or.inl (congrArg ClosedSubmodule.toSubmodule h)
  · exact Or.inr (congrArg ClosedSubmodule.toSubmodule h)

/-- [Two pure states are equivalent if and only if the representations in GNS data for them are
unitarily equivalent](goal). -/
theorem pureStateGNSEquivalent_iff_of_data {f g : Pure[A]} (d : PureStateGNSData f)
    (e : PureStateGNSData g) : pureStateGNSEquivalent f g ↔ UnitaryEquivalent d.rep e.rep := by
  have h1 := d.unitaryEquivalent (pureStateGNS f)
  have h2 := e.unitaryEquivalent (pureStateGNS g)
  constructor
  · intro h
    exact unitaryEquivalent_equivalence.trans h1
      (unitaryEquivalent_equivalence.trans h (unitaryEquivalent_equivalence.symm h2))
  · intro h
    exact unitaryEquivalent_equivalence.trans (unitaryEquivalent_equivalence.symm h1)
      (unitaryEquivalent_equivalence.trans h h2)

variable {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- [An irreducible representation on a given space](hyp:h), [as an element of the type of
irreducible representations](goal). -/
def irreducibleRepresentationOf (Ψ : A →⋆ₐ[ℂ] (L →L[ℂ] L))
    (h : IsIrreducibleAction Ψ.toNonUnitalStarAlgHom) : IrreducibleRepresentation A :=
  ⟨{ H := L
     hom := Ψ.toNonUnitalStarAlgHom
     continuous_hom := map_continuous Ψ.toNonUnitalStarAlgHom }, h.1, fun V hinv ↦ by
    rcases h.2 V.toSubmodule V.isClosed hinv with h1 | h1
    · exact Or.inl (ClosedSubmodule.toSubmodule_injective h1)
    · exact Or.inr (ClosedSubmodule.toSubmodule_injective h1)⟩

/-- [A nonzero vector of an irreducible representation is cyclic](goal). -/
theorem dense_span_of_isIrreducibleAction {Ψ : A →⋆ₐ[ℂ] (L →L[ℂ] L)}
    (h : IsIrreducibleAction Ψ.toNonUnitalStarAlgHom) {w : L} (hw : w ≠ 0) :
    Dense (Submodule.span ℂ (Set.range fun a ↦ Ψ a w) : Set L) := by
  let V := Submodule.span ℂ (Set.range fun a ↦ Ψ a w)
  have hinv (a : A) (v : L) (hv : v ∈ V.topologicalClosure) : Ψ a v ∈ V.topologicalClosure := by
    refine map_mem_closure (Ψ a).continuous hv fun v hv ↦ ?_
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨b, rfl⟩ := hv
      refine Submodule.subset_span ⟨a * b, ?_⟩
      change Ψ (a * b) w = Ψ a (Ψ b w)
      rw [map_mul]
      rfl
    | zero => rw [map_zero]; exact zero_mem V
    | add v v' _ _ hv hv' => rw [map_add]; exact add_mem hv hv'
    | smul c v _ hv => rw [map_smul]; exact V.smul_mem c hv
  have hwV : w ∈ V.topologicalClosure := by
    refine V.le_topologicalClosure (Submodule.subset_span ⟨1, ?_⟩)
    change Ψ 1 w = w
    rw [map_one]
    rfl
  rcases h.2 V.topologicalClosure V.isClosed_topologicalClosure hinv with h1 | h1
  · rw [h1] at hwV
    exact (hw ((Submodule.mem_bot ℂ).mp hwV)).elim
  · exact (Submodule.dense_iff_topologicalClosure_eq_top).mpr h1

/-- [An irreducible representation and a unit vector with the values of a pure state](hyp:h,hw,hf)
[are GNS data for the state](goal). -/
def gnsDataOfIrreducible (Ψ : A →⋆ₐ[ℂ] (L →L[ℂ] L))
    (h : IsIrreducibleAction Ψ.toNonUnitalStarAlgHom) (w : L) (hw : ‖w‖ = 1) (f : Pure[A])
    (hf : ∀ a, ⟪w, Ψ a w⟫_ℂ = f.val a) : PureStateGNSData f where
  rep := irreducibleRepresentationOf Ψ h
  vector := w
  norm_vector := hw
  eval := hf
  cyclic := dense_span_of_isIrreducibleAction h (norm_ne_zero_iff.mp (hw ▸ one_ne_zero))

end Data

/-! ### Products of pure states -/

section Product

variable {A R E K : Type u} [CStarAlgebra A] [CStarAlgebra R] [CStarAlgebra E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- [The commuting images of A and R generate E, and each representation π of A on a Hilbert space
gives a representation π ⊗ ρ of E](goal). -/
structure HasProductRepresentations (α : A →⋆ₐ[ℂ] E) (κ : R →⋆ₐ[ℂ] E)
    (ρ : R →⋆ₐ[ℂ] (K →L[ℂ] K)) : Prop where
  commute (a : A) (r : R) : Commute (α a) (κ r)
  generates : Generates (Set.range α ∪ Set.range κ)
  exists_representation {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : ∃ Ψ : E →⋆ₐ[ℂ] TensorOperators H K,
      (∀ a, Ψ (α a) = leftFactor π ρ a) ∧ ∀ r, Ψ (κ r) = rightFactor π ρ r

variable {α : A →⋆ₐ[ℂ] E} {κ : R →⋆ₐ[ℂ] E} {ρ : R →⋆ₐ[ℂ] (K →L[ℂ] K)}

namespace HasProductRepresentations

/-- [Functionals which agree on the products](hyp:hfg) are [equal](goal). -/
lemma functional_ext (h : HasProductRepresentations α κ ρ) {f g : WeakDual ℂ E}
    (hfg : ∀ a r, f (α a * κ r) = g (α a * κ r)) : f = g := by
  refine ContinuousLinearMap.ext_on (f := WeakDual.toStrongDual f) (g := WeakDual.toStrongDual g)
    (dense_products h.commute h.generates) ?_
  rintro _ ⟨a, _, ⟨r, rfl⟩, rfl⟩
  exact hfg a r

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- [The representation π ⊗ ρ of E](goal). -/
def representation (h : HasProductRepresentations α κ ρ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    E →⋆ₐ[ℂ] TensorOperators H K := (h.exists_representation π).choose

lemma representation_left (h : HasProductRepresentations α κ ρ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (a : A) :
    h.representation π (α a) = leftFactor π ρ a := (h.exists_representation π).choose_spec.1 a

lemma representation_right (h : HasProductRepresentations α κ ρ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (r : R) : h.representation π (κ r) = rightFactor π ρ r :=
  (h.exists_representation π).choose_spec.2 r

lemma inner_representation (h : HasProductRepresentations α κ ρ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (a : A)
    (r : R) (ξ : H) (η : K) : ⟪vec ξ η, h.representation π (α a * κ r) (vec ξ η)⟫_ℂ =
      ⟪ξ, π a ξ⟫_ℂ * ⟪η, ρ r η⟫_ℂ := by
  rw [map_mul, h.representation_left, h.representation_right]
  change ⟪vec ξ η, leftFactor π ρ a (rightFactor π ρ r (vec ξ η))⟫_ℂ = _
  rw [rightFactor_vec, leftFactor_vec, inner_vec]

/-- If [π and ρ are irreducible](hyp:hπ,hρ), then [so is π ⊗ ρ](goal). -/
theorem isIrreducibleAction (h : HasProductRepresentations α κ ρ) {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)}
    (hπ : IsIrreducibleAction π.toNonUnitalStarAlgHom)
    (hρ : IsIrreducibleAction ρ.toNonUnitalStarAlgHom) :
    IsIrreducibleAction (h.representation π).toNonUnitalStarAlgHom := by
  have := hπ.nontrivial
  have := hρ.nontrivial
  obtain ⟨ξ, hξ⟩ := exists_norm_eq H zero_le_one
  obtain ⟨η, hη⟩ := exists_norm_eq K zero_le_one
  have h1 : vec ξ η ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_vec, hξ, hη]; norm_num)
  have : Nontrivial (Completion (H ⊗[ℂ] K)) := ⟨vec ξ η, 0, h1⟩
  refine ⟨⟨1, ?_⟩, (isIrreducibleRep_iff_commuting_idempotents (h.representation π)).mpr ?_⟩
  · change h.representation π 1 ≠ 0
    rw [map_one]
    exact one_ne_zero
  · intro T hT hcomm
    obtain ⟨c, rfl⟩ := exists_eq_smul_one_of_commute_factors hπ hρ (T := T)
      (fun b x ↦ by rw [← h.representation_left]; exact hcomm _ _)
      (fun r x ↦ by rw [← h.representation_right]; exact hcomm _ _)
    have h2 : c • c • vec ξ η = c • vec ξ η := hT (vec ξ η)
    rw [smul_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero, or_iff_left h1] at h2
    have h3 : c * (c - 1) = 0 := by rw [← h2]; ring
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact Or.inl (by rw [h4, zero_smul])
    · exact Or.inr (by rw [sub_eq_zero.mp h4, one_smul])

omit [CompleteSpace H] [CompleteSpace K] in
lemma norm_vec_eq_one {ξ : H} {η : K} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) : ‖vec ξ η‖ = 1 := by
  rw [norm_vec, hξ, hη, one_mul]

/-- For a pure state of A, [the pure state of E that belongs to it and to a unit vector of an
irreducible representation of R](goal). -/
def pureState (h : HasProductRepresentations α κ ρ)
    (hρ : IsIrreducibleAction ρ.toNonUnitalStarAlgHom) {η : K} (hη : ‖η‖ = 1) (f : Pure[A]) :
    Pure[E] := by
  let d := pureStateGNS f
  have h1 := h.isIrreducibleAction d.isIrreducibleAction hρ
  have := h1.nontrivial
  exact ⟨(repOnVectorState (h.representation d.unitalHom) (vec d.vector η)
    (norm_vec_eq_one d.norm_vector hη)).val,
    repOnVectorState_isPure_of_irreducible _ h1.2 _ _⟩

lemma pureState_apply (h : HasProductRepresentations α κ ρ)
    (hρ : IsIrreducibleAction ρ.toNonUnitalStarAlgHom) {η : K} (hη : ‖η‖ = 1) (f : Pure[A])
    (x : E) : (h.pureState hρ hη f).val x = ⟪vec (pureStateGNS f).vector η,
      h.representation (pureStateGNS f).unitalHom x (vec (pureStateGNS f).vector η)⟫_ℂ := rfl

lemma pureState_mul (h : HasProductRepresentations α κ ρ)
    (hρ : IsIrreducibleAction ρ.toNonUnitalStarAlgHom) {η : K} (hη : ‖η‖ = 1) (f : Pure[A]) (a : A)
    (r : R) : (h.pureState hρ hη f).val (α a * κ r) = f.val a * ⟪η, ρ r η⟫_ℂ := by
  rw [pureState_apply, inner_representation]
  exact congrArg (· * _) ((pureStateGNS f).eval a)

lemma norm_pureState_le (h : HasProductRepresentations α κ ρ)
    (hρ : IsIrreducibleAction ρ.toNonUnitalStarAlgHom) {η : K} (hη : ‖η‖ = 1) (f : Pure[A])
    (x : E) : ‖(h.pureState hρ hη f).val x‖ ≤ ‖x‖ := by
  have h1 := (h.pureState hρ hη f).property.2.1.2
  exact ((h.pureState hρ hη f).val.toStrongDual.le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg x) h1)

/-- [The map of pure states is continuous for the weak* topologies](goal). -/
theorem continuous_pureState (h : HasProductRepresentations α κ ρ)
    (hρ : IsIrreducibleAction ρ.toNonUnitalStarAlgHom) {η : K} (hη : ‖η‖ = 1) :
    Continuous (h.pureState hρ hη) := by
  refine continuous_induced_rng.mpr (WeakDual.continuous_of_continuous_eval fun x ↦ ?_)
  change Continuous fun f ↦ (h.pureState hρ hη f).val x
  have h1 (y : E) (hy : y ∈ products α κ.range) :
      Continuous fun f ↦ (h.pureState hρ hη f).val y := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, _, ⟨r, rfl⟩, rfl⟩ := hy
      have h2 : (fun f ↦ (h.pureState hρ hη f).val (leftAction α a (κ r))) =
          fun f ↦ f.val a * ⟪η, ρ r η⟫_ℂ := funext fun f ↦ h.pureState_mul hρ hη f a r
      change Continuous fun f ↦ (h.pureState hρ hη f).val (leftAction α a (κ r))
      rw [h2]
      exact ((WeakDual.eval_continuous a).comp continuous_subtype_val).mul continuous_const
    | zero => simpa only [map_zero] using continuous_const
    | add y z _ _ hy hz =>
      simp only [map_add]
      exact hy.add hz
    | smul c y _ hy =>
      simp only [map_smul]
      exact hy.const_smul c
  refine continuous_of_uniform_approx_of_continuous fun u hu ↦ ?_
  obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨y, hy, hxy⟩ := (dense_products h.commute
    h.generates).exists_dist_lt x hε
  refine ⟨_, h1 y hy, fun f ↦ hu ?_⟩
  rw [dist_eq_norm, ← map_sub]
  exact (h.norm_pureState_le hρ hη f _).trans_lt (by rwa [← dist_eq_norm])

/-- [The map of pure states preserves and reflects equivalence](goal). -/
theorem pureState_equivalent_iff (h : HasProductRepresentations α κ ρ)
    (hρ : IsIrreducibleAction ρ.toNonUnitalStarAlgHom) {η : K} (hη : ‖η‖ = 1) (f g : Pure[A]) :
    pureStateGNSEquivalent f g ↔
      pureStateGNSEquivalent (h.pureState hρ hη f) (h.pureState hρ hη g) := by
  have := hρ.nontrivial
  let d := pureStateGNS f
  let e := pureStateGNS g
  have hd := h.isIrreducibleAction d.isIrreducibleAction hρ
  have he := h.isIrreducibleAction e.isIrreducibleAction hρ
  let d' : PureStateGNSData (h.pureState hρ hη f) := gnsDataOfIrreducible _ hd (vec d.vector η)
    (norm_vec_eq_one d.norm_vector hη) _ fun x ↦ rfl
  let e' : PureStateGNSData (h.pureState hρ hη g) := gnsDataOfIrreducible _ he (vec e.vector η)
    (norm_vec_eq_one e.norm_vector hη) _ fun x ↦ rfl
  constructor
  · rintro ⟨V, hV⟩
    have h1 : ‖V d.vector‖ = 1 := (V.norm_map _).trans d.norm_vector
    let d'' : PureStateGNSData (h.pureState hρ hη f) := gnsDataOfIrreducible _ he
      (vec (V d.vector) η) (norm_vec_eq_one h1 hη) _ fun x ↦ by
        refine DFunLike.congr_fun (h.functional_ext
          (f := repOnVectorFunctional (h.representation e.unitalHom) (vec (V d.vector) η))
          (g := (h.pureState hρ hη f).val) fun a r ↦ ?_) x
        rw [repOnVectorFunctional_apply, inner_representation, pureState_mul]
        congr 1
        change ⟪V d.vector, e.rep.val.hom a (V d.vector)⟫_ℂ = _
        rw [← hV, V.inner_map_map]
        exact d.eval a
    exact (pureStateGNSEquivalent_iff_of_data d'' e').mpr
      (unitaryEquivalent_equivalence.refl e'.rep)
  · intro h1
    obtain ⟨U, hU⟩ := (pureStateGNSEquivalent_iff_of_data d' e').mp h1
    obtain ⟨V, hV⟩ := exists_unitary_of_leftFactor (ρ := ρ) d.isIrreducibleAction
      e.isIrreducibleAction U fun a x ↦ by
        rw [← h.representation_left, ← h.representation_left]
        exact hU (α a) x
    exact ⟨V, hV⟩

attribute [local instance] weakDualBorel polishSpace_pureStateWeakStar borelSpace_weakDualBorel

/-- **The spectrum of a tensor product**: if [each representation π of A gives a representation π ⊗
ρ of E](hyp:h) for [an irreducible representation ρ of R](hyp:hρ), then [the spectrum of A embeds in
the spectrum of E, with Borel lifts](goal). -/
theorem spectrumBorelEmbeds [SeparableSpace A] [SeparableSpace E]
    (h : HasProductRepresentations α κ ρ) (hρ : IsIrreducibleAction ρ.toNonUnitalStarAlgHom) :
    SpectrumBorelEmbeds A E := by
  have := hρ.nontrivial
  obtain ⟨η, hη⟩ := exists_norm_eq K zero_le_one
  obtain ⟨e, -⟩ := classwiseBorelEmbedding_with_forwardLift_of_idealistic_reduction
    (pureStateGNSBorelPresentation A) (pureStateGNSBorelPresentation E)
    (stronglyIdealistic_pureStateGNSSetoid A) (h.pureState hρ hη)
    (h.continuous_pureState hρ hη).measurable (h.pureState_equivalent_iff hρ hη)
  exact ⟨e⟩

end HasProductRepresentations

end Product

/-! ### Tensor powers -/

section Power

variable {A N E : Type u} {I : Type i} [CStarAlgebra A] [CStarAlgebra N] [CStarAlgebra E]
  [PartialOrder N] [StarOrderedRing N]
  {α : A →⋆ₐ[ℂ] E} {σ : I → N →⋆ₐ[ℂ] E}

/-- [The tensor power of N inside the tensor product of A with a tensor power of N](goal). -/
abbrev PowerAlgebra (σ : I → N →⋆ₐ[ℂ] E) : Type u := Generated (systemSet (StarAlgHom.ofId ℂ E) σ)

/-- [A tensor product of A with a tensor power of a simple nuclear algebra N](hyp:hNs,hN,h) [has
the representations π ⊗ ρ](goal), for each representation ρ of the tensor power. -/
theorem hasProductRepresentations_of_isTensorPower [Nontrivial E] (hNs : IsSimpleRing N)
    (hN : CompletelyPositiveApproximationProperty N) (h : IsTensorPower α σ) {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : PowerAlgebra σ →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    HasProductRepresentations α (Generated.val (systemSet (StarAlgHom.ofId ℂ E) σ)) ρ := by
  have hS : IsCommutingSystem (StarAlgHom.ofId ℂ E) σ :=
    { left := fun i m c ↦ (Algebra.commutes c (σ i m)).symm
      pairwise := h.pairwise }
  have hR := hS.isTensorPower (algebraMap ℂ E).injective
  let σR (i : I) : N →⋆ₐ[ℂ] PowerAlgebra σ :=
    Generated.lift (σ i) (right_subset_systemSet (α := StarAlgHom.ofId ℂ E) i)
  let G : Set (PowerAlgebra σ) := {x | Generated.val _ x ∈ systemSet (StarAlgHom.ofId ℂ E) σ}
  have hG : GeneratesCStarAlgebra ((↑) : G → PowerAlgebra σ) :=
    Generates.generatesCStarAlgebra (Generated.generates fun x hx ↦ hx)
  have hG' (x : G) : (∃ c : ℂ, (x : PowerAlgebra σ) = algebraMap ℂ _ c) ∨
      ∃ i m, (x : PowerAlgebra σ) = σR i m := by
    obtain ⟨x, ⟨c, hc⟩ | hx⟩ := x
    · exact Or.inl ⟨c, Generated.val_injective _ (hc.symm.trans (AlgHomClass.commutes _ c).symm)⟩
    · obtain ⟨i, m, hm⟩ := Set.mem_iUnion.mp hx
      exact Or.inr ⟨i, m, Generated.val_injective _ hm.symm⟩
  refine ⟨fun a r ↦ ?_, ?_, fun π ↦ ?_⟩
  · have h1 (a : A) (x : G) : Commute (α a) (Generated.val _ (x : PowerAlgebra σ)) := by
      obtain ⟨c, hc⟩ | ⟨i, m, hm⟩ := hG' x
      · rw [hc, AlgHomClass.commutes]
        exact (Algebra.commutes c (α a)).symm
      · rw [hm]
        exact (h.left i m a).symm
    refine commute_of_generates hG (Generated.val _) (h1 a) (fun x ↦ ?_) r
    have h2 := (h1 (star a) x).star_star
    rwa [map_star, star_star] at h2
  · have h1 : (Set.range α ∪ ⋃ i, Set.range (σ i)) ⊆
        Set.range α ∪ Set.range (Generated.val (systemSet (StarAlgHom.ofId ℂ E) σ)) := by
      refine Set.union_subset_union_right _ (Set.iUnion_subset fun i ↦ ?_)
      rintro _ ⟨m, rfl⟩
      exact ⟨σR i m, rfl⟩
    refine top_le_iff.mp ?_
    rw [← show _ = _ from h.generates]
    exact StarSubalgebra.topologicalClosure_mono (StarAlgebra.adjoin_mono h1)
  · obtain ⟨Ψ, hΨ, hΨ'⟩ := h.exists_starAlgHom hNs hN (β := leftFactor π ρ)
      (τ := fun i ↦ (rightFactor π ρ).comp (σR i))
      { left := fun i m x ↦ (factors_commute π ρ x (σR i m)).symm
        pairwise := fun i j hij m k ↦ by
          change rightFactor π ρ (σR i m) * rightFactor π ρ (σR j k) =
            rightFactor π ρ (σR j k) * rightFactor π ρ (σR i m)
          rw [← map_mul, ← map_mul, (hR.pairwise i j hij m k).eq] }
    refine ⟨Ψ, hΨ, fun r ↦ ?_⟩
    have h1 : Ψ.comp (Generated.val _) = rightFactor π ρ :=
      starAlgHom_ext_of_generates hG fun x ↦ by
        obtain ⟨c, hc⟩ | ⟨i, m, hm⟩ := hG' x
        · rw [hc, AlgHomClass.commutes, AlgHomClass.commutes]
        · rw [hm]
          exact hΨ' i m
    exact DFunLike.congr_fun h1 r

/-- **The spectrum of a tensor product with a tensor power**: let [E be the tensor product of A with
a countable tensor power of a simple nuclear algebra N](hyp:hNs,hN,h), and let A and N be separable.
[The spectrum of A embeds in the spectrum of E, with Borel lifts](goal). -/
theorem spectrumBorelEmbeds_of_isTensorPower [Countable I] [Nontrivial E] [SeparableSpace A]
    [SeparableSpace N] [SeparableSpace E] (hNs : IsSimpleRing N)
    (hN : CompletelyPositiveApproximationProperty N) (h : IsTensorPower α σ) :
    SpectrumBorelEmbeds A E := by
  have h1 : Nontrivial (PowerAlgebra σ) := ⟨1, 0, fun h1 ↦ one_ne_zero (α := E) (by
    have h2 := congrArg (Generated.val _) h1
    rwa [map_one, map_zero] at h2)⟩
  obtain ⟨f, hf⟩ := exists_isPureState (PowerAlgebra σ)
  let d := pureStateGNS ⟨f, hf⟩
  exact (hasProductRepresentations_of_isTensorPower hNs hN h d.unitalHom).spectrumBorelEmbeds
    d.isIrreducibleAction

end Power

end Papers.DixmierSpectra260926319v2.Certificate
