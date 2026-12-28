module
public import Papers.PedersenFellMooreRanks.Helpers.HereditaryIdeals

/-!
# Restriction of irreducible representations to hereditary subalgebras

For an irreducible representation of a C*-algebra and a hereditary subalgebra on which it does not
vanish, the restriction to the support of the subalgebra is irreducible (Murphy, *C*-Algebras and
Operator Theory* (1990), Theorem 5.5.2).
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

open Set Filter Topology
open scoped CStarAlgebra

variable {A : Type u} [NonUnitalCStarAlgebra A]

section Compression

variable {S : NonUnitalStarSubalgebra ℂ A}

/-- [An operator of the subalgebra maps the Hilbert space into the support of the
subalgebra](goal). -/
lemma apply_mem_hereditarySupport (π : HilbertRepresentation.{u, u} A) (b : S) (ξ : π.H) :
    π.ρ b.1 ξ ∈ hereditarySupport A S π :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨b, ξ, rfl⟩)

/-- [An operator of the subalgebra is zero if it is zero on the support of the
subalgebra](goal). -/
lemma eq_zero_of_forall_hereditarySupport (π : HilbertRepresentation.{u, u} A) (b : S)
    (h : ∀ ξ ∈ hereditarySupport A S π, π.ρ b.1 ξ = 0) : π.ρ b.1 = 0 := by
  have h1 : π.ρ b.1 * star (π.ρ b.1) = 0 := by
    refine ContinuousLinearMap.ext fun ξ ↦ ?_
    rw [← map_star]
    exact h _ (apply_mem_hereditarySupport π (star b) ξ)
  exact CStarRing.mul_star_self_eq_zero_iff _ |>.mp h1

/-- [The support of a subalgebra is closed](goal). -/
lemma isClosed_hereditarySupport (π : HilbertRepresentation.{u, u} A) :
    IsClosed (hereditarySupport A S π : Set π.H) :=
  Submodule.isClosed_topologicalClosure _

/-- [The support of a subalgebra is complete](goal). -/
instance hereditarySupport_completeSpace (π : HilbertRepresentation.{u, u} A) :
    CompleteSpace (hereditarySupport A S π) :=
  (isClosed_hereditarySupport π).completeSpace_coe

variable [hS : IsClosed (S : Set A)]

/-- If [a closed subspace V contains π(c)π(d)ξ for all c and d in the subalgebra and every
ξ](hyp:hV,h), then [it contains the support of the subalgebra](goal). -/
lemma hereditarySupport_le (π : HilbertRepresentation.{u, u} A) {V : Submodule ℂ π.H}
    (hV : IsClosed (V : Set π.H)) (h : ∀ (c d : S) (ξ : π.H), π.ρ c.1 (π.ρ d.1 ξ) ∈ V) :
    hereditarySupport A S π ≤ V := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hV
  rintro _ ⟨b, ξ, rfl⟩
  have hcont : Continuous fun b : S ↦ π.ρ b.1 ξ := by
    have h1 : Continuous π.ρ := map_continuous π.ρ
    exact (ContinuousLinearMap.apply ℂ π.H ξ).continuous.comp (h1.comp continuous_subtype_val)
  have h1 := image_closure_subset_closure_image hcont ⟨b, mem_closure_sandwich b, rfl⟩
  refine closure_minimal ?_ hV h1
  rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩
  have h2 := h (e * b) e ξ
  change π.ρ (e.1 * b.1 * e.1) ξ ∈ V
  rw [map_mul]
  exact h2

omit hS in
/-- [A vector of the support that every operator of the subalgebra annihilates](hyp:hv,h) [is
zero](goal). -/
lemma eq_zero_of_mem_hereditarySupport (π : HilbertRepresentation.{u, u} A) {v : π.H}
    (hv : v ∈ hereditarySupport A S π) (h : ∀ b : S, π.ρ b.1 v = 0) : v = 0 := by
  have h2 : hereditarySupport A S π ≤ (ℂ ∙ v)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _)
    rintro _ ⟨c, η, rfl⟩
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_
    have h3 := h (star c)
    change π.ρ (star c.1) v = 0 at h3
    rw [map_star, ContinuousLinearMap.star_eq_adjoint] at h3
    rw [← ContinuousLinearMap.adjoint_inner_left, h3, inner_zero_left]
  exact inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h2 hv))

/-- Let [the subalgebra be stable under two-sided multiplication by the ambient algebra](hyp:hc),
and let [V be a closed subspace invariant under the subalgebra](hyp:hV,hVi). If [V contains a
nonzero vector of the support](hyp:hv,hvV,hv0), then [it contains the whole support](goal). -/
lemma hereditarySupport_le_of_invariant (π : IrreducibleHilbertRepresentation.{u, u} A)
    (hc : ∀ b ∈ S, ∀ c ∈ S, ∀ x : A, b * x * c ∈ S) {V : Submodule ℂ π.1.H}
    (hV : IsClosed (V : Set π.1.H)) (hVi : ∀ b : S, ∀ x ∈ V, π.1.ρ b.1 x ∈ V)
    {v : π.1.H} (hv : v ∈ hereditarySupport A S π.1) (hvV : v ∈ V) (hv0 : v ≠ 0) :
    hereditarySupport A S π.1 ≤ V := by
  obtain ⟨b, hb⟩ : ∃ b : S, π.1.ρ b.1 v ≠ 0 := by
    by_contra h1
    push Not at h1
    exact hv0 (eq_zero_of_mem_hereditarySupport π.1 hv h1)
  let W : Submodule ℂ π.1.H :=
    { carrier := {w | ∀ (c : S) (x : A), π.1.ρ c.1 (π.1.ρ x w) ∈ V}
      zero_mem' := fun c x ↦ by simp
      add_mem' := fun {w z} hw hz c x ↦ by
        rw [map_add, map_add]
        exact V.add_mem (hw c x) (hz c x)
      smul_mem' := fun k w hw c x ↦ by
        rw [map_smul, map_smul]
        exact V.smul_mem k (hw c x) }
  have hWc : IsClosed (W : Set π.1.H) := by
    have h1 : (W : Set π.1.H) =
        ⋂ c : S, ⋂ x : A, (fun w ↦ π.1.ρ c.1 (π.1.ρ x w)) ⁻¹' (V : Set π.1.H) := by
      ext w
      simp [W]
    rw [h1]
    exact isClosed_iInter fun c ↦ isClosed_iInter fun x ↦ hV.preimage (by fun_prop)
  have hWi : π.1.IsInvariant W := fun a w hw c x ↦ by
    have h1 := hw c (x * a)
    rwa [map_mul] at h1
  have hWt : W = ⊤ := by
    refine (π.2.2 W hWc hWi).resolve_left fun h1 ↦ hb ?_
    have h2 : π.1.ρ b.1 v ∈ W := fun c x ↦ by
      have h3 := hVi ⟨_, hc c.1 c.2 b.1 b.2 x⟩ v hvV
      change π.1.ρ (c.1 * x * b.1) v ∈ V at h3
      rwa [map_mul, map_mul] at h3
    rw [h1] at h2
    exact h2
  exact hereditarySupport_le π.1 hV fun c d ξ ↦ (show ξ ∈ W from hWt ▸ trivial) c d.1

/-- For [a subalgebra](hyp:S) and [a representation of the ambient algebra](hyp:π), the
[restriction of the representation to the support of the subalgebra](goal). -/
noncomputable def compressedAction (π : HilbertRepresentation.{u, u} A) :
    S →⋆ₙₐ[ℂ] (hereditarySupport A S π →L[ℂ] hereditarySupport A S π) where
  toFun b := (π.ρ b.1).restrict fun ξ _ ↦ apply_mem_hereditarySupport π b ξ
  map_smul' c b := by ext ξ; simp
  map_zero' := by ext ξ; simp
  map_add' b c := by ext ξ; simp
  map_mul' b c := by ext ξ; simp
  map_star' b := by
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun ξ η ↦ ?_
    change inner ℂ (π.ρ (star b.1) ξ.1) η.1 = inner ℂ ξ.1 (π.ρ b.1 η.1)
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- [The compressed operators have dense range on the support](goal). -/
lemma compressedAction_nondegenerate (π : HilbertRepresentation.{u, u} A) :
    (⨆ b : S, LinearMap.range (compressedAction π b).toLinearMap).topologicalClosure = ⊤ := by
  refine top_le_iff.mp fun ξ _ ↦ ?_
  let W := (⨆ b : S, LinearMap.range (compressedAction π b).toLinearMap).topologicalClosure
  have h1 : IsClosed ((W.map (hereditarySupport A S π).subtype : Submodule ℂ π.H) : Set π.H) :=
    (isClosed_hereditarySupport π).isClosedEmbedding_subtypeVal.isClosedMap _
      (Submodule.isClosed_topologicalClosure
        (⨆ b : S, LinearMap.range (compressedAction π b).toLinearMap))
  obtain ⟨ζ, hζ, h3⟩ := hereditarySupport_le π h1 (fun c d η ↦
    ⟨compressedAction π c ⟨_, apply_mem_hereditarySupport π d η⟩,
      Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem c ⟨_, rfl⟩), rfl⟩) ξ.2
  rwa [show ζ = ξ from Subtype.ext h3] at hζ

/-- [A closed subspace of the support invariant under the compressed operators](hyp:hV,hVi) [is
zero or the whole support](goal), when [the subalgebra is stable under two-sided multiplication by
the ambient algebra](hyp:hc) and the ambient representation is irreducible. -/
lemma compressedAction_irreducible (π : IrreducibleHilbertRepresentation.{u, u} A)
    (hc : ∀ b ∈ S, ∀ c ∈ S, ∀ x : A, b * x * c ∈ S)
    (V : Submodule ℂ (hereditarySupport A S π.1))
    (hV : IsClosed (V : Set (hereditarySupport A S π.1)))
    (hVi : ∀ (b : S) (x), x ∈ V → compressedAction π.1 b x ∈ V) : V = ⊥ ∨ V = ⊤ := by
  refine or_iff_not_imp_left.mpr fun hV0 ↦ ?_
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
  have h1 : IsClosed ((V.map (hereditarySupport A S π.1).subtype : Submodule ℂ π.1.H) :
      Set π.1.H) :=
    (isClosed_hereditarySupport π.1).isClosedEmbedding_subtypeVal.isClosedMap _ hV
  refine top_le_iff.mp fun ξ _ ↦ ?_
  obtain ⟨ζ, hζ, h3⟩ := hereditarySupport_le_of_invariant π hc h1 (by
    rintro b _ ⟨x, hx, rfl⟩
    exact ⟨_, hVi b x hx, rfl⟩) v.2 ⟨v, hv, rfl⟩ (fun h ↦ hv0 (Subtype.ext h)) ξ.2
  rwa [show ζ = ξ from Subtype.ext h3] at hζ

/-- For [a subalgebra stable under two-sided multiplication by the ambient algebra](hyp:hc) that
[does not vanish in an irreducible representation](hyp:hne), the [irreducible representation of
the subalgebra on its support](goal). -/
noncomputable def compressedRepresentation (π : IrreducibleHilbertRepresentation.{u, u} A)
    (hc : ∀ b ∈ S, ∀ c ∈ S, ∀ x : A, b * x * c ∈ S) (hne : ∃ b ∈ S, π.1.ρ b ≠ 0) :
    IrreducibleHilbertRepresentation.{u, u} S :=
  ⟨{ H := hereditarySupport A S π.1
     ρ := compressedAction π.1
     nondegenerate := compressedAction_nondegenerate π.1 }, by
      obtain ⟨b, hb, hb0⟩ := hne
      obtain ⟨η, hη⟩ : ∃ η, π.1.ρ b η ≠ 0 := by
        by_contra h1
        push Not at h1
        exact hb0 (ContinuousLinearMap.ext h1)
      exact ⟨⟨_, apply_mem_hereditarySupport π.1 ⟨b, hb⟩ η⟩, 0, fun h ↦
        hη (congrArg Subtype.val h)⟩, compressedAction_irreducible π hc⟩

/-- [The compressed representation corresponds to the ambient one by restriction](goal). -/
lemma compressedRepresentation_corresponds (π : IrreducibleHilbertRepresentation.{u, u} A)
    (hc : ∀ b ∈ S, ∀ c ∈ S, ∀ x : A, b * x * c ∈ S) (hne : ∃ b ∈ S, π.1.ρ b ≠ 0) :
    HereditaryRestrictionCorresponds A S π.1 (compressedRepresentation π hc hne).1 :=
  ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ ↦ rfl⟩

/-- [The kernel of the compressed representation is the kernel of the ambient one, intersected with
the subalgebra](goal). -/
lemma mem_kernel_compressedRepresentation (π : IrreducibleHilbertRepresentation.{u, u} A)
    (hc : ∀ b ∈ S, ∀ c ∈ S, ∀ x : A, b * x * c ∈ S) (hne : ∃ b ∈ S, π.1.ρ b ≠ 0) (b : S) :
    b ∈ (compressedRepresentation π hc hne).1.kernel ↔ b.1 ∈ π.1.kernel := by
  constructor
  · intro h
    refine eq_zero_of_forall_hereditarySupport π.1 b fun ξ hξ ↦ ?_
    exact congrArg Subtype.val (congrArg (fun T : _ →L[ℂ] hereditarySupport A S π.1 ↦ T ⟨ξ, hξ⟩) h)
  · intro h
    refine ContinuousLinearMap.ext fun ξ ↦ Subtype.ext ?_
    exact congrArg (fun T : π.1.H →L[ℂ] π.1.H ↦ T ξ.1) h

omit hS in
/-- [Restriction to a subalgebra is unchanged when the restricted representation is replaced by a
unitarily equivalent one](goal). -/
lemma HereditaryRestrictionCorresponds.congr_right [NonUnitalCStarAlgebra S]
    {π : HilbertRepresentation.{u, u} A} {σ τ : HilbertRepresentation.{u, u} S}
    (h : HereditaryRestrictionCorresponds A S π σ) (hστ : σ.UnitaryEquivalent τ) :
    HereditaryRestrictionCorresponds A S π τ := by
  obtain ⟨U, hU⟩ := h
  obtain ⟨V, hV⟩ := hστ
  refine ⟨V.symm.trans U, fun b ξ ↦ ?_⟩
  have h1 := hU b (V.symm ξ)
  have h2 : V.symm (τ.ρ b ξ) = σ.ρ b (V.symm ξ) := by
    apply V.injective
    rw [hV, V.apply_symm_apply, V.apply_symm_apply]
  change π.ρ b.1 (U (V.symm ξ)).1 = (U (V.symm (τ.ρ b ξ))).1
  rw [h1, h2]

end Compression
end Papers.PedersenFellMooreRanks
