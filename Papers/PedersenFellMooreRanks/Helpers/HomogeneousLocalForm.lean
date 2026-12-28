module
public import Papers.PedersenFellMooreRanks.Helpers.HereditaryDual
public import Papers.LiminaryCharacterization20261113.Helpers.HomogeneousQuotientPatch

/-!
# Strictly positive elements and locally trivial ideals

Two facts about a separable C*-algebra: every closed ideal has a strictly positive element
(Pedersen, *C*-Algebras and Their Automorphism Groups*, §§3.10.5–3.10.6), and near a point where
the representation dimension is constant and finite there is an ideal isomorphic to the
matrix-valued functions on a neighbourhood (Fell, *The structure of algebras of operator fields*
(1961), Theorem 3.2).
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

open Set Filter Topology
open scoped ZeroAtInfty ComplexOrder

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- [Every closed ideal of a separable C*-algebra](hyp:J) [contains a positive element j for which
the hereditary subalgebra of j is the whole ideal](goal). -/
theorem exists_strictlyPositive_mem_ideal [TopologicalSpace.SeparableSpace A]
    (J : ClosedStarIdeal A) :
    ∃ j : A, j ∈ J.ideal ∧ IsPositive A j ∧
      (hereditarySubalgebra A j : Set A) = (J.ideal : Set A) := by
  have : SecondCountableTopology A := UniformSpace.secondCountable_of_separable A
  obtain ⟨h, hpos, hdense⟩ :=
    LiminaryCharacterization20261113.blackadar_separable_dense_sandwich_exists
      (A := idealAsSubalgebra J)
      (inferInstance : TopologicalSpace.SeparableSpace (idealAsSubalgebra J))
  obtain ⟨b, hb⟩ := (isPositive_iff_positive h).mpr hpos
  have hpos' : IsPositive A h.1 := ⟨b.1, congrArg Subtype.val hb⟩
  refine ⟨h.1, h.2, hpos', ?_⟩
  rw [hereditarySubalgebra_carrier A h.1 hpos']
  refine Subset.antisymm (closure_minimal (range_subset_iff.mpr fun x ↦ ?_) J.isClosed)
    fun x hx ↦ ?_
  · exact J.ideal.mul_mem_left _ _ h.2
  · have h1 : (⟨x, hx⟩ : idealAsSubalgebra J) ∈ closure (range fun y ↦ h * y * h) :=
      hdense ▸ mem_univ _
    have h2 := image_closure_subset_closure_image continuous_subtype_val ⟨_, h1, rfl⟩
    refine closure_mono ?_ h2
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y.1, rfl⟩

/-- [A point belongs to an open set V of representation classes](hyp:hV) [if and only if the
ideal of V does not vanish at the point](goal). -/
lemma mem_iff_not_idealOfDualSet_subset {V : Set (AlgebraDual.{u, u} A)} (hV : IsOpen V)
    {t : AlgebraDual.{u, u} A} :
    t ∈ V ↔ ¬ ((idealOfDualSet A V).ideal : Set A) ⊆ algebraKernel t := by
  have h1 : (dualToLiminary A t) ∈ LiminaryCharacterization20261113.idealOpenSet
      (LiminaryCharacterization20261113.idealOfSet (dualToLiminary A '' V)) ↔ t ∈ V := by
    have h2 : IsOpen (dualToLiminary A '' V) := (dualHomeomorphLiminary A).isOpenMap _ hV
    rw [LiminaryCharacterization20261113.idealOpenSet_idealOfSet_eq h2]
    exact (dualToLiminary A).injective.mem_set_image
  rw [← h1, ← algebraKernel_dualToLiminary]
  refine not_iff_not.mpr (forall_congr' fun a ↦ ?_)
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_idealOfDualSet_iff]

/-- For [a homeomorphism](hyp:h) and [a C*-algebra of values](hyp:D), [composition with the
homeomorphism identifies the algebras of functions vanishing at infinity](goal). -/
noncomputable def zeroAtInftyCongr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (D : Type*) [NonUnitalCStarAlgebra D] : C₀(Y, D) ≃⋆ₐ[ℂ] C₀(X, D) where
  toFun f := f.comp ⟨⟨h, h.continuous⟩, h.isClosedEmbedding.tendsto_cocompact⟩
  invFun f := f.comp ⟨⟨h.symm, h.symm.continuous⟩, h.symm.isClosedEmbedding.tendsto_cocompact⟩
  left_inv f := by ext y; exact congrArg f (h.apply_symm_apply y)
  right_inv f := by ext x; exact congrArg f (h.symm_apply_apply x)
  map_mul' f g := rfl
  map_add' f g := rfl
  map_star' f := rfl
  map_smul' c f := rfl

/-- Let [A be separable](hyp:hA), let [W be an open set of representation classes of the same
positive finite dimension n](hyp:hn,hW,hdim) and let [q belong to W](hyp:hq). Then [q has an open
neighbourhood V inside W such that the ideal K of V is isomorphic to the algebra of continuous
n-by-n matrix-valued functions on V vanishing at infinity](goal). -/
theorem exists_locallyTrivial_ideal (hA : TopologicalSpace.SeparableSpace A) {n : ℕ} (hn : 0 < n)
    {q : AlgebraDual.{u, u} A} {W : Set (AlgebraDual.{u, u} A)} (hW : IsOpen W) (hq : q ∈ W)
    (hdim : ∀ r ∈ W, algebraDimension A r = (n : ℕ∞)) :
    ∃ (V : Set (AlgebraDual.{u, u} A)) (K : ClosedStarIdeal A),
      IsOpen V ∧ q ∈ V ∧ V ⊆ W ∧ V = {r | ¬ (K.ideal : Set A) ⊆ algebraKernel r} ∧
      Nonempty (idealAsSubalgebra K ≃⋆ₐ[ℂ] C₀(V, CStarMatrix (Fin n) (Fin n) ℂ)) := by
  let W' : Set (LiminaryCharacterization20261113.Spectrum A) := dualToLiminary A '' W
  have hW' : IsOpen W' := (dualHomeomorphLiminary A).isOpenMap _ hW
  let I := LiminaryCharacterization20261113.idealOfSet W'
  have hI : IsClosed (I : Set A) := LiminaryCharacterization20261113.idealOfSet_isClosed W'
  have hIW : LiminaryCharacterization20261113.idealOpenSet I = W' :=
    LiminaryCharacterization20261113.idealOpenSet_idealOfSet_eq hW'
  let J : LiminaryCharacterization20261113.ClosedIdeal A := ⟨I, hI⟩
  let e := LiminaryCharacterization20261113.Helpers.idealDualHomeomorph I hI
  have hhom : LiminaryCharacterization20261113.IsHomogeneous
      (LiminaryCharacterization20261113.closedIdealAlgebra J) n := by
    intro r
    have h1 : (e r).1 ∈ W' := hIW ▸ (e r).2
    obtain ⟨x, hx, h2⟩ := h1
    change LiminaryCharacterization20261113.Helpers.representationDimension r = (n : ℕ∞)
    rw [← LiminaryCharacterization20261113.Helpers.representationDimension_idealDualHomeomorph
      I hI r]
    change LiminaryCharacterization20261113.dimensionWeight A (e r).1 = _
    rw [← h2, representationDimension_dualToLiminary]
    exact hdim x hx
  obtain ⟨z, V', hz, hV', hzV, ⟨φ⟩⟩ :=
    LiminaryCharacterization20261113.homogeneous_ideal_local_matrix_patch hA J
      (t := dualToLiminary A q) (hIW ▸ ⟨q, hq, rfl⟩) n hn hhom
  -- The neighbourhood in the dual of A and its ideal.
  let ι : LiminaryCharacterization20261113.Spectrum
      (LiminaryCharacterization20261113.closedIdealAlgebra J) → AlgebraDual.{u, u} A :=
    fun r ↦ (dualHomeomorphLiminary A).symm (e r).1
  have hι : IsOpenEmbedding ι := (dualHomeomorphLiminary A).symm.isOpenEmbedding.comp
    (((LiminaryCharacterization20261113.isOpen_idealOpenSet I).isOpenEmbedding_subtypeVal).comp
      e.isOpenEmbedding)
  have hιe (r) : dualToLiminary A (ι r) = (e r).1 := Equiv.apply_symm_apply (dualToLiminary A) _
  have hιW (r) : ι r ∈ W := by
    obtain ⟨x, hx, h2⟩ : (e r).1 ∈ W' := hIW ▸ (e r).2
    rwa [show ι r = x from (dualToLiminary A).injective ((hιe r).trans h2.symm)]
  have hιq : ι z = q := (dualToLiminary A).injective ((hιe z).trans hz)
  -- An element of I vanishes at a class of representations of I exactly if it does so at its
  -- extension.
  have hker (r) (b : LiminaryCharacterization20261113.closedIdealAlgebra J) :
      b.1 ∈ algebraKernel (ι r) ↔
        b ∈ LiminaryCharacterization20261113.Helpers.algebraKernel r := by
    rw [← algebraKernel_dualToLiminary, hιe]
    have h1 :=
      LiminaryCharacterization20261113.Helpers.idealExtensionDualMap_preimage_idealKernelOpen I hI b
    exact not_iff_not.mp (Set.ext_iff.mp h1 r)
  let V := ι '' V'
  let K := idealOfDualSet A V
  have hKmem (a : A) : a ∈ K.ideal ↔ ∀ t ∉ V, a ∈ algebraKernel t :=
    Set.ext_iff.mp (Classical.choose_spec (idealOfDualSet_exists A V)) a
  have hVo : IsOpen V := hι.isOpenMap _ hV'
  have hVW : V ⊆ W := by
    rintro _ ⟨r, -, rfl⟩
    exact hιW r
  have hKI (a : A) (ha : a ∈ K.ideal) : a ∈ I := by
    refine LiminaryCharacterization20261113.Helpers.mem_idealOfSet_of_forall fun t ht ↦ ?_
    have h1 := (hKmem a).mp ha ((dualToLiminary A).symm t) fun h2 ↦
      ht ⟨_, hVW h2, Equiv.apply_symm_apply _ _⟩
    rwa [← algebraKernel_dualToLiminary, Equiv.apply_symm_apply,
      LiminaryCharacterization20261113.Helpers.algebraKernel_eq_kernel_out] at h1
  have hKV (b : LiminaryCharacterization20261113.closedIdealAlgebra J) :
      b.1 ∈ K.ideal ↔ b ∈ LiminaryCharacterization20261113.idealOfSet V' := by
    constructor
    · intro h
      refine LiminaryCharacterization20261113.Helpers.mem_idealOfSet_of_forall fun r hr ↦ ?_
      have h1 := (hker r b).mp ((hKmem _).mp h _ fun h2 ↦
        hr (hι.injective.mem_set_image.mp h2))
      rwa [LiminaryCharacterization20261113.Helpers.algebraKernel_eq_kernel_out] at h1
    · intro h
      refine (hKmem _).mpr fun t ht ↦ ?_
      by_cases htW : t ∈ W
      · have h1 : dualToLiminary A t ∈ LiminaryCharacterization20261113.idealOpenSet I :=
          hIW ▸ ⟨t, htW, rfl⟩
        let r := e.symm ⟨_, h1⟩
        have hr : ι r = t := (dualToLiminary A).injective
          ((hιe r).trans (congrArg Subtype.val (e.apply_symm_apply _)))
        rw [← hr]
        refine (hker r b).mpr ?_
        exact LiminaryCharacterization20261113.idealOfSet_le_algebraKernel_of_not_mem _
          (fun h2 ↦ ht (hr ▸ ⟨r, h2, rfl⟩)) h
      · rw [← algebraKernel_dualToLiminary]
        exact LiminaryCharacterization20261113.idealOfSet_le_algebraKernel_of_not_mem _
          (fun h2 ↦ htW ((dualToLiminary A).injective.mem_set_image.mp h2)) b.2
  let ψ : idealAsSubalgebra K ≃⋆ₐ[ℂ] LiminaryCharacterization20261113.Helpers.idealSubalgebra
      (LiminaryCharacterization20261113.idealOfSet V')
      (LiminaryCharacterization20261113.idealOfSet_isClosed V') :=
    { toFun := fun a ↦ ⟨⟨a.1, hKI a.1 a.2⟩, (hKV _).mp a.2⟩
      invFun := fun b ↦ ⟨b.1.1, (hKV _).mpr b.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_star' := fun _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨V, K, hVo, ⟨z, hzV, hιq⟩, hVW, ?_, ⟨(ψ.trans φ).trans
    (zeroAtInftyCongr (hι.isEmbedding.homeomorphImage V').symm _)⟩⟩
  exact Set.ext fun t ↦ mem_iff_not_idealOfDualSet_subset hVo

end Papers.PedersenFellMooreRanks
