module
public import Papers.PedersenFellMooreRanks.Helpers.HereditaryRepresentations
public import Papers.LiminaryCharacterization20261113.Helpers.Sections

/-!
# The dual of the hereditary subalgebra of a local section

The dual of the hereditary subalgebra attached to a positive local section is the domain of the
section, a representation of the ambient algebra corresponding to its restriction (Murphy,
*C*-Algebras and Operator Theory* (1990), Theorem 5.5.5).
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

open Set Filter Topology

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- [Two points of the dual of a type I C*-algebra](hyp:hA) that [have the same
kernel](hyp:h) [are equal](goal). -/
lemma eq_of_algebraKernel_eq (hA : IsTypeIAlgebra A) {t s : AlgebraDual.{u, u} A}
    (h : algebraKernel t = algebraKernel s) : t = s := by
  have := LiminaryCharacterization20261113.spectrum_t0Space (isTypeI_iff_isTypeIAlgebra.mpr hA)
  refine (dualToLiminary A).injective (Inseparable.eq ?_)
  refine (LiminaryCharacterization20261113.Helpers.primitiveKernelMap_isInducing.inseparable_iff).mp
    (.of_eq (Subtype.ext ?_))
  change LiminaryCharacterization20261113.Helpers.algebraKernel _ =
    LiminaryCharacterization20261113.Helpers.algebraKernel _
  rw [algebraKernel_dualToLiminary, algebraKernel_dualToLiminary, h]

/-- [The two papers attach the same ideal to a set of representation classes](goal). -/
lemma mem_idealOfDualSet_iff (U : Set (AlgebraDual.{u, u} A)) (a : A) :
    a ∈ (idealOfDualSet A U).ideal ↔
      a ∈ LiminaryCharacterization20261113.idealOfSet (dualToLiminary A '' U) := by
  have h1 := Set.ext_iff.mp (Classical.choose_spec (idealOfDualSet_exists A U)) a
  refine h1.trans ⟨fun h ↦ ?_, fun h t ht ↦ ?_⟩
  · refine LiminaryCharacterization20261113.Helpers.mem_idealOfSet_of_forall fun t ht ↦ ?_
    have h2 := h ((dualToLiminary A).symm t) fun h3 ↦ ht ⟨_, h3, Equiv.apply_symm_apply _ _⟩
    rwa [← algebraKernel_dualToLiminary, Equiv.apply_symm_apply,
      LiminaryCharacterization20261113.Helpers.algebraKernel_eq_kernel_out] at h2
  · rw [← algebraKernel_dualToLiminary]
    exact LiminaryCharacterization20261113.idealOfSet_le_algebraKernel_of_not_mem _
      (fun h3 ↦ ht ((dualToLiminary A).injective.mem_set_image.mp h3)) h

variable {t : AlgebraDual.{u, u} A} (s : PositiveLocalSection A t)

/-- [The element of a local section is positive](goal). -/
lemma PositiveLocalSection.isPositive_element : IsPositive A s.element := s.data.1.2.2

/-- [The element of a local section has positive finite rank on the domain of the
section](goal). -/
lemma PositiveLocalSection.rank_pos_lt_top {x : AlgebraDual.{u, u} A} (hx : x ∈ s.U) :
    0 < positiveElementRank A s.element s.isPositive_element x ∧
      positiveElementRank A s.element s.isPositive_element x < ⊤ :=
  s.data.2.2.2.1 x hx

/-- [The two papers attach the same hereditary subalgebra to a local section](goal). -/
lemma localSectionSubalgebra_eq :
    localSectionSubalgebra A s = LiminaryCharacterization20261113.sectionHereditaryAlgebra
      (dualToLiminary A '' s.U) s.element := by
  refine SetLike.coe_injective (Set.ext fun a ↦ and_congr (mem_idealOfDualSet_iff s.U a) ?_)
  exact SetLike.ext_iff.mp (hereditarySubalgebra_eq_hereditaryAlgebra s.isPositive_element) a

/-- [A positive local section is a local section in the sense of the liminary paper](goal). -/
lemma PositiveLocalSection.toLiminary :
    LiminaryCharacterization20261113.LocalSection A (dualToLiminary A t)
      (dualToLiminary A '' s.U) s.element where
  neighborhood := ⟨(dualHomeomorphLiminary A).isOpenMap _ s.data.2.1, ⟨t, s.data.2.2.1, rfl⟩⟩
  positive := (isPositive_iff_positive _).mp s.isPositive_element
  finiteSupport := by
    rintro _ ⟨x, hx, rfl⟩
    rw [elementWeight_dualToLiminary _ s.isPositive_element]
    exact s.rank_pos_lt_top hx

/-- [Every irreducible representation of the subalgebra of a local section is finite-dimensional,
and the dual of the subalgebra is homeomorphic to the domain of the section in a way that preserves
kernels](goal). -/
theorem exists_sectionDualHomeomorph :
    IsPreliminaryAlgebra (localSectionSubalgebra A s) ∧
      ∃ e : AlgebraDual.{u, u} (localSectionSubalgebra A s) ≃ₜ s.U,
        ∀ q b, b ∈ algebraKernel q ↔ b.1 ∈ algebraKernel (e q).1 := by
  obtain ⟨hpre, e, he, -⟩ := LiminaryCharacterization20261113.hereditary_section
    s.algebra_domain.1 (isTypeI_iff_isTypeIAlgebra.mpr s.algebra_domain.2) s.toLiminary
  have key : ∀ (S T : NonUnitalStarSubalgebra ℂ A) [IsClosed (S : Set A)]
      [IsClosed (T : Set A)], T = S →
      (IsPreliminaryAlgebra S ∧
        ∃ e : LiminaryCharacterization20261113.Spectrum S ≃ₜ (dualToLiminary A '' s.U),
          ∀ (x : (dualToLiminary A '' s.U)) (b : S),
            b ∈ LiminaryCharacterization20261113.Helpers.algebraKernel (e.symm x) ↔
              (b : A) ∈ LiminaryCharacterization20261113.Helpers.algebraKernel x.1) →
      IsPreliminaryAlgebra T ∧
        ∃ e : LiminaryCharacterization20261113.Spectrum T ≃ₜ (dualToLiminary A '' s.U),
          ∀ (x : (dualToLiminary A '' s.U)) (b : T),
            b ∈ LiminaryCharacterization20261113.Helpers.algebraKernel (e.symm x) ↔
              (b : A) ∈ LiminaryCharacterization20261113.Helpers.algebraKernel x.1 := by
    rintro S _ _ _ rfl h
    exact h
  have : IsClosed (LiminaryCharacterization20261113.sectionHereditaryAlgebra
      (dualToLiminary A '' s.U) s.element : Set A) :=
    LiminaryCharacterization20261113.sectionHereditaryAlgebra_isClosed _ _
  obtain ⟨hpre', e', he'⟩ := key _ _ (localSectionSubalgebra_eq s)
    ⟨finiteWeight_iff_isPreliminaryAlgebra.mp hpre.2, e, he⟩
  let h := (dualHomeomorphLiminary.{u, u} A).image s.U
  refine ⟨hpre', (dualHomeomorphLiminary.{u, u} _).trans (e'.trans h.symm), fun q b ↦ ?_⟩
  have h1 := he' (e' (dualToLiminary _ q)) b
  rw [e'.symm_apply_apply, algebraKernel_dualToLiminary] at h1
  refine h1.trans ?_
  have h2 : dualToLiminary A (h.symm (e' (dualToLiminary _ q))).1 =
      (e' (dualToLiminary _ q)).1 :=
    congrArg Subtype.val (h.apply_symm_apply (e' (dualToLiminary _ q)))
  rw [← h2, algebraKernel_dualToLiminary]
  rfl

/-- [The subalgebra of a local section is stable under two-sided multiplication by the ambient
algebra](goal). -/
lemma localSectionSubalgebra_corner : ∀ b ∈ localSectionSubalgebra A s,
    ∀ c ∈ localSectionSubalgebra A s, ∀ x : A, b * x * c ∈ localSectionSubalgebra A s :=
  fun _ hb _ hc x ↦ ⟨(idealOfDualSet A s.U).ideal.mul_mem_left _ _ hc.1,
    hereditarySubalgebra_corner s.isPositive_element hb.2 hc.2 x⟩

/-- For [a kernel-preserving homeomorphism between the dual of the subalgebra of a local section
and the domain of the section](hyp:e,he) and [an irreducible representation π of the class
e(q)](hyp:hπ), [π does not vanish on the subalgebra](goal). -/
lemma exists_ne_zero_of_sectionDual
    {e : AlgebraDual.{u, u} (localSectionSubalgebra A s) ≃ₜ s.U}
    (he : ∀ q b, b ∈ algebraKernel q ↔ b.1 ∈ algebraKernel (e q).1)
    {q : AlgebraDual.{u, u} (localSectionSubalgebra A s)}
    {π : IrreducibleHilbertRepresentation.{u, u} A} (hπ : Quotient.mk _ π = (e q).1) :
    ∃ b ∈ localSectionSubalgebra A s, π.1.ρ b ≠ 0 := by
  induction q using Quotient.inductionOn with
  | h σ =>
    obtain ⟨b, hb⟩ :=
      LiminaryCharacterization20261113.Helpers.HilbertRepresentation.exists_nonzero_action
        σ.toLiminary
    refine ⟨b.1, b.2, fun h ↦ hb ?_⟩
    have h1 := (he (Quotient.mk _ σ) b).mpr
    rw [← hπ] at h1
    exact h1 h

/-- Under [a kernel-preserving homeomorphism between the dual of the subalgebra of a local section
and the domain of the section](hyp:e,he), [an irreducible representation π of the class
e(q)](hyp:hπ) [restricts to every representation σ of the class q](goal). -/
theorem restrictionCorresponds_of_sectionDual
    {e : AlgebraDual.{u, u} (localSectionSubalgebra A s) ≃ₜ s.U}
    (hpre : IsPreliminaryAlgebra (localSectionSubalgebra A s))
    (he : ∀ q b, b ∈ algebraKernel q ↔ b.1 ∈ algebraKernel (e q).1)
    {q : AlgebraDual.{u, u} (localSectionSubalgebra A s)}
    {π : IrreducibleHilbertRepresentation.{u, u} A} (hπ : Quotient.mk _ π = (e q).1)
    {σ : IrreducibleHilbertRepresentation.{u, u} (localSectionSubalgebra A s)}
    (hσ : Quotient.mk _ σ = q) :
    HereditaryRestrictionCorresponds A (localSectionSubalgebra A s) π.1 σ.1 := by
  have hne := exists_ne_zero_of_sectionDual s he hπ
  let τ := compressedRepresentation π (localSectionSubalgebra_corner s) hne
  refine (compressedRepresentation_corresponds π (localSectionSubalgebra_corner s)
    hne).congr_right (@Quotient.exact _ (irreducibleRepresentationSetoid _) τ σ ?_)
  refine eq_of_algebraKernel_eq (blackadar_finiteIrreducibles_are_liminal hpre)
    (Set.ext fun b ↦ ?_)
  rw [hσ, he q b, ← hπ]
  exact mem_kernel_compressedRepresentation π (localSectionSubalgebra_corner s) hne b

/-- [The vectors π(b)ξ, for b in the subalgebra of a local section, span a closed
subspace](goal) when [the class of π lies in the domain of the section](hyp:hπ): the operator of
the section element has finite rank there. -/
theorem isClosed_hereditaryAlgebraicSupport (π : IrreducibleHilbertRepresentation.{u, u} A)
    (hπ : Assumptions.pin_25 A s π) :
    IsClosed (hereditaryAlgebraicSupport A (localSectionSubalgebra A s) π.1 : Set π.1.H) := by
  classical
  have h1 := (s.rank_pos_lt_top hπ).2
  rw [positiveElementRank_eq, HilbertRepresentation.closedRangeDimension,
    HilbertRepresentation.hilbertDimension] at h1
  have h2 : FiniteDimensional ℂ
      (LinearMap.range (π.1.ρ s.element).toLinearMap).topologicalClosure := by
    by_contra h
    rw [if_neg h] at h1
    exact lt_irrefl _ h1
  have h3 : hereditaryAlgebraicSupport A (localSectionSubalgebra A s) π.1 ≤
      (LinearMap.range (π.1.ρ s.element).toLinearMap).topologicalClosure := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, η, rfl⟩
    have hb : b.1 ∈ hereditarySubalgebra A s.element := b.2.2
    rw [hereditarySubalgebra_eq_hereditaryAlgebra s.isPositive_element] at hb
    exact LiminaryCharacterization20261113.hereditaryAlgebra_represented_closedRange_le
      π.toLiminary ((isPositive_iff_positive _).mp s.isPositive_element) hb
      (Submodule.le_topologicalClosure _ ⟨η, rfl⟩)
  have := Submodule.finiteDimensional_of_le h3
  exact Submodule.closed_of_finiteDimensional _

end Papers.PedersenFellMooreRanks
