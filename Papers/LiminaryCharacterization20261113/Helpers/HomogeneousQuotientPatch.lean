module

public import Papers.LiminaryCharacterization20261113.Helpers.Sections
public import Papers.LiminaryCharacterization20261113.Helpers.HomogeneousLocalTriviality

/-! # Homogeneous neighborhoods in a dimension-derivative quotient

The point's stratum supplies a constant finite dimension neighborhood in the
closed derivative. Its quotient ideal is homogeneous, so the local structure
gate supplies a matrix-field chart before the rank-one element is chosen.
-/

public section

universe u v

namespace Papers.LiminaryCharacterization20261113

open Set Helpers
open scoped Topology ZeroAtInfty ComplexOrder

/-- If [X with weight w satisfies the preliminary-space assumptions](hyp:hX), then
[every point x belongs to the weight stratum indexed by its point order](goal). -/
-- @node: mem_weightStratum_pointOrder_of_preliminary
lemma mem_weightStratum_pointOrder_of_preliminary {X : Type v} [TopologicalSpace X]
    (w : X → ℕ∞) (hX : PreliminarySpace X w) (x : X) :
    x ∈ weightStratum w (pointOrder w x) := by
  obtain ⟨α, _, hα⟩ := weightDerivative_exhausts_countable w hX
  obtain ⟨β, _, hxβ⟩ := exists_stratum_of_notMem_derivative w α x (by simp [hα])
  rw [pointOrder_eq_of_mem_stratum w hxβ]
  exact hxβ

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- If [A is separable](hyp:hSep) and [the ideal I is closed](hyp:hI), then
[the quotient of A by I is separable](goal). -/
-- @node: separability_closedIdealQuotient
lemma separability_closedIdealQuotient (hSep : Separability A)
    (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A)) :
    Separability (ClosedIdealQuotient I hI) := by
  have : TopologicalSpace.SeparableSpace A := hSep
  exact (closedIdealQuotientMap_surjective I hI).denseRange.separableSpace
    (closedIdealSubmodule I hI).continuous_mkQ

/-- If [C is a closed subset of the spectrum of A](hyp:hC), then [the canonical
identification of the spectrum of the quotient by the ideal associated with the
complement of C with C preserves representation dimension at every point q](goal). -/
-- @node: dimensionWeight_spectrum_quotient_homeomorph_closed
lemma dimensionWeight_spectrum_quotient_homeomorph_closed
    (C : Set (Spectrum A)) (hC : IsClosed C)
    (q : Spectrum (ClosedIdealQuotient (idealOfSet Cᶜ) (idealOfSet_isClosed Cᶜ))) :
    dimensionWeight A (spectrum_quotient_homeomorph_closed C hC q).1 =
      dimensionWeight (ClosedIdealQuotient (idealOfSet Cᶜ) (idealOfSet_isClosed Cᶜ)) q := by
  exact representationDimension_quotientDualHomeomorph _ _ q

/-- If [t lies in the α-th stratum of representation dimension](hyp:ht) and
[its representation dimension is finite](hyp:hfinite), then [in the quotient
corresponding to the α-th dimension derivative there are a spectrum point q,
a positive integer n, and a closed ideal J such that q corresponds to t, J acts
nontrivially at q, and J is n-homogeneous](goal). -/
-- @node: homogeneous_quotient_ideal_at_stratum
lemma homogeneous_quotient_ideal_at_stratum (α : Ordinal.{u + 1})
    {t : Spectrum A} (ht : t ∈ weightStratum (dimensionWeight A) α)
    (hfinite : dimensionWeight A t ≠ ⊤) :
    let F := weightDerivative (dimensionWeight A) α
    let Q := ClosedIdealQuotient (idealOfSet Fᶜ) (idealOfSet_isClosed Fᶜ)
    let e := spectrum_quotient_homeomorph_closed F (weightDerivative_isClosed _ α)
    ∃ (q : Spectrum Q) (n : ℕ) (J : ClosedIdeal Q),
      (e q).1 = t ∧ 1 ≤ n ∧ q ∈ idealOpenSet J.1 ∧
        IsHomogeneous (closedIdealAlgebra J) n := by
  classical
  dsimp only
  let F := weightDerivative (dimensionWeight A) α
  let Q := ClosedIdealQuotient (idealOfSet Fᶜ) (idealOfSet_isClosed Fᶜ)
  let e := spectrum_quotient_homeomorph_closed F (weightDerivative_isClosed _ α)
  let q : Spectrum Q := e.symm ⟨t, ht.1⟩
  have heq : (e q).1 = t := congrArg Subtype.val (e.apply_symm_apply _)
  have hlocal : t ∈ localConstancyLocus (dimensionWeight A) F := by
    rw [← weightStratum_eq_localConstancyLocus]
    exact ht
  obtain ⟨_, O, hO, htO, hconstant⟩ := (localConstancyLocus_iff _ _ _).mp hlocal
  let W : Set (Spectrum Q) := e ⁻¹' (Subtype.val ⁻¹' O)
  have hW : IsOpen W := by
    exact (hO.preimage continuous_subtype_val).preimage e.continuous
  have hqW : q ∈ W := by
    change (e q).1 ∈ O
    rwa [heq]
  let n := (dimensionWeight A t).toNat
  have hn : dimensionWeight A t = (n : ℕ∞) := (ENat.natCast_toNat hfinite).symm
  have hnpos : 1 ≤ n := by
    have hp := dimensionWeight_pos (A := A) t
    rw [hn] at hp
    have : 0 < n := by exact_mod_cast hp
    omega
  let J : ClosedIdeal Q := ⟨idealOfSet W, idealOfSet_isClosed W⟩
  have hJ : idealOpenSet J.1 = W := idealOpenSet_idealOfSet_eq hW
  refine ⟨q, n, J, heq, hnpos, ?_, ?_⟩
  · rwa [hJ]
  · intro s
    have hsW : (idealDualHomeomorph J.1 J.2 s).1 ∈ W := by
      rw [← hJ]
      exact (idealDualHomeomorph J.1 J.2 s).2
    change representationDimension s = (n : ℕ∞)
    rw [← representationDimension_idealDualHomeomorph J.1 J.2 s]
    change dimensionWeight Q (idealDualHomeomorph J.1 J.2 s).1 = (n : ℕ∞)
    rw [← dimensionWeight_spectrum_quotient_homeomorph_closed F
      (weightDerivative_isClosed _ α)]
    exact (hconstant _ ⟨hsW, (e _).2⟩).trans hn

/-- Suppose [A is separable](hyp:hSep), [the closed ideal J acts nontrivially at t](hyp:ht), [n is
at least one](hyp:hn), and [J is n-homogeneous](hyp:hhom). Then [there are a spectrum point z of J
corresponding to t and an open neighborhood V of z such that the ideal associated with V is
isomorphic, as a complex star algebra, to the continuous n-by-n matrix-valued functions on V that
vanish at infinity](goal). -/
-- @node: homogeneous_ideal_local_matrix_patch
lemma homogeneous_ideal_local_matrix_patch (hSep : Separability A)
    (J : ClosedIdeal A) {t : Spectrum A} (ht : t ∈ idealOpenSet J.1)
    (n : ℕ) (hn : 1 ≤ n) (hhom : IsHomogeneous (closedIdealAlgebra J) n) :
    ∃ (z : Spectrum (closedIdealAlgebra J)) (V : Set (Spectrum (closedIdealAlgebra J))),
      (idealDualHomeomorph J.1 J.2 z).1 = t ∧ IsOpen V ∧ z ∈ V ∧
        Nonempty ((idealSubalgebra (idealOfSet V) (idealOfSet_isClosed V)) ≃⋆ₐ[ℂ]
          C₀(V, CStarMatrix (Fin n) (Fin n) ℂ)) := by
  have : TopologicalSpace.SeparableSpace A := hSep
  have : SecondCountableTopology A := inferInstance
  have hSepJ : Separability (closedIdealAlgebra J) :=
    (inferInstance : TopologicalSpace.SeparableSpace (closedIdealAlgebra J))
  let z := (idealDualHomeomorph J.1 J.2).symm ⟨t, ht⟩
  obtain ⟨V, hV, hzV, _, hchart⟩ :=
    fellHomogeneousLocalTriviality (closedIdealAlgebra J) inferInstance hSepJ n hn hhom z univ
      isOpen_univ (mem_univ z)
  exact ⟨z, V, congrArg Subtype.val ((idealDualHomeomorph J.1 J.2).apply_symm_apply _),
    hV, hzV, hchart⟩

end Papers.LiminaryCharacterization20261113
