module
public import Papers.PedersenFellMooreRanks.Helpers.TraceMaximum
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.MooreGroups

/-!
# Kernels of finite-dimensional representations of Moore groups

Let G be a locally compact group whose irreducible unitary representations are finite-dimensional.
By Robertson's theorem G has an open normal subgroup F of finite index such that the closure D of
its commutator subgroup is compact. For every element g ≠ 1 we choose a continuous homomorphism to a
finite-dimensional unitary group that does not vanish at g. The intersections of D with the common
kernels of finitely many of these homomorphisms are compact normal subgroups with trivial
intersection, and the quotients by them have open subgroups of finite index whose quotients by their
centres are compact.
-/

@[expose] public section

universe u v

namespace Papers.PedersenFellMooreRanks

open Set Filter Topology
open scoped InnerProductSpace

/-- A continuous homomorphism from a topological group to the unitary group of a finite-dimensional
Hilbert space. -/
structure FiniteUnitaryHom (G : Type u) [Group G] [TopologicalSpace G] where
  H : Type u
  [instNormedAddCommGroup : NormedAddCommGroup H]
  [instInnerProductSpace : InnerProductSpace ℂ H]
  [instCompleteSpace : CompleteSpace H]
  [instFiniteDimensional : FiniteDimensional ℂ H]
  hom : G →* unitary (H →L[ℂ] H)
  continuous_hom : Continuous hom

attribute [instance] FiniteUnitaryHom.instNormedAddCommGroup
  FiniteUnitaryHom.instInnerProductSpace FiniteUnitaryHom.instCompleteSpace
  FiniteUnitaryHom.instFiniteDimensional

section Trace

variable {ι : Type v} [Fintype ι] (H : ι → Type u) [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)] [∀ i, FiniteDimensional ℂ (H i)]

/-- [The bounded operators on a finite-dimensional space form a proper space](goal). -/
instance properSpace_operators (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] : ProperSpace (V →L[ℂ] V) :=
  FiniteDimensional.proper ℂ (V →L[ℂ] V)

/-- [The unitary group of a finite product of algebras of operators on finite-dimensional Hilbert
spaces is compact](goal). -/
instance compactSpace_unitary : CompactSpace (unitary (∀ i, H i →L[ℂ] H i)) := by
  refine isCompact_iff_compactSpace.mp
    (Metric.isCompact_of_isClosed_isBounded isClosed_unitary ?_)
  refine isBounded_iff_forall_norm_le.mpr ⟨1, fun A hA ↦ ?_⟩
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  have hAi : A i ∈ unitary (H i →L[ℂ] H i) := by
    obtain ⟨h1, h2⟩ := Unitary.mem_iff.mp hA
    exact Unitary.mem_iff.mpr ⟨congrFun h1 i, congrFun h2 i⟩
  exact (A i).opNorm_le_bound zero_le_one fun v ↦ by
    rw [one_mul, (A i).norm_map_of_mem_unitary hAi v]

/-- The [sum of the real parts of the traces](goal) of a finite family of operators on
finite-dimensional Hilbert spaces, as a continuous linear functional. -/
noncomputable def realTrace : (∀ i, H i →L[ℂ] H i) →L[ℝ] ℝ :=
  haveI : FiniteDimensional ℝ (∀ i, H i →L[ℂ] H i) := .of_locallyCompactSpace ℝ
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ ∑ i, (LinearMap.trace ℂ (H i) (a i).toLinearMap).re
      map_add' := fun a b ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun r a ↦ by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : ((r • a) i).toLinearMap = (r : ℂ) • (a i).toLinearMap := by
          ext x
          simp
        rw [h1, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
        rfl }

omit [∀ i, CompleteSpace (H i)] in
lemma realTrace_apply (a : ∀ i, H i →L[ℂ] H i) :
    realTrace H a = ∑ i, (LinearMap.trace ℂ (H i) (a i).toLinearMap).re := rfl

omit [∀ i, CompleteSpace (H i)] in
/-- [The trace of a family of operators, written with orthonormal bases](goal). -/
lemma realTrace_eq_sum_inner (a : ∀ i, H i →L[ℂ] H i) :
    realTrace H a = ∑ i, ∑ j, (⟪stdOrthonormalBasis ℂ (H i) j,
      a i (stdOrthonormalBasis ℂ (H i) j)⟫_ℂ).re := by
  rw [realTrace_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ (H i)), Complex.re_sum]
  rfl

/-- [The real part of the trace does not change under the adjoint](goal). -/
lemma realTrace_star (a : ∀ i, H i →L[ℂ] H i) : realTrace H (star a) = realTrace H a := by
  rw [realTrace_eq_sum_inner, realTrace_eq_sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change (⟪_, star (a i) _⟫_ℂ).re = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact inner_re_symm (𝕜 := ℂ) _ _

/-- [The trace is positive on the elements a*a with a different from zero](goal). -/
lemma realTrace_star_mul_self_pos {a : ∀ i, H i →L[ℂ] H i} (ha : a ≠ 0) :
    0 < realTrace H (star a * a) := by
  have h1 : realTrace H (star a * a) =
      ∑ i, ∑ j, ‖a i (stdOrthonormalBasis ℂ (H i) j)‖ ^ 2 := by
    rw [realTrace_eq_sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change (⟪_, star (a i) (a i _)⟫_ℂ).re = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [h1]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  obtain ⟨j, hj⟩ : ∃ j, a i (stdOrthonormalBasis ℂ (H i) j) ≠ 0 := by
    by_contra! hcon
    refine hi (ContinuousLinearMap.coe_injective ((stdOrthonormalBasis ℂ (H i)).toBasis.ext ?_))
    intro j
    simpa using hcon j
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity)
    ⟨i, Finset.mem_univ i, ?_⟩
  exact Finset.sum_pos' (fun j _ ↦ by positivity) ⟨j, Finset.mem_univ j, by positivity⟩

omit [∀ i, CompleteSpace (H i)] in
/-- [The trace of a product does not depend on the order of the factors](goal). -/
lemma realTrace_mul_comm (a b : ∀ i, H i →L[ℂ] H i) :
    realTrace H (a * b) = realTrace H (b * a) := by
  rw [realTrace_apply, realTrace_apply]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg Complex.re ?_
  exact LinearMap.trace_mul_comm ℂ (a i).toLinearMap (b i).toLinearMap

end Trace

section Kernels

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For [a finite family of continuous homomorphisms to finite-dimensional unitary groups](hyp:R),
the [homomorphism to the unitary group of the product algebra](goal). -/
noncomputable def productUnitaryHom {ι : Type v} (R : ι → FiniteUnitaryHom G) :
    G →* unitary (∀ i, (R i).H →L[ℂ] (R i).H) where
  toFun g := ⟨fun i ↦ (R i).hom g, Unitary.mem_iff.mpr
    ⟨funext fun i ↦ Unitary.coe_star_mul_self ((R i).hom g),
      funext fun i ↦ Unitary.coe_mul_star_self ((R i).hom g)⟩⟩
  map_one' := Subtype.ext (funext fun i ↦ congrArg Subtype.val (map_one (R i).hom))
  map_mul' g h := Subtype.ext (funext fun i ↦ congrArg Subtype.val (map_mul (R i).hom g h))

omit [IsTopologicalGroup G] in
/-- [An element is in the kernel of the product homomorphism exactly when it is in the kernel of
each of its components](goal). -/
lemma mem_ker_productUnitaryHom {ι : Type v} (R : ι → FiniteUnitaryHom G) (g : G) :
    g ∈ (productUnitaryHom R).ker ↔ ∀ i, (R i).hom g = 1 := by
  rw [MonoidHom.mem_ker]
  refine ⟨fun h i ↦ Subtype.ext (congrFun (congrArg Subtype.val h) i), fun h ↦ ?_⟩
  exact Subtype.ext (funext fun i ↦ congrArg Subtype.val (h i))

omit [IsTopologicalGroup G] in
/-- [The product homomorphism is continuous](goal). -/
lemma continuous_productUnitaryHom {ι : Type v} (R : ι → FiniteUnitaryHom G) :
    Continuous (productUnitaryHom R) :=
  (continuous_pi fun i ↦ continuous_subtype_val.comp (R i).continuous_hom).subtype_mk _

/-- [Every element g ≠ 1](hyp:hg) of [a locally compact group whose irreducible unitary
representations are finite-dimensional](hyp:hG) [is mapped to an element different from 1 by some
continuous homomorphism to a finite-dimensional unitary group](goal). -/
theorem exists_finiteUnitaryHom_ne_one [LocallyCompactSpace G] [T2Space G] (hG : IsMooreGroup G)
    {g : G} (hg : g ≠ 1) : ∃ R : FiniteUnitaryHom G, R.hom g ≠ 1 := by
  obtain ⟨V, _, _, _, ρ, hρ, hirr, hne⟩ :=
    Toolkit.Tricks.Topology.exists_irreducible_unitary_separating g hg
  have : FiniteDimensional ℂ V :=
    (Toolkit.Tricks.Topology.legacy_isMoore_iff_paper_isMoore.mpr hG) V ρ hρ hirr
  have hmem (x : G) : ρ x ∈ unitary (V →L[ℂ] V) :=
    (ContRepresentation.isUnitary_iff_mem_unitary ρ).mp
      ((ContRepresentation.isUnitary_iff_norm_map ρ).mpr hρ.1) x
  refine ⟨{ H := V
            hom := { toFun := fun x ↦ ⟨ρ x, hmem x⟩
                     map_one' := Subtype.ext (map_one ρ)
                     map_mul' := fun x y ↦ Subtype.ext (map_mul ρ x y) }
            continuous_hom := (continuous_clm_apply.mpr hρ.2).subtype_mk hmem }, fun h ↦ ?_⟩
  exact hne (congrArg Subtype.val h)

/-- [A locally compact group whose irreducible unitary representations are
finite-dimensional](hyp:hG) [has a family of compact normal subgroups, directed downwards and with
trivial intersection, such that each quotient has an open subgroup of finite index whose quotient by
its centre is compact](goal). -/
theorem exists_compact_kernels [LocallyCompactSpace G] [T2Space G] (hG : IsMooreGroup G) :
    ∃ (K : Finset {g : G // g ≠ 1} → Subgroup G) (_ : ∀ S, (K S).Normal),
      (∀ S, IsCompact (K S : Set G)) ∧ (∀ S T, ∃ U, K U ≤ K S ∧ K U ≤ K T) ∧ (⨅ S, K S) = ⊥ ∧
      ∀ S, ∃ H : Subgroup (G ⧸ K S), IsOpen (H : Set (G ⧸ K S)) ∧ H.FiniteIndex ∧
        CompactSpace (H ⧸ Subgroup.center H) := by
  classical
  obtain ⟨F, hFc, hFn, hFf, hFcomm⟩ := exists_closed_normal_finiteIndex_isCompact_commutator hG
  have hFo : IsOpen (F : Set G) := F.isOpen_of_isClosed_of_finiteIndex hFc
  -- The closure D of the commutator subgroup of F.
  let D : Subgroup G := (⁅F, F⁆ : Subgroup G).topologicalClosure
  have hDn : D.Normal := Subgroup.is_normal_topologicalClosure _
  have hsub : (⁅F, F⁆ : Subgroup G) = (commutator F).map F.subtype :=
    (Subgroup.map_subtype_commutator F).symm
  have hDc : IsCompact (D : Set G) := by
    have h1 : IsCompact (Subtype.val '' closure (commutator F : Set F) : Set G) :=
      hFcomm.image continuous_subtype_val
    refine h1.of_isClosed_subset (Subgroup.isClosed_topologicalClosure _)
      (closure_minimal ?_ h1.isClosed)
    rw [hsub]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, subset_closure hx, rfl⟩
  have hDF : D ≤ F := Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le_left F F) hFc
  have hcomm (x : G) (hx : x ∈ F) (y : G) (hy : y ∈ F) : x * y * x⁻¹ * y⁻¹ ∈ D :=
    Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator hx hy)
  choose R hR using fun g : {g : G // g ≠ 1} ↦ exists_finiteUnitaryHom_ne_one hG g.2
  let f (S : Finset {g : G // g ≠ 1}) := productUnitaryHom fun s : S ↦ R s
  let K (S : Finset {g : G // g ≠ 1}) : Subgroup G := D ⊓ (f S).ker
  have hKn (S : Finset {g : G // g ≠ 1}) : (K S).Normal := Subgroup.normal_inf_normal _ _
  have hmono {S T : Finset {g : G // g ≠ 1}} (hST : S ⊆ T) : K T ≤ K S := by
    refine inf_le_inf_left D fun g hg ↦ ?_
    rw [mem_ker_productUnitaryHom] at hg ⊢
    exact fun s ↦ hg ⟨s, hST s.2⟩
  refine ⟨K, hKn, fun S ↦ ?_, fun S T ↦ ⟨S ∪ T, hmono Finset.subset_union_left,
    hmono Finset.subset_union_right⟩, ?_, fun S ↦ ?_⟩
  · have h1 : IsClosed ((f S).ker : Set G) := by
      have h2 : ((f S).ker : Set G) = f S ⁻¹' {1} := by
        ext g
        exact MonoidHom.mem_ker
      rw [h2]
      exact isClosed_singleton.preimage (continuous_productUnitaryHom _)
    exact hDc.inter_right h1
  · refine eq_bot_iff.mpr fun g hg ↦ ?_
    by_contra hne
    have h1 : g ∈ K {⟨g, hne⟩} := (Subgroup.mem_iInf.mp hg) _
    exact hR ⟨g, hne⟩ ((mem_ker_productUnitaryHom _ g).mp h1.2
      ⟨⟨g, hne⟩, Finset.mem_singleton_self _⟩)
  · exact exists_open_finiteIndex_compactSpace_quotient_center F D hFo hDc hDF hcomm (f S)
      (continuous_productUnitaryHom _) (realTrace _) (realTrace_star _)
      (fun a ha ↦ realTrace_star_mul_self_pos _ ha) (realTrace_mul_comm _) (K S) rfl

end Kernels

end Papers.PedersenFellMooreRanks
