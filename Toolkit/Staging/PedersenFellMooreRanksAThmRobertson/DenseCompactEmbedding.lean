module
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Compact embeddings of dense subgroups

These topology and group lemmas use explicit compactness and homomorphism hypotheses.
They do not depend on any Moore-group or representation-theoretic result.
-/

@[expose] public section
universe u v

open Filter Topology Uniformity
namespace Toolkit.Tricks.Topology.StructuralSupport

theorem dense_compact_hom_extension
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) (hH : Dense (H : Set G))
    {K : Type v} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] (f : H →ₜ* K) :
    ∃ F : G →ₜ* K, ∀ h : H, F h = f h := by
  let : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  let : UniformSpace K := IsTopologicalGroup.rightUniformSpace K
  let : UniformSpace H := IsTopologicalGroup.rightUniformSpace H
  have hinc : IsUniformInducing ((↑) : H → G) := by
    constructor
    rw [uniformity_eq_comap_nhds_one' H, uniformity_eq_comap_nhds_one' G,
      nhds_subtype_eq_comap, comap_comap, comap_comap]
    rfl
  have hf : UniformContinuous f := by
    change Tendsto (fun p : H × H ↦ (f p.1, f p.2)) (𝓤 H) (𝓤 K)
    rw [uniformity_eq_comap_nhds_one' H, uniformity_eq_comap_nhds_one' K,
      tendsto_comap_iff]
    have ht := ((show Continuous (fun h : H ↦ f h) from f.continuous).tendsto 1).comp
      (tendsto_comap : Tendsto (fun p : H × H ↦ p.2 * p.1⁻¹)
        (comap (fun p : H × H ↦ p.2 * p.1⁻¹) (𝓝 1)) (𝓝 1))
    simpa only [Function.comp_def, map_one, map_mul, map_inv] using ht
  let hDense : IsDenseInducing ((↑) : H → G) := hinc.isDenseInducing hH.denseRange_val
  let F : G → K := hDense.extend f
  have hF : Continuous F :=
    (uniformContinuous_uniformly_extend hinc
      hH.denseRange_val hf).continuous
  have heq (h : H) : F h = f h := hDense.extend_eq f.continuous h
  refine ⟨{ toFun := F, map_one' := ?_, map_mul' := ?_, continuous_toFun := hF }, heq⟩
  · exact (heq 1).trans f.map_one
  · intro x y
    refine hH.denseRange_val.induction_on₂ (p := fun x y ↦ F (x * y) = F x * F y)
      (isClosed_eq (hF.comp (continuous_fst.mul continuous_snd))
        ((hF.comp continuous_fst).mul (hF.comp continuous_snd)))
      (fun a b ↦ ?_) x y
    change F ((a * b : H) : G) = F a * F b
    rw [heq, heq, heq, map_mul]

end Toolkit.Tricks.Topology.StructuralSupport

open scoped commutatorElement
namespace Toolkit.Tricks.Topology.StructuralSupport

theorem dense_compact_derivedClosure_le
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (H : Subgroup G) (hDense : Dense (H : Set G))
    (hComm : IsCompact (closure (commutator H : Set H))) :
    (commutator G).topologicalClosure ≤ H ∧
      IsCompact (closure (commutator G : Set G)) := by
  let C : Subgroup G := (commutator H).topologicalClosure.map H.subtype
  have hC : IsCompact (C : Set G) := hComm.image continuous_subtype_val
  have hCclosed : IsClosed (C : Set G) := hC.isClosed
  have hbase (x : G) (hx : x ∈ H) (y : G) (hy : y ∈ H) : ⁅x, y⁆ ∈ C := by
    apply Subgroup.mem_map.mpr
    refine ⟨⁅(⟨x, hx⟩ : H), (⟨y, hy⟩ : H)⁆, ?_, rfl⟩
    apply (commutator H).le_topologicalClosure
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hfirst (y : G) (hy : y ∈ H) : ∀ x : G, ⁅x, y⁆ ∈ C := by
    intro x
    exact hDense.denseRange_val.induction_on x
      (hCclosed.preimage
        ((continuous_id.mul continuous_const).mul continuous_id.inv |>.mul continuous_const))
      (fun z ↦ hbase z z.property y hy)
  have hboth (x : G) : ∀ y : G, ⁅x, y⁆ ∈ C := by
    intro y
    exact hDense.denseRange_val.induction_on y
      (hCclosed.preimage
        ((continuous_const.mul continuous_id).mul continuous_const |>.mul continuous_id.inv))
      (fun z ↦ hfirst z z.property x)
  have hderived : commutator G ≤ C := by
    rw [commutator_def]
    exact Subgroup.commutator_le.mpr (fun x _ y _ ↦ hboth x y)
  have hclosure : (commutator G).topologicalClosure ≤ C :=
    closure_minimal hderived hCclosed
  refine ⟨hclosure.trans (Subgroup.map_subtype_le _), ?_⟩
  exact hC.of_isClosed_subset isClosed_closure hclosure

end Toolkit.Tricks.Topology.StructuralSupport
namespace Toolkit.Tricks.Topology.StructuralSupport
theorem dense_compact_embedding_product
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (H : Subgroup G) (hDense : Dense (H : Set G))
    (hComm : IsCompact (closure (commutator H : Set H)))
    {K A : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A]
    (f : H →ₜ* K) (hf : Function.Injective f)
    (a : TopologicalAbelianization G →ₜ* A) (ha : Function.Injective a) :
    ∃ p : G →ₜ* K × A, Function.Injective p := by
  obtain ⟨F, hF⟩ := dense_compact_hom_extension H hDense f
  obtain ⟨hDerived, _⟩ := dense_compact_derivedClosure_le H hDense hComm
  let q : G →ₜ* TopologicalAbelianization G :=
    { QuotientGroup.mk' (commutator G).topologicalClosure with
      continuous_toFun := QuotientGroup.continuous_mk }
  let p : G →ₜ* K × A :=
    { toFun := fun g ↦ (F g, a (q g))
      map_one' := by simp
      map_mul' := by intro x y; simp
      continuous_toFun := F.continuous.prodMk (a.continuous.comp q.continuous) }
  refine ⟨p, ?_⟩
  apply (injective_iff_map_eq_one p).mpr
  intro g hg
  have hgF : F g = 1 := congrArg Prod.fst hg
  have hgA : a (q g) = 1 := congrArg Prod.snd hg
  have hgq : q g = 1 := ha (hgA.trans a.map_one.symm)
  have hgc : g ∈ (commutator G).topologicalClosure :=
    (QuotientGroup.eq_one_iff g).mp hgq
  have hgh : g ∈ H := hDerived hgc
  have hfg : f (⟨g, hgh⟩ : H) = f 1 := by rw [← hF, hgF, map_one]
  exact congrArg Subtype.val (hf hfg)
end Toolkit.Tricks.Topology.StructuralSupport

namespace Toolkit.Tricks.Topology.StructuralSupport
theorem hasCompactCommutator_of_continuousMulEquiv
    {G L : Type u} [Group G] [TopologicalSpace G] [Group L] [TopologicalSpace L]
    (e : G ≃ₜ* L) (hComm : IsCompact (closure (commutator G : Set G))) : IsCompact (closure (commutator L : Set L)) := by
  have hm : e '' (commutator G : Set G) = (commutator L : Set L) := by
    change ((commutator G).map e.toMonoidHom : Set L) = _
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr e.surjective, ← commutator_def]
  have heq : e '' closure (commutator G : Set G) = closure (commutator L : Set L) := by
    calc
      e '' closure (commutator G : Set G) = closure (e '' (commutator G : Set G)) :=
        e.toHomeomorph.image_closure _
      _ = closure (commutator L : Set L) := congrArg closure hm
  rw [← heq]
  exact hComm.image e.continuous

end Toolkit.Tricks.Topology.StructuralSupport
