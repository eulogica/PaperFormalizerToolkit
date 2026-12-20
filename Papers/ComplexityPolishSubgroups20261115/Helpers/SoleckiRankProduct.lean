module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.DenseProductDifferenceObstruction
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiProductStages
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiTwoStageClassification
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BaireSubgroupOpen

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace Order BorelHierarchy PolishSubgroup
open scoped Ordinal

variable {G : ℕ → Type*} [∀ k, Group (G k)] [∀ k, TopologicalSpace (G k)]
  [∀ k, IsTopologicalGroup (G k)] [∀ k, PolishSpace (G k)]

/-- A product of Polish subgroups all having the same rank has that exact rank. -/
theorem soleckiRank_countableProduct_eq (H : ∀ k, PolishSubgroup (G k))
    (a : CountableOrdinal) (hr : ∀ k, soleckiRank (H k) = a.val) :
    soleckiRank (countableProduct H) = a.val := by
  classical
  let P := countableProduct H
  have hStage : soleckiStage P a = P := by
    rw [characterize_solecki_product]
    congr 1
    exact funext fun k ↦ soleckiStage_at_exact_rank (H k) a (hr k)
  apply le_antisymm (soleckiRank_le_of_stage_eq P a hStage)
  obtain ⟨b, hb, hAt⟩ := exists_soleckiRank_stage_eq P
  have hLe : (soleckiStage (H 0) b).subgroup ≤ (H 0).subgroup := by
    intro y hy
    let x := Function.update (1 : ∀ k, G k) 0 y
    have hx : x ∈ (soleckiStage P b).subgroup := by
      apply (mem_soleckiStage_countableProduct H b x).mpr
      intro k
      by_cases hk : k = 0
      · subst k
        simpa only [x, Function.update_self] using hy
      · simpa only [x, Function.update_of_ne hk, Pi.one_apply] using
          (soleckiStage (H k) b).subgroup.one_mem
    rw [hAt] at hx
    simpa only [x, Function.update_self] using (mem_countableProduct H x).mp hx 0
  have hFactor : soleckiStage (H 0) b = H 0 :=
    eq_of_subgroup_eq _ _ (le_antisymm hLe (soleckiStage_contains (H 0) b))
  exact (hr 0 ▸ soleckiRank_le_of_stage_eq (H 0) b hFactor).trans_eq hb

private theorem sourceProduct_not_difference_in_predecessor (H : ∀ k, PolishSubgroup (G k))
    (a : CountableOrdinal) (hr : ∀ k, soleckiRank (H k) = a.val + 1) :
    ¬ sourceInStageDifferencePi (countableProduct H) a 2 := by
  let P := countableProduct H
  let S k := soleckiStage (H k) a
  let Q := soleckiStage P a
  let : ∀ k, TopologicalSpace (H k).subgroup := fun k ↦ (H k).topology
  let : ∀ k, TopologicalSpace (S k).subgroup := fun k ↦ (S k).topology
  let : ∀ k, PolishSpace (H k).subgroup := fun k ↦ (H k).polish
  let : ∀ k, PolishSpace (S k).subgroup := fun k ↦ (S k).polish
  let : ∀ k, IsTopologicalGroup (S k).subgroup := fun k ↦ (S k).topologicalGroup
  let : TopologicalSpace Q.subgroup := Q.topology
  let φ (k : ℕ) : (H k).subgroup → (S k).subgroup :=
    PolishSubgroup.inclusion (soleckiStage_contains (H k) a)
  have hφ (k : ℕ) : Continuous (φ k) := continuous_subgroup_inclusion _
  have hMem (k : ℕ) (y : (S k).subgroup) :
      y ∈ range (φ k) ↔ (y : G k) ∈ (H k).subgroup := by
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro h
      exact ⟨⟨y.val, h⟩, Subtype.ext rfl⟩
  have hDense (k : ℕ) : DenseRange (φ k) := by
    apply (soleckiStage_sourceDense (H k) a).mono
    rintro _ ⟨x, rfl⟩
    refine ⟨x, Subtype.ext ?_⟩
    exact (congrArg (fun f : (H k).subgroup →* G k ↦ f x)
      (soleckiCarrierStage (H k) a).sourceMap_to_ambient).symm
  have hMeagre (k : ℕ) : IsMeagre (range (φ k)) := by
    let T := soleckiSourceSlice (H k) a
    have hT : range (φ k) = (T : Set (S k).subgroup) := Set.ext (hMem k)
    let : MeasurableSpace (S k).subgroup := borel _
    let : BorelSpace (S k).subgroup := ⟨rfl⟩
    let : MeasurableSpace (G k) := borel _
    let : BorelSpace (G k) := ⟨rfl⟩
    have hBor : MeasurableSet (T : Set (S k).subgroup) :=
      (H k).borel_carrier.preimage (S k).continuous_inclusion.measurable
    rw [hT]
    by_contra hNot
    have hOpen := isOpen_subgroup_of_baireMeasurable_not_isMeagre T hBor.baireMeasurableSet hNot
    have hClosed := T.isClosed_of_isOpen hOpen
    have hAll : (T : Set (S k).subgroup) = univ := by
      have hd : Dense (range (φ k)) := hDense k
      rw [hT] at hd
      rw [← hClosed.closure_eq, hd.closure_eq]
    apply soleckiPredecessor_ne_source (H k) a (hr k)
    refine eq_of_subgroup_eq _ _ (le_antisymm ?_ (soleckiStage_contains (H k) a))
    intro y hy
    exact show (⟨y, hy⟩ : (S k).subgroup) ∈ (T : Set (S k).subgroup) from hAll ▸ mem_univ _
  obtain ⟨e, he⟩ := exists_soleckiStage_countableProductHomeomorph H a
  have hCont : Continuous e := e.continuous
  have hPull : e ⁻¹' (soleckiSourceSlice P a : Set Q.subgroup) = univ.pi (fun k ↦ range (φ k)) := by
    ext x
    change ((e x : Q.subgroup) : ∀ k, G k) ∈ P.subgroup ↔ x ∈ univ.pi (fun k ↦ range (φ k))
    rw [he, mem_countableProduct, mem_univ_pi]
    exact forall_congr' fun k ↦ (hMem k (x k)).symm
  intro hDiff
  have h := hDiff.preimage hCont
  rw [hPull] at h
  exact not_isDifferencePi_two_product_range φ hφ hDense hMeagre h

/-- Lemma 5.7. For a product at a common positive rank, the exact multiplicative
class is evaluated at the successor or the limit level as appropriate. -/
-- @node: lem:lemma-product2
lemma lemma_product2 (H : ∀ k, PolishSubgroup (G k)) (a : CountableOrdinal) (ha : 0 < a.val)
    (hr : ∀ k, soleckiRank (H k) = a.val) :
    let P := countableProduct H
    ((∃ b : Ordinal, a.val = b + 1) →
      IsPi (∀ k, G k) (1 + a.val + 1) (P.subgroup : Set (∀ k, G k)) ∧
        ¬ IsSigma (∀ k, G k) (1 + a.val + 1) (P.subgroup : Set (∀ k, G k))) ∧
    (IsSuccLimit a.val → IsPi (∀ k, G k) (1 + a.val) (P.subgroup : Set (∀ k, G k)) ∧
      ¬ IsSigma (∀ k, G k) (1 + a.val) (P.subgroup : Set (∀ k, G k))) := by
  let P := countableProduct H
  have hRank : soleckiRank P = a.val := soleckiRank_countableProduct_eq H a hr
  constructor
  · rintro ⟨b, hb⟩
    let p : CountableOrdinal := ⟨b, ((lt_add_one b).trans_eq hb.symm).trans a.property⟩
    have hp : a.val = p.val + 1 := hb
    have hPred := sourceProduct_not_difference_in_predecessor H p (fun k ↦ (hr k).trans hp)
    have h := (soleckiSuccessor_exact_pi_of_not_relative_difference P p (hRank.trans hp) hPred).2
    simpa only [hp, add_assoc, one_add_one_eq_two] using h
  · intro hLim
    have hOpen : ¬ IsOpen (P.subgroup : Set (∀ k, G k)) := by
      intro h
      have hc := P.subgroup.isClosed_of_isOpen h
      have hStage : soleckiStage P CountableOrdinal.zero = P := by
        apply eq_of_subgroup_eq
        change (soleckiStage P ⟨0, CountableOrdinal.zero.property⟩).subgroup = P.subgroup
        rw [soleckiStage_zero_subgroup]
        apply SetLike.coe_injective
        rw [Subgroup.topologicalClosure_coe, hc.closure_eq]
      have hr0 := soleckiRank_le_of_stage_eq P CountableOrdinal.zero hStage
      exact (not_le_of_gt ha) (hRank ▸ hr0)
    exact (soleckiLimit_exact_ambient_pi P hOpen a (Or.inr hLim) hRank).2

end Papers.ComplexityPolishSubgroups20261115
