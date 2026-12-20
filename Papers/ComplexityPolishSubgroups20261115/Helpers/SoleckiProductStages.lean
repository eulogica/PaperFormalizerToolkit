module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiProductSuccessor

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology PolishSubgroup
open scoped Ordinal

noncomputable section

private theorem mem_soleckiStage_limit_iff_childLevel
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    (H : PolishSubgroup G) (a : CountableOrdinal) (ha : Order.IsSuccLimit a.val) (x : G) :
    x ∈ (soleckiStage H a).subgroup ↔
      ∀ n, x ∈ (soleckiStage H (SequenceGroups.chosenCofinalSystem.childLevel a n)).subgroup := by
  rw [soleckiStage_limit_stage H a ha, PolishSubgroup.intersection_subgroup]
  exact Subgroup.mem_iInf

variable {ι : Type*} [Countable ι] {G : ι → Type*}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, PolishSpace (G i)]

/-- The literal carrier equality by induction on the actual countable
ordinal. The zero case uses product closures, the successor works inside
the common product stage, and the limit commutes two intersections. -/
theorem mem_soleckiStage_countableProduct (H : ∀ i, PolishSubgroup (G i))
    (a : CountableOrdinal) (x : ∀ i, G i) :
    x ∈ (soleckiStage (countableProduct H) a).subgroup ↔
      ∀ i, x i ∈ (soleckiStage (H i) a).subgroup := by
  refine (@Ordinal.limitRecOn (fun o : Ordinal ↦ ∀ ho : o < ω₁, ∀ x : ∀ i, G i,
    x ∈ (soleckiStage (countableProduct H) ⟨o, ho⟩).subgroup ↔
      ∀ i, x i ∈ (soleckiStage (H i) ⟨o, ho⟩).subgroup)
    a.val ?_ ?_ ?_) a.property x
  · intro ho x
    simp only [soleckiStage_zero_subgroup, ← SetLike.mem_coe, Subgroup.topologicalClosure_coe,
      countableProduct_carrier, closure_pi_set, mem_univ_pi]
  · intro b ih hb x
    let prev : CountableOrdinal := ⟨b, (lt_add_one b).trans hb⟩
    let N := countableProduct H
    let B (i : ι) := soleckiStage (H i) prev
    let hB (i : ι) := soleckiStage_contains (H i) prev
    have hPrev : soleckiStage N prev = countableProduct B := by
      apply eq_of_subgroup_eq
      apply Subgroup.ext
      intro y
      exact (ih prev.property y).trans (mem_countableProduct B y).symm
    change x ∈ (soleckiStage N prev.succ).subgroup ↔
      ∀ i, x i ∈ (soleckiStage (H i) prev.succ).subgroup
    rw [soleckiStage_succ_subgroup_eq_firstInIntermediate N prev (soleckiStage_contains N prev),
      firstInIntermediate_congr N (soleckiStage N prev) (countableProduct B) hPrev
        (soleckiStage_contains N prev) (countableProduct_mono H hB)]
    refine (mem_firstInIntermediate_countableProduct H B hB x).trans ?_
    refine forall_congr' fun i ↦ ?_
    rw [soleckiStage_succ_subgroup_eq_firstInIntermediate (H i) prev (hB i)]
  · intro o ho ih hlo x
    let a : CountableOrdinal := ⟨o, hlo⟩
    let sys := SequenceGroups.chosenCofinalSystem
    change x ∈ (soleckiStage (countableProduct H) a).subgroup ↔
      ∀ i, x i ∈ (soleckiStage (H i) a).subgroup
    rw [mem_soleckiStage_limit_iff_childLevel (countableProduct H) a ho x]
    constructor
    · intro hx i
      apply (mem_soleckiStage_limit_iff_childLevel (H i) a ho (x i)).mpr
      intro n
      let b := sys.childLevel a n
      exact (ih b.val (sys.childLevel_lt a ho.ne_bot n) b.property x).mp (hx n) i
    · intro hx n
      let b := sys.childLevel a n
      apply (ih b.val (sys.childLevel_lt a ho.ne_bot n) b.property x).mpr
      intro i
      exact (mem_soleckiStage_limit_iff_childLevel (H i) a ho (x i)).mp (hx i) n

/-- Lemma 4.3, as an equality of bundled Polish subgroups with their canonical
topologies. The family of ambient Polish groups may vary with the coordinate. -/
-- @node: lem:lemma-characterize-solecki-product
lemma characterize_solecki_product (H : ∀ i, PolishSubgroup (G i)) (a : CountableOrdinal) :
    soleckiStage (countableProduct H) a =
      countableProduct (fun i ↦ soleckiStage (H i) a) := by
  apply eq_of_subgroup_eq
  apply Subgroup.ext
  intro x
  exact (mem_soleckiStage_countableProduct H a x).trans
    (mem_countableProduct (fun i ↦ soleckiStage (H i) a) x).symm

/-- An explicit topological form of the lemma. The homeomorphism identifies
the intrinsic product with the global stage and preserves each ambient
coordinate. -/
theorem exists_soleckiStage_countableProductHomeomorph
    (H : ∀ i, PolishSubgroup (G i)) (a : CountableOrdinal) :
    ∃ e : @Homeomorph (∀ i, (soleckiStage (H i) a).subgroup)
        (soleckiStage (countableProduct H) a).subgroup
        (intrinsicPiTopology (fun i ↦ soleckiStage (H i) a))
        (soleckiStage (countableProduct H) a).topology,
      ∀ x, ((e x : (soleckiStage (countableProduct H) a).subgroup) : ∀ i, G i) =
        fun i ↦ (x i : G i) := by
  rw [characterize_solecki_product H a]
  exact ⟨countableProductHomeomorph (fun i ↦ soleckiStage (H i) a),
    coe_countableProductHomeomorph_apply (fun i ↦ soleckiStage (H i) a)⟩

end

end Papers.ComplexityPolishSubgroups20261115
