module

public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology PiNat
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]

private structure OpenNode (X : Type*) [TopologicalSpace X] where
  carrier : Set X
  isOpen : IsOpen carrier
  nonempty : carrier.Nonempty

private theorem exists_children (U : OpenNode X) (ε : ℝ≥0∞) (hε : 0 < ε) (hFin : ε ≠ ⊤) :
    ∃ children : ℕ → OpenNode X,
      (⋃ n, (children n).carrier) = U.carrier ∧
      ∀ n, closure (children n).carrier ⊆ U.carrier ∧ Metric.ediam (children n).carrier ≤ ε := by
  classical
  let : Nonempty U.carrier := U.nonempty.to_subtype
  choose δ hδ hSub using fun x : U.carrier ↦ EMetric.isOpen_iff.mp U.isOpen x.val x.property
  let r (x : U.carrier) := min (δ x) ε / 2
  have hr (x : U.carrier) : 0 < r x :=
    ENNReal.div_pos (ne_of_gt (lt_min (hδ x) hε)) (by norm_num)
  have hrδ (x : U.carrier) : r x < δ x :=
    (ENNReal.half_lt_self (ne_of_gt (lt_min (hδ x) hε))
      (ne_of_lt ((min_le_right _ _).trans_lt (lt_top_iff_ne_top.mpr hFin)))).trans_le (min_le_left _ _)
  let V (x : U.carrier) := Metric.eball x.val (r x)
  have hV (x : U.carrier) : closure (V x) ⊆ U.carrier := by
    refine (closure_minimal Metric.eball_subset_closedEBall Metric.isClosed_closedEBall).trans
      (fun y hy ↦ hSub x ?_)
    exact (Metric.mem_closedEBall.mp hy).trans_lt (hrδ x)
  have hC : U.carrier ⊆ ⋃ x, V x := fun z hz ↦
    mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_eball_self (hr ⟨z, hz⟩)⟩
  obtain ⟨k, hk⟩ := (HereditarilyLindelofSpace.isLindelof U.carrier).indexed_countable_subcover
    V (fun _ ↦ Metric.isOpen_eball) hC
  refine ⟨fun n ↦ ⟨V (k n), Metric.isOpen_eball, ⟨(k n).val, Metric.mem_eball_self (hr (k n))⟩⟩,
    (iUnion_subset fun n ↦ subset_closure.trans (hV (k n))).antisymm hk, fun n ↦ ⟨hV (k n), ?_⟩⟩
  refine Metric.ediam_eball_le.trans ?_
  dsimp only [r]
  rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  exact min_le_right _ _

private noncomputable def nodes [Nonempty X] : List ℕ → OpenNode X
  | [] => ⟨univ, isOpen_univ, univ_nonempty⟩
  | k :: s => (exists_children (nodes s) ((1 / 2 : ℝ≥0∞) ^ s.length)
      (ENNReal.pow_pos (by norm_num) _) (by finiteness)).choose k

private theorem node_children [Nonempty X] (s : List ℕ) :
    (⋃ k, (nodes (X := X) (k :: s)).carrier) = (nodes (X := X) s).carrier ∧
      ∀ k, closure (nodes (X := X) (k :: s)).carrier ⊆ (nodes (X := X) s).carrier ∧
        Metric.ediam (nodes (X := X) (k :: s)).carrier ≤ (1 / 2 : ℝ≥0∞) ^ s.length :=
  (exists_children (nodes (X := X) s) ((1 / 2 : ℝ≥0∞) ^ s.length)
    (ENNReal.pow_pos (by norm_num) _) (by finiteness)).choose_spec

private theorem nodes_vanishingDiam [Nonempty X] :
    CantorScheme.VanishingDiam (fun s ↦ (nodes (X := X) s).carrier) := by
  intro b
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  rw [ENNReal.tendsto_atTop_zero] at hpow ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hpow ε hε
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    rw [PiNat.res_succ]
    refine ((node_children (PiNat.res b n)).2 (b n)).2.trans ?_
    rw [PiNat.res_length]
    exact hN n (Nat.le_of_succ_le_succ hn)

set_option linter.unusedSectionVars false in
private theorem branch_through {A : List ℕ → Set X} (hCover : ∀ s, ⋃ k, A (k :: s) = A s)
    (hAnti : CantorScheme.Antitone A) (b : ℕ → ℕ) (n : ℕ) {z : X} (hz : z ∈ A (res b n)) :
    ∃ x ∈ cylinder b n, ∀ m, z ∈ A (res x m) := by
  classical
  have hChild (s : {s : List ℕ // z ∈ A s}) : ∃ k, z ∈ A (k :: s.val) :=
    mem_iUnion.mp (hCover s.val ▸ s.property)
  let next (s : {s : List ℕ // z ∈ A s}) : {s : List ℕ // z ∈ A s} :=
    ⟨(hChild s).choose :: s.val, (hChild s).choose_spec⟩
  let tail : ℕ → {s : List ℕ // z ∈ A s} := fun j ↦ Nat.rec ⟨res b n, hz⟩ (fun _ s ↦ next s) j
  let x : ℕ → ℕ := fun i ↦ if i < n then b i else (hChild (tail (i - n))).choose
  have hx : x ∈ cylinder b n := mem_cylinder_iff.mpr fun i hi ↦ by simp [x, hi]
  refine ⟨x, hx, ?_⟩
  have hRes (j : ℕ) : res x (n + j) = (tail j).val := by
    induction j with
    | zero =>
      simpa only [Nat.add_zero, tail, Nat.rec_zero] using res_eq_res.mpr (mem_cylinder_iff.mp hx)
    | succ j ih =>
      rw [Nat.add_succ, res_succ, ih]
      have hNot : ¬ n + j < n := not_lt_of_ge (Nat.le_add_right n j)
      simp only [x, if_neg hNot, Nat.add_sub_cancel_left]
      rfl
  have hNest : Antitone (fun j ↦ A (res x j)) := antitone_nat_of_succ_le fun j ↦ by
    rw [res_succ]
    exact hAnti _ _
  intro m
  have h := (tail m).property
  rw [← hRes] at h
  exact hNest (Nat.le_add_left m n) h

/-- Every nonempty Polish space is the continuous open image of Baire space.
The map sends each basic cylinder onto its assigned open node. -/
theorem exists_baire_continuous_open_surjective (X : Type*) [TopologicalSpace X]
    [PolishSpace X] [Nonempty X] :
    ∃ f : (ℕ → ℕ) → X, Continuous f ∧ IsOpenMap f ∧ Function.Surjective f := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  let A : List ℕ → Set X := fun s ↦ (nodes (X := X) s).carrier
  have hAnti : CantorScheme.ClosureAntitone A := fun s k ↦ ((node_children s).2 k).1
  have hCover (s : List ℕ) : (⋃ k, A (k :: s)) = A s := (node_children s).1
  have hDiam : CantorScheme.VanishingDiam A := nodes_vanishingDiam
  have hDom := hAnti.map_of_vanishingDiam hDiam (fun s ↦ (nodes (X := X) s).nonempty)
  let embed : (ℕ → ℕ) → (CantorScheme.inducedMap A).1 := fun b ↦ ⟨b, hDom ▸ mem_univ _⟩
  let f := (CantorScheme.inducedMap A).2 ∘ embed
  have hCont : Continuous f := hDiam.map_continuous.comp (continuous_id.subtype_mk _)
  have hMem (b : ℕ → ℕ) (n : ℕ) : f b ∈ A (res b n) := CantorScheme.map_mem (embed b) n
  have hImg (b : ℕ → ℕ) (n : ℕ) : f '' cylinder b n = A (res b n) := by
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨x, hx, rfl⟩
      rw [cylinder_eq_res, mem_ofPred_eq] at hx
      exact hx ▸ hMem x n
    · intro z hz
      obtain ⟨x, hx, hxz⟩ := branch_through hCover hAnti.antitone b n hz
      refine ⟨x, hx, ?_⟩
      apply dist_eq_zero.mp
      by_contra hNe
      obtain ⟨k, hk⟩ := hDiam.dist_lt _ (lt_of_le_of_ne dist_nonneg (Ne.symm hNe)) x
      exact lt_irrefl _ (hk _ (hMem x k) _ (hxz k))
  refine ⟨f, hCont, ?_, ?_⟩
  · intro V hV
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨b, hb, rfl⟩
    have hBasis := PiNat.isTopologicalBasis_cylinders (fun _ : ℕ ↦ ℕ)
    obtain ⟨_, ⟨x, n, rfl⟩, hbx, hSub⟩ := hBasis.exists_subset_of_mem_open hb hV
    apply Filter.mem_of_superset ?_ (image_mono hSub)
    rw [hImg]
    have hbA : f b ∈ A (res x n) := by
      rw [← hImg]
      exact mem_image_of_mem f hbx
    exact (nodes (X := X) (res x n)).isOpen.mem_nhds hbA
  · intro z
    have hAll := hImg (fun _ ↦ 0) 0
    rw [cylinder_zero] at hAll
    have hz : z ∈ A (res (fun _ ↦ 0) 0) := mem_univ _
    obtain ⟨x, _, he⟩ := hAll.symm ▸ hz
    exact ⟨x, he⟩

end Papers.ComplexityPolishSubgroups20261115
