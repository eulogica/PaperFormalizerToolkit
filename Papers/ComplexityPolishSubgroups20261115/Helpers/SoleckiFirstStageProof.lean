module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.AutomaticContinuity
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelMonotonicity
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelSecondLevel
public import Papers.ComplexityPolishSubgroups20261115.Foundations.TwoSidedCompleteness
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiCarrier
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Algebra.FilterBasis

/-!
# The first Solecki stage

Solecki, Polish group topologies (Sets and Proofs, Cambridge University Press, 1999),
Lemma 2.3, p. 351, with Claim 2 of its proof, p. 352. For a continuous homomorphism from a Polish
group `H` to a Polish group `G`, let `C n` be the closures in `G` of the images of a good basis at
the identity. The elements of `G` that lie in a left and in a right translate of every `C n` by an
element of `H` form a subgroup, and the sets `C n` are a basis at the identity of a Polish group
topology on it.
-/

public section

namespace Papers.ComplexityPolishSubgroups20261115.Solecki

open Set Filter Topology TopologicalSpace
open scoped Pointwise

/-- Open symmetric neighbourhoods of the identity that form a basis there, with the cube of each
one inside the one before. -/
structure CubeBasis {H : Type*} [Group H] [TopologicalSpace H] (V : ℕ → Set H) : Prop where
  basis : (𝓝 (1 : H)).HasBasis (fun _ : ℕ ↦ True) V
  isOpen (n : ℕ) : IsOpen (V n)
  one_mem (n : ℕ) : (1 : H) ∈ V n
  inv_eq (n : ℕ) : (V n)⁻¹ = V n
  cube (n : ℕ) : V (n + 1) * V (n + 1) * V (n + 1) ⊆ V n

/-- [Every first countable topological group has such a basis](goal). -/
theorem exists_cubeBasis (H : Type*) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [FirstCountableTopology H] : ∃ V : ℕ → Set H, CubeBasis V := by
  obtain ⟨u, hu, hmul⟩ := IsTopologicalGroup.exists_antitone_basis_nhds_one H
  let W (n : ℕ) : Set H := interior (u n) ∩ (interior (u n))⁻¹
  have hWO (n : ℕ) : IsOpen (W n) := isOpen_interior.inter isOpen_interior.inv
  have hW1 (n : ℕ) : (1 : H) ∈ W n := by
    have : (1 : H) ∈ interior (u n) := mem_interior_iff_mem_nhds.mpr (hu.mem n)
    exact ⟨this, by simpa using this⟩
  have hWi (n : ℕ) : (W n)⁻¹ = W n := by
    simp only [W, inter_inv, inv_inv]
    exact inter_comm _ _
  have hWu (n : ℕ) : W n ⊆ u n := inter_subset_left.trans interior_subset
  have hsub (n : ℕ) : W (n + 2) * W (n + 2) * W (n + 2) ⊆ W n := by
    have hu' : W (n + 2) * W (n + 2) * W (n + 2) ⊆ u n := by
      refine (mul_subset_mul ?_ ?_).trans (hmul n)
      · exact (mul_subset_mul (hWu _) (hWu _)).trans (hmul (n + 1))
      · exact (hWu _).trans (hu.antitone (Nat.le_succ (n + 1)))
    have hO : IsOpen (W (n + 2) * W (n + 2) * W (n + 2)) := (hWO _).mul_left
    have hi : (W (n + 2) * W (n + 2) * W (n + 2))⁻¹ = W (n + 2) * W (n + 2) * W (n + 2) := by
      rw [mul_inv_rev, mul_inv_rev, hWi, mul_assoc]
    have h1 : W (n + 2) * W (n + 2) * W (n + 2) ⊆ interior (u n) := interior_maximal hu' hO
    refine subset_inter h1 ?_
    rw [← hi]
    exact inv_subset_inv.mpr h1
  refine ⟨fun n ↦ W (2 * n), ⟨?_, fun n ↦ hWO _, fun n ↦ hW1 _, fun n ↦ hWi _,
    fun n ↦ hsub (2 * n)⟩⟩
  refine ⟨fun t ↦ ⟨fun ht ↦ ?_, fun ⟨n, _, hn⟩ ↦ mem_of_superset ((hWO _).mem_nhds (hW1 _)) hn⟩⟩
  obtain ⟨n, -, hn⟩ := hu.1.mem_iff.mp ht
  exact ⟨n, trivial, (hWu _).trans ((hu.antitone (by omega)).trans hn)⟩

section Stage

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (i : H →* G) {V : ℕ → Set H}

/-- The closure in `G` of the image of the `n`-th basic neighbourhood. -/
def closedImage (V : ℕ → Set H) (n : ℕ) : Set G := closure (i '' V n)

variable {i}

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem CubeBasis.one_mem_closedImage (hV : CubeBasis V) (n : ℕ) : (1 : G) ∈ closedImage i V n :=
  subset_closure ⟨1, hV.one_mem n, map_one i⟩

omit [IsTopologicalGroup H] in
theorem CubeBasis.inv_mem_closedImage (hV : CubeBasis V) {n : ℕ} {x : G}
    (hx : x ∈ closedImage i V n) : x⁻¹ ∈ closedImage i V n := by
  refine map_mem_closure continuous_inv hx ?_
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨a⁻¹, by rwa [← Set.mem_inv, hV.inv_eq], map_inv i a⟩

omit [IsTopologicalGroup H] in
theorem CubeBasis.mul_mul_mem_closedImage (hV : CubeBasis V) {n : ℕ} {x y z : G}
    (hx : x ∈ closedImage i V (n + 1)) (hy : y ∈ closedImage i V (n + 1))
    (hz : z ∈ closedImage i V (n + 1)) : x * y * z ∈ closedImage i V n := by
  have hxy : x * y ∈ closure (i '' V (n + 1) * i '' V (n + 1)) :=
    map_mem_closure₂ continuous_mul hx hy fun a ha b hb ↦ mul_mem_mul ha hb
  refine map_mem_closure₂ continuous_mul hxy hz fun a ha b hb ↦ ?_
  obtain ⟨_, ⟨a₁, h₁, rfl⟩, _, ⟨a₂, h₂, rfl⟩, rfl⟩ := mem_mul.mp ha
  obtain ⟨b, hb, rfl⟩ := hb
  exact ⟨a₁ * a₂ * b, hV.cube n (mul_mem_mul (mul_mem_mul h₁ h₂) hb), by simp⟩

omit [IsTopologicalGroup H] in
theorem CubeBasis.mul_mem_closedImage (hV : CubeBasis V) {n : ℕ} {x y : G}
    (hx : x ∈ closedImage i V (n + 1)) (hy : y ∈ closedImage i V (n + 1)) :
    x * y ∈ closedImage i V n := by
  simpa using hV.mul_mul_mem_closedImage hx hy (hV.one_mem_closedImage (n + 1))

theorem CubeBasis.closedImage_antitone (hV : CubeBasis V) : Antitone (closedImage i V) :=
  antitone_nat_of_succ_le fun n x hx ↦ by
    simpa using hV.mul_mem_closedImage hx (hV.one_mem_closedImage (n + 1))

theorem CubeBasis.exists_conj (hV : CubeBasis V) (a : H) (n : ℕ) :
    ∃ m, ∀ x ∈ closedImage i V m, i a * x * (i a)⁻¹ ∈ closedImage i V n := by
  have hc : (fun x ↦ a * x * a⁻¹) ⁻¹' V n ∈ 𝓝 (1 : H) :=
    (by fun_prop : Continuous fun x ↦ a * x * a⁻¹).continuousAt.preimage_mem_nhds
      ((hV.isOpen n).mem_nhds (by simpa using hV.one_mem n))
  obtain ⟨m, -, hm⟩ := hV.basis.mem_iff.mp hc
  refine ⟨m, fun x hx ↦ map_mem_closure (f := fun x ↦ i a * x * (i a)⁻¹) (by fun_prop) hx ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨a * y * a⁻¹, hm hy, by simp⟩

omit [IsTopologicalGroup H] in
theorem CubeBasis.exists_closedImage_subset (hV : CubeBasis V) (hi : Continuous i) {U : Set G}
    (hU : U ∈ 𝓝 (1 : G)) : ∃ n, closedImage i V n ⊆ U := by
  obtain ⟨F, hF, hFC, hFU⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨n, -, hn⟩ := hV.basis.mem_iff.mp
    (hi.continuousAt.preimage_mem_nhds (by simpa using hF) : i ⁻¹' F ∈ 𝓝 1)
  exact ⟨n, (closure_minimal (image_subset_iff.mpr hn) hFC).trans hFU⟩

/-- The set of the first stage is closed under products, on the left. -/
theorem CubeBasis.exists_left_mul (hV : CubeBasis V) {g h : G}
    (hg : ∀ n, ∃ a : H, (i a)⁻¹ * g ∈ closedImage i V n)
    (hh : ∀ n, ∃ a : H, (i a)⁻¹ * h ∈ closedImage i V n) (n : ℕ) :
    ∃ a : H, (i a)⁻¹ * (g * h) ∈ closedImage i V n := by
  obtain ⟨c, hc⟩ := hh (n + 1)
  obtain ⟨m, hm⟩ := hV.exists_conj (i := i) c⁻¹ (n + 1)
  obtain ⟨a, ha⟩ := hg m
  refine ⟨a * c, ?_⟩
  convert hV.mul_mem_closedImage (hm _ ha) hc using 1
  simp [mul_assoc]

/-- The subgroup of the first stage. -/
def stage (hV : CubeBasis V) (i : H →* G) : Subgroup G where
  carrier := {g | (∀ n, ∃ a : H, (i a)⁻¹ * g ∈ closedImage i V n) ∧
    ∀ n, ∃ a : H, (i a)⁻¹ * g⁻¹ ∈ closedImage i V n}
  one_mem' := ⟨fun n ↦ ⟨1, by simpa using hV.one_mem_closedImage n⟩,
    fun n ↦ ⟨1, by simpa using hV.one_mem_closedImage n⟩⟩
  mul_mem' := fun hg hh ↦ ⟨hV.exists_left_mul hg.1 hh.1, by
    simpa only [mul_inv_rev] using hV.exists_left_mul hh.2 hg.2⟩
  inv_mem' := fun hg ↦ ⟨hg.2, by simpa only [inv_inv] using hg.1⟩

theorem mem_stage_iff (hV : CubeBasis V) {g : G} : g ∈ stage hV i ↔
    ∀ n, ∃ a b : H, (i a)⁻¹ * g ∈ closedImage i V n ∧ g * (i b)⁻¹ ∈ closedImage i V n := by
  constructor
  · intro hg n
    obtain ⟨a, ha⟩ := hg.1 n
    obtain ⟨b, hb⟩ := hg.2 n
    exact ⟨a, b⁻¹, ha, by simpa using hV.inv_mem_closedImage hb⟩
  · intro hg
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · obtain ⟨a, _, ha, _⟩ := hg n
      exact ⟨a, ha⟩
    · obtain ⟨_, b, _, hb⟩ := hg n
      exact ⟨b⁻¹, by simpa using hV.inv_mem_closedImage hb⟩

theorem range_le_stage (hV : CubeBasis V) : i.range ≤ stage hV i := by
  rintro _ ⟨a, rfl⟩
  exact ⟨fun n ↦ ⟨a, by simpa using hV.one_mem_closedImage n⟩,
    fun n ↦ ⟨a⁻¹, by simpa using hV.one_mem_closedImage n⟩⟩

theorem CubeBasis.exists_conj_stage (hV : CubeBasis V) {g : G} (hg : g ∈ stage hV i) (n : ℕ) :
    ∃ m, ∀ x ∈ closedImage i V m, g * x * g⁻¹ ∈ closedImage i V n := by
  -- `g = x * i b` with `x` in `C (n + 1)`
  obtain ⟨_, b, -, hb⟩ := (mem_stage_iff hV).mp hg (n + 1)
  obtain ⟨m, hm⟩ := hV.exists_conj (i := i) b (n + 1)
  refine ⟨m, fun x hx ↦ ?_⟩
  convert hV.mul_mul_mem_closedImage hb (hm x hx) (hV.inv_mem_closedImage hb) using 1
  group

/-- The sets of the basis at the identity of the first stage. -/
def stageNhd (hV : CubeBasis V) (i : H →* G) (n : ℕ) : Set (stage hV i) :=
  {x | (x : G) ∈ closedImage i V n}

/-- The group filter basis of the first stage. -/
@[reducible] def stageFilterBasis (hV : CubeBasis V) (i : H →* G) :
    GroupFilterBasis (stage hV i) where
  sets := range (stageNhd hV i)
  nonempty := range_nonempty _
  inter_sets := by
    rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨_, ⟨max m n, rfl⟩, fun x hx ↦
      ⟨hV.closedImage_antitone (le_max_left _ _) hx, hV.closedImage_antitone (le_max_right _ _) hx⟩⟩
  one' := by
    rintro _ ⟨n, rfl⟩
    exact hV.one_mem_closedImage n
  mul' := by
    rintro _ ⟨n, rfl⟩
    refine ⟨_, ⟨n + 1, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact hV.mul_mem_closedImage hx hy
  inv' := by
    rintro _ ⟨n, rfl⟩
    exact ⟨_, ⟨n, rfl⟩, fun x hx ↦ hV.inv_mem_closedImage hx⟩
  conj' := by
    rintro g _ ⟨n, rfl⟩
    obtain ⟨m, hm⟩ := hV.exists_conj_stage g.2 n
    exact ⟨_, ⟨m, rfl⟩, fun x hx ↦ hm x hx⟩

/-- The topology of the first stage. -/
@[reducible] def stageTopology (hV : CubeBasis V) (i : H →* G) : TopologicalSpace (stage hV i) :=
  (stageFilterBasis hV i).topology

theorem stageTopology_isTopologicalGroup (hV : CubeBasis V) (i : H →* G) :
    @IsTopologicalGroup (stage hV i) (stageTopology hV i) _ :=
  (stageFilterBasis hV i).isTopologicalGroup

theorem nhds_stage_hasBasis (hV : CubeBasis V) (x : stage hV i) :
    (@nhds _ (stageTopology hV i) x).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ {y | (x : G)⁻¹ * y ∈ closedImage i V n}) := by
  refine ((stageFilterBasis hV i).nhds_hasBasis x).to_hasBasis ?_ ?_
  · rintro _ ⟨n, rfl⟩
    exact ⟨n, trivial, fun y hy ↦ ⟨x⁻¹ * y, hy, by simp⟩⟩
  · rintro n -
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    simpa [stageNhd] using hy

/-- The inclusion of the first stage into `G` is continuous. -/
theorem continuous_stage_subtype (hV : CubeBasis V) (hi : Continuous i) :
    @Continuous _ _ (stageTopology hV i) _ (stage hV i).subtype := by
  let := stageTopology hV i
  have := stageTopology_isTopologicalGroup hV i
  refine continuous_of_continuousAt_one _ ?_
  intro U hU
  obtain ⟨n, hn⟩ := hV.exists_closedImage_subset hi (by simpa using hU)
  rw [mem_map]
  exact mem_of_superset ((nhds_stage_hasBasis hV 1).mem_of_mem (i := n) trivial)
    fun y hy ↦ hn (by simpa using hy)

/-- The homomorphism from `H` to the first stage. -/
def toStage (hV : CubeBasis V) (i : H →* G) : H →* stage hV i :=
  i.codRestrict _ fun a ↦ range_le_stage hV ⟨a, rfl⟩

theorem continuous_toStage (hV : CubeBasis V) :
    @Continuous _ _ _ (stageTopology hV i) (toStage hV i) := by
  let := stageTopology hV i
  have := stageTopology_isTopologicalGroup hV i
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one, (nhds_stage_hasBasis hV 1).tendsto_right_iff]
  intro n _
  filter_upwards [(hV.isOpen n).mem_nhds (hV.one_mem n)] with a ha
  exact subset_closure ⟨a, ha, by simp [toStage]⟩

theorem denseRange_toStage (hV : CubeBasis V) :
    @DenseRange _ (stageTopology hV i) _ (toStage hV i) := by
  let := stageTopology hV i
  intro g
  rw [mem_closure_iff_nhds_basis (nhds_stage_hasBasis hV g)]
  intro n _
  obtain ⟨a, ha⟩ := g.2.1 n
  exact ⟨_, ⟨a, rfl⟩, by simpa [toStage] using hV.inv_mem_closedImage ha⟩

/-- The first stage is a Polish group. -/
theorem polishSpace_stage [SeparableSpace H] [IsCompletelyMetrizableSpace G]
    (hV : CubeBasis V) (hi : Continuous i) :
    @PolishSpace _ (stageTopology hV i) := by
  let := stageTopology hV i
  have := stageTopology_isTopologicalGroup hV i
  have hC := continuous_stage_subtype (i := i) hV hi
  have : SeparableSpace (stage hV i) :=
    (denseRange_toStage hV).separableSpace (continuous_toStage hV)
  have : T2Space (stage hV i) := .of_injective_continuous Subtype.val_injective hC
  have : (𝓝 (1 : stage hV i)).IsCountablyGenerated :=
    (⟨nhds_stage_hasBasis hV 1, to_countable _⟩ : HasCountableBasis _ _ _).isCountablyGenerated
  refine polishSpace_of_twoSided_complete fun g hL hR ↦ ?_
  obtain ⟨x, hx⟩ := exists_tendsto_of_twoSided_cauchy (fun n ↦ (g n : G))
    (by simpa [Function.comp_def] using (hC.tendsto 1).comp hL)
    (by simpa [Function.comp_def] using (hC.tendsto 1).comp hR)
  -- the left and the right quotients by the limit are small
  have hl (n : ℕ) : ∃ N, ∀ j ≥ N, (g j : G)⁻¹ * x ∈ closedImage i V n := by
    have := hL ((nhds_stage_hasBasis hV 1).mem_of_mem (i := n) trivial)
    obtain ⟨⟨a, b⟩, hab⟩ := eventually_atTop.mp (show ∀ᶠ p in atTop, _ from this)
    refine ⟨a, fun j hj ↦ isClosed_closure.mem_of_tendsto (tendsto_const_nhds.mul hx) ?_⟩
    filter_upwards [eventually_ge_atTop b] with k hk
    simpa [closedImage] using hab (j, k) ⟨hj, hk⟩
  have hr (n : ℕ) : ∃ N, ∀ j ≥ N, (g j : G) * x⁻¹ ∈ closedImage i V n := by
    have := hR ((nhds_stage_hasBasis hV 1).mem_of_mem (i := n) trivial)
    obtain ⟨⟨a, b⟩, hab⟩ := eventually_atTop.mp (show ∀ᶠ p in atTop, _ from this)
    refine ⟨a, fun j hj ↦ isClosed_closure.mem_of_tendsto (tendsto_const_nhds.mul hx.inv) ?_⟩
    filter_upwards [eventually_ge_atTop b] with k hk
    simpa [closedImage] using hab (j, k) ⟨hj, hk⟩
  have hxS : x ∈ stage hV i := by
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · obtain ⟨N, hN⟩ := hl (n + 1)
      obtain ⟨a, ha⟩ := (g N).2.1 (n + 1)
      exact ⟨a, by simpa [mul_assoc] using hV.mul_mem_closedImage ha (hN N le_rfl)⟩
    · obtain ⟨N, hN⟩ := hr (n + 1)
      obtain ⟨a, ha⟩ := (g N).2.2 (n + 1)
      exact ⟨a, by simpa [mul_assoc] using hV.mul_mem_closedImage ha (hN N le_rfl)⟩
  refine ⟨⟨x, hxS⟩, (nhds_stage_hasBasis hV _).tendsto_right_iff.mpr fun n _ ↦ ?_⟩
  obtain ⟨N, hN⟩ := hl n
  filter_upwards [eventually_ge_atTop N] with j hj
  simpa using hV.inv_mem_closedImage (hN j hj)

/-- The first stage is a countable intersection of countable unions of closed sets. -/
theorem isPi_three_stage [SeparableSpace H] (hV : CubeBasis V) :
    BorelHierarchy.IsPi G 3 (stage hV i : Set G) := by
  let d := denseSeq H
  have key (g : G) (n : ℕ) (h : ∃ a : H, (i a)⁻¹ * g ∈ closedImage i V (n + 1)) :
      ∃ k, (i (d k))⁻¹ * g ∈ closedImage i V n := by
    obtain ⟨a, ha⟩ := h
    obtain ⟨_, hy, k, rfl⟩ := (denseRange_denseSeq H).inter_open_nonempty
      ((fun y ↦ y⁻¹ * a) ⁻¹' V (n + 1))
      ((hV.isOpen _).preimage (continuous_inv.mul continuous_const))
      ⟨a, by simpa using hV.one_mem (n + 1)⟩
    refine ⟨k, ?_⟩
    have : i ((d k)⁻¹ * a) ∈ closedImage i V (n + 1) := subset_closure ⟨_, hy, rfl⟩
    simpa [mul_assoc] using hV.mul_mem_closedImage this ha
  let A (p : ℕ × Bool) : Set G := {g | ∃ k,
    (i (d k))⁻¹ * (if p.2 then g else g⁻¹) ∈ closedImage i V p.1}
  have hA (p : ℕ × Bool) : BorelHierarchy.IsSigma G 2 (A p) := by
    refine BorelHierarchy.isSigma_two_iff_exists_closed.mpr
      ⟨fun k ↦ {g | (i (d k))⁻¹ * (if p.2 then g else g⁻¹) ∈ closedImage i V p.1}, fun k ↦ ?_, ?_⟩
    · refine isClosed_closure.preimage (continuous_const.mul ?_)
      cases p.2
      · simpa using continuous_inv
      · simpa using continuous_id'
    · ext g
      simp [A]
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × Bool)
  have hEq : (stage hV i : Set G)ᶜ = ⋃ k, (A (e k))ᶜ := by
    rw [he.iUnion_comp fun p ↦ (A p)ᶜ, ← compl_iInter, compl_inj_iff]
    ext g
    simp only [SetLike.mem_coe, mem_iInter, A, mem_ofPred_eq, Prod.forall, Bool.forall_bool,
      if_true, Bool.false_eq_true, if_false]
    refine ⟨fun hg n ↦ ⟨key _ _ (hg.2 _), key _ _ (hg.1 _)⟩, fun hg ↦ ⟨fun n ↦ ?_, fun n ↦ ?_⟩⟩
    · obtain ⟨k, hk⟩ := (hg n).2
      exact ⟨_, hk⟩
    · obtain ⟨k, hk⟩ := (hg n).1
      exact ⟨_, hk⟩
  rw [BorelHierarchy.IsPi, hEq]
  exact BorelHierarchy.IsSigma.lowerUnion (fun _ ↦ 2) _
    (fun _ ↦ ⟨by norm_num, by exact_mod_cast (by norm_num : (2 : ℕ) < 3)⟩)
    fun k ↦ by simpa using hA (e k)

/-- A countable union of closed sets that contains the range contains an open dense part of the
first stage. -/
theorem isMeagre_stage_diff_of_isSigma_two [BaireSpace H] (hV : CubeBasis V) (hi : Continuous i)
    {A : Set G} (hA : BorelHierarchy.IsSigma G 2 A) (hR : ∀ a, i a ∈ A) :
    @IsMeagre _ (stageTopology hV i) {x : stage hV i | (x : G) ∉ A} := by
  let := stageTopology hV i
  obtain ⟨F, hF, rfl⟩ := BorelHierarchy.isSigma_two_iff_exists_closed.mp hA
  let O : Set (stage hV i) := ⋃ n, interior {x | (x : G) ∈ F n}
  have hO : IsOpen O := isOpen_iUnion fun _ ↦ isOpen_interior
  have hD : Dense O := by
    refine dense_iff_inter_open.mpr fun W hW hWne ↦ ?_
    obtain ⟨_, haW, a, rfl⟩ := (denseRange_toStage hV).inter_open_nonempty W hW hWne
    -- by the Baire category theorem in `H` one of the closed sets contains a translate of a `C m`
    have hDH : Dense (⋃ n, interior (i ⁻¹' F n)) :=
      dense_iUnion_interior_of_closed (fun n ↦ (hF n).preimage hi)
        (eq_univ_of_forall fun b ↦ by simpa using hR b)
    obtain ⟨b, hbW, hb⟩ := hDH.inter_open_nonempty _ (hW.preimage (continuous_toStage hV)) ⟨a, haW⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp hb
    refine ⟨toStage hV i b, hbW, mem_iUnion.mpr ⟨n, mem_interior_iff_mem_nhds.mpr ?_⟩⟩
    have hN : (fun x ↦ b * x) ⁻¹' (i ⁻¹' F n) ∈ 𝓝 (1 : H) :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using mem_interior_iff_mem_nhds.mp hn)
    obtain ⟨m, -, hm⟩ := hV.basis.mem_iff.mp hN
    refine mem_of_superset ((nhds_stage_hasBasis hV _).mem_of_mem (i := m) trivial) fun y hy ↦ ?_
    have hsub : closedImage i V m ⊆ (fun x ↦ i b * x) ⁻¹' F n := by
      refine closure_minimal ?_ ((hF n).preimage (continuous_const.mul continuous_id))
      rintro _ ⟨c, hc, rfl⟩
      simpa using hm hc
    simpa [toStage] using hsub hy
  have hM : IsMeagre Oᶜ := (hO.isClosed_compl.isNowhereDense_iff.mpr
    (interior_eq_empty_iff_dense_compl.mpr (by rwa [compl_compl]))).isMeagre
  refine hM.mono (subset_compl_iff_disjoint_left.mpr (disjoint_left.mpr fun x hxO hx ↦ hx ?_))
  obtain ⟨n, hn⟩ := mem_iUnion.mp hxO
  have hxn : x ∈ {x : stage hV i | (x : G) ∈ F n} := interior_subset hn
  exact mem_iUnion.mpr ⟨n, hxn⟩

/-- A set of the third multiplicative class is a countable intersection of sets of the second
additive class. -/
theorem exists_isSigma_two_of_isPi_three {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
    {A : Set X} (hA : BorelHierarchy.IsPi X 3 A) :
    ∃ B : ℕ → Set X, (∀ n, BorelHierarchy.IsSigma X 2 (B n)) ∧ A = ⋂ n, B n := by
  let := pseudoMetrizableSpacePseudoMetric X
  rw [BorelHierarchy.IsPi] at hA
  generalize hα : (3 : Ordinal.{0}) = α at hA
  generalize hC : Aᶜ = C at hA
  cases hA with
  | openSet h => exact absurd hα (by norm_num)
  | lowerUnion β C hβ h =>
    refine ⟨fun n ↦ (C n)ᶜ, fun n ↦ (h n).mono (hβ n).1 ?_, ?_⟩
    · have h3 : β n < Order.succ 2 := by
        rw [Order.succ_eq_add_one, two_add_one_eq_three, hα]
        exact (hβ n).2
      exact Order.lt_succ_iff.mp h3
    · rw [← compl_iUnion, ← hC, compl_compl]

/-- Every set of the third multiplicative class that contains the range contains almost all of the
first stage. -/
theorem isMeagre_stage_diff_of_isPi_three [BaireSpace H] [PseudoMetrizableSpace G]
    (hV : CubeBasis V) (hi : Continuous i) {A : Set G} (hA : BorelHierarchy.IsPi G 3 A)
    (hR : ∀ a, i a ∈ A) : @IsMeagre _ (stageTopology hV i) {x : stage hV i | (x : G) ∉ A} := by
  let := stageTopology hV i
  obtain ⟨B, hB, rfl⟩ := exists_isSigma_two_of_isPi_three hA
  have hEq : {x : stage hV i | (x : G) ∉ ⋂ n, B n} = ⋃ n, {x : stage hV i | (x : G) ∉ B n} := by
    ext x
    simp
  rw [hEq]
  exact isMeagre_iUnion fun n ↦ isMeagre_stage_diff_of_isSigma_two hV hi (hB n)
    fun a ↦ mem_iInter.mp (hR a) n

end Stage

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- Solecki 1999, Lemma 2.3 and Claim 2, pp. 351–352: for [a Polish subgroup](hyp:H) of a Polish
group [the first stage is a Polish subgroup of the third multiplicative class. It contains the given
subgroup as a dense subgroup, and it is contained, up to a meagre set, in every set of the third
multiplicative class that contains the given subgroup. A sequence converges in it if and only if
the left and the right quotients by the limit lie eventually in the closures of the sets of a
basis at the identity](goal). -/
theorem solecki1999FirstStage (H : PolishSubgroup G) : Solecki1999FirstStageStatement H := by
  let : TopologicalSpace H.subgroup := H.topology
  have : PolishSpace H.subgroup := H.polish
  have : IsTopologicalGroup H.subgroup := H.topologicalGroup
  have hi : Continuous H.subgroup.subtype := H.continuous_inclusion
  obtain ⟨V, hV⟩ := exists_cubeBasis H.subgroup
  let S := stage hV H.subgroup.subtype
  let : TopologicalSpace S := stageTopology hV _
  have : IsTopologicalGroup S := stageTopology_isTopologicalGroup hV _
  have : PolishSpace S := polishSpace_stage hV hi
  let : MeasurableSpace S := borel S
  have : BorelSpace S := ⟨rfl⟩
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have hE : MeasurableEmbedding (S.subtype : S → G) :=
    (continuous_stage_subtype hV hi).measurableEmbedding Subtype.val_injective
  let K : PolishSubgroup G :=
    { subgroup := S
      topology := stageTopology hV _
      polish := ‹_›
      topologicalGroup := ‹_›
      borel_carrier := by simpa using hE.measurableSet_range
      borel_eq := hE.comap_eq.symm }
  have hle : H.subgroup ≤ K.subgroup := by
    simpa [K, S] using range_le_stage (i := H.subgroup.subtype) hV
  have hCarrier : (K.subgroup : Set G) = firstCarrier H := by
    ext g
    refine (mem_stage_iff hV).trans
      ⟨fun hg W hW h1 ↦ ?_, fun hg n ↦ hg _ (hV.isOpen n) (hV.one_mem n)⟩
    obtain ⟨n, -, hn⟩ := hV.basis.mem_iff.mp (hW.mem_nhds h1)
    obtain ⟨a, b, ha, hb⟩ := hg n
    exact ⟨a, b, closure_mono (image_mono hn) ha, closure_mono (image_mono hn) hb⟩
  refine ⟨K, hCarrier, isPi_three_stage hV, hle, denseRange_toStage hV,
    fun A hA hHA ↦ isMeagre_stage_diff_of_isPi_three hV hi hA fun a ↦ hHA a.2,
    V, ⟨hV.basis, hV.isOpen, hV.one_mem, hV.inv_eq, hV.cube⟩, fun u g ↦ ?_⟩
  refine ⟨fun h k ↦ ?_, fun h ↦ (nhds_stage_hasBasis hV g).tendsto_right_iff.mpr fun k _ ↦
    (h k).mono fun n hn ↦ hn.1⟩
  have h1 : Tendsto (fun n ↦ g⁻¹ * u n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := g⁻¹)).mul h
  have h2 : Tendsto (fun n ↦ u n * g⁻¹) atTop (𝓝 1) := by
    simpa using h.mul (tendsto_const_nhds (x := g⁻¹))
  have hN := (nhds_stage_hasBasis (i := H.subgroup.subtype) hV 1).mem_of_mem (i := k) trivial
  filter_upwards [h1 hN, h2 hN] with n hn1 hn2
  have e1 : ((1 : S) : G)⁻¹ * ((g : G)⁻¹ * (u n : G)) ∈ closedImage H.subgroup.subtype V k := hn1
  have e2 : ((1 : S) : G)⁻¹ * ((u n : G) * (g : G)⁻¹) ∈ closedImage H.subgroup.subtype V k := hn2
  rw [OneMemClass.coe_one, inv_one, one_mul] at e1 e2
  exact ⟨e1, e2⟩

#print axioms solecki1999FirstStage

end Papers.ComplexityPolishSubgroups20261115.Solecki
