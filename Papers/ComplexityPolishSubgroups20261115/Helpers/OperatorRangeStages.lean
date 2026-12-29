module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishRangeHomeomorph
public import Papers.ComplexityPolishSubgroups20261115.Helpers.C0SumBaireArguments
public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetIntrinsicConvexity
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceStageFunctoriality
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiSuccessorNeighborhoods

/-!
# The Solecki stages of an operator range as vector spaces

Let `T` be a continuous linear injection between separable Banach spaces. Its range, with the
topology of the domain, is a Polish subgroup of the target. This file regards the Solecki stages of
the range as vector spaces with their Polish topologies. It gives the linear maps between stages
that come from maps of pairs, and it describes the next stage by the closures of the images of
balls.
-/

@[expose] public section

noncomputable section

namespace Papers.ComplexityPolishSubgroups20261115.OperatorStage

open Set Filter Topology TopologicalSpace C0Sum

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SeparableSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]

local instance instPolishMultiplicative (Z : Type*) [NormedAddCommGroup Z] [CompleteSpace Z]
    [SeparableSpace Z] : PolishSpace (Multiplicative Z) := inferInstanceAs (PolishSpace Z)

/-- The range of a continuous linear injection with the topology of the domain. -/
def rangeSubgroup (T : E →L[ℝ] Y) (hT : Function.Injective T) :
    PolishSubgroup (Multiplicative Y) :=
  PolishSubgroup.ofContinuousInjectiveHom T.toLinearMap.toAddMonoidHom.toMultiplicative
    T.continuous hT

variable (T : E →L[ℝ] Y) (hT : Function.Injective T)

theorem mem_rangeSubgroup {y : Y} :
    Multiplicative.ofAdd y ∈ (rangeSubgroup T hT).subgroup ↔ y ∈ range T := Iff.rfl

theorem stable (a : CountableOrdinal) :
    RealScalarStable (soleckiStage (rangeSubgroup T hT) a).subgroup := by
  intro c x hx
  let f : Multiplicative Y →* Multiplicative Y :=
    (c • ContinuousLinearMap.id ℝ Y).toLinearMap.toAddMonoidHom.toMultiplicative
  refine soleckiStage_mapsTo (rangeSubgroup T hT) (rangeSubgroup T hT) f
    (c • ContinuousLinearMap.id ℝ Y).continuous ?_ a hx
  rintro _ ⟨e, rfl⟩
  exact ⟨Multiplicative.ofAdd (c • e.toAdd), T.map_smul c e.toAdd⟩

/-- A Solecki stage of the range, as a vector space. -/
def Space (a : CountableOrdinal) : Type _ :=
  realSubmoduleOfStable (soleckiStage (rangeSubgroup T hT) a).subgroup (stable T hT a)

variable (a : CountableOrdinal)

instance : AddCommGroup (Space T hT a) := inferInstanceAs (AddCommGroup (realSubmoduleOfStable
  (soleckiStage (rangeSubgroup T hT) a).subgroup (stable T hT a)))

instance : Module ℝ (Space T hT a) := inferInstanceAs (Module ℝ (realSubmoduleOfStable
  (soleckiStage (rangeSubgroup T hT) a).subgroup (stable T hT a)))

instance : TopologicalSpace (Space T hT a) :=
  (soleckiStage (rangeSubgroup T hT) a).intrinsicRealTopology (stable T hT a)

instance : PolishSpace (Space T hT a) :=
  (soleckiStage (rangeSubgroup T hT) a).intrinsicRealTopology_polish (stable T hT a)

instance : IsTopologicalAddGroup (Space T hT a) :=
  (soleckiStage (rangeSubgroup T hT) a).intrinsicRealTopology_addGroup (stable T hT a)

/-- The inclusion of a stage in the target. -/
def val : Space T hT a →ₗ[ℝ] Y :=
  (realSubmoduleOfStable (soleckiStage (rangeSubgroup T hT) a).subgroup (stable T hT a)).subtype

theorem val_injective : Function.Injective (val T hT a) := Subtype.val_injective

theorem continuous_val : Continuous (val T hT a) :=
  (soleckiStage (rangeSubgroup T hT) a).continuous_inclusion

theorem mem_stage (y : Space T hT a) :
    Multiplicative.ofAdd (val T hT a y) ∈ (soleckiStage (rangeSubgroup T hT) a).subgroup :=
  y.property

/-- An additive map into a stage is continuous if its composition with the inclusion is. -/
theorem continuous_of_val {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [BaireSpace V] (f : V →ₗ[ℝ] Space T hT a)
    (hf : Continuous fun x ↦ val T hT a (f x)) : Continuous f :=
  (soleckiStage (rangeSubgroup T hT) a).intrinsicRealLift_continuous (stable T hT a)
    f.toAddMonoidHom hf

theorem continuous_smul_left (c : ℝ) : Continuous fun x : Space T hT a ↦ c • x :=
  continuous_of_val T hT a (c • LinearMap.id) (by
    have h : (fun x : Space T hT a ↦ val T hT a ((c • LinearMap.id : _ →ₗ[ℝ] _) x)) =
        fun x ↦ c • val T hT a x := by
      funext x
      exact map_smul (val T hT a) c x
    rw [h]
    exact (continuous_val T hT a).const_smul c)

theorem continuous_smul_right (x : Space T hT a) : Continuous fun c : ℝ ↦ c • x :=
  continuous_of_val T hT a (LinearMap.toSpanSingleton ℝ _ x) (by
    have h : (fun c : ℝ ↦ val T hT a (LinearMap.toSpanSingleton ℝ _ x c)) =
        fun c ↦ c • val T hT a x := by
      funext c
      exact map_smul (val T hT a) c x
    rw [h]
    exact continuous_id.smul continuous_const)

/-- The map of the domain into a stage. -/
def incl : E →ₗ[ℝ] Space T hT a where
  toFun e := ⟨T e, soleckiStage_contains (rangeSubgroup T hT) a ⟨Multiplicative.ofAdd e, rfl⟩⟩
  map_add' e d := Subtype.ext (T.map_add e d)
  map_smul' c e := Subtype.ext (T.map_smul c e)

@[simp] theorem val_incl (e : E) : val T hT a (incl T hT a e) = T e := rfl

theorem continuous_incl : Continuous (incl T hT a) :=
  continuous_of_val T hT a (incl T hT a) T.continuous

theorem incl_injective : Function.Injective (incl T hT a) :=
  fun _ _ h ↦ hT (congrArg (val T hT a) h)

theorem mem_range_incl {y : Space T hT a} : y ∈ range (incl T hT a) ↔ val T hT a y ∈ range T := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e, rfl⟩
  · rintro ⟨e, he⟩
    exact ⟨e, val_injective T hT a he⟩

theorem denseRange_incl : DenseRange (incl T hT a) := by
  have hsub : (range (soleckiCarrierStage (rangeSubgroup T hT) a).sourceMap :
      Set (Space T hT a)) ⊆ range (incl T hT a) := by
    rintro _ ⟨⟨_, e, rfl⟩, rfl⟩
    refine ⟨e.toAdd, Subtype.ext ?_⟩
    have h := congrArg (fun f : (rangeSubgroup T hT).subgroup →* Multiplicative Y ↦ f ⟨_, e, rfl⟩)
      (soleckiCarrierStage (rangeSubgroup T hT) a).sourceMap_to_ambient
    exact h.symm
  exact fun y ↦ closure_mono hsub (soleckiStage_sourceDense (rangeSubgroup T hT) a y)

/-- The inclusion of the next stage. -/
def step : Space T hT a.succ →ₗ[ℝ] Space T hT a where
  toFun y := ⟨val T hT a.succ y, soleckiStage_antitone (rangeSubgroup T hT) a a.succ
    (by rw [CountableOrdinal.succ_val]; exact (lt_add_one a.val).le) (mem_stage T hT a.succ y)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem val_step (y : Space T hT a.succ) :
    val T hT a (step T hT a y) = val T hT a.succ y := rfl

theorem step_incl (e : E) : step T hT a (incl T hT a.succ e) = incl T hT a e := rfl

/-- The domain is homeomorphic to its range. -/
def rangeHomeo : @Homeomorph (Multiplicative E) (rangeSubgroup T hT).subgroup inferInstance
    (rangeSubgroup T hT).topology :=
  PolishSubgroup.rangeHomeomorph T.toLinearMap.toAddMonoidHom.toMultiplicative T.continuous hT

theorem coe_rangeHomeo (e : E) :
    ((rangeHomeo T hT (Multiplicative.ofAdd e) : (rangeSubgroup T hT).subgroup) :
      Multiplicative Y) = Multiplicative.ofAdd (T e) :=
  PolishSubgroup.coe_rangeHomeomorph_apply T.toLinearMap.toAddMonoidHom.toMultiplicative
    T.continuous hT _

/-- The preimage of a vector of the range. -/
def rangeInv (h : (rangeSubgroup T hT).subgroup) : E :=
  ((@Homeomorph.toEquiv _ _ _ (rangeSubgroup T hT).topology (rangeHomeo T hT)).symm h).toAdd

theorem continuous_rangeInv :
    @Continuous _ _ (rangeSubgroup T hT).topology inferInstance (rangeInv T hT) :=
  @Homeomorph.continuous_invFun _ _ _ (rangeSubgroup T hT).topology (rangeHomeo T hT)

theorem rangeInv_eq (h : (rangeSubgroup T hT).subgroup) {e : E}
    (he : (h : Multiplicative Y) = Multiplicative.ofAdd (T e)) : rangeInv T hT h = e :=
  congrArg Multiplicative.toAdd
    ((@Homeomorph.toEquiv _ _ _ (rangeSubgroup T hT).topology (rangeHomeo T hT)).symm_apply_eq.mpr
      (Subtype.ext (he.trans (coe_rangeHomeo T hT e).symm)))

theorem stage_succ_le : (soleckiStage (rangeSubgroup T hT) a.succ).subgroup ≤
    (soleckiStage (rangeSubgroup T hT) a).subgroup :=
  soleckiStage_antitone (rangeSubgroup T hT) a a.succ
    (by rw [CountableOrdinal.succ_val]; exact (lt_add_one a.val).le)

/-- The closure in a stage of the image of a ball is a neighbourhood of zero in the next stage. -/
theorem step_preimage_mem_nhds {δ : ℝ} (hδ : 0 < δ) :
    {y | step T hT a y ∈ ballClosure (incl T hT a) δ} ∈ 𝓝 (0 : Space T hT a.succ) := by
  let H := rangeSubgroup T hT
  let _ : TopologicalSpace H.subgroup := H.topology
  let W : Set H.subgroup := rangeInv T hT ⁻¹' Metric.ball (0 : E) δ
  have hW : IsOpen W :=
    (Metric.isOpen_ball (x := (0 : E)) (ε := δ)).preimage (continuous_rangeInv T hT)
  have h1 : (1 : H.subgroup) ∈ W := by
    have h2 := rangeInv_eq T hT 1 (e := 0) (by
      rw [map_zero, ofAdd_zero]
      exact H.subgroup.coe_one)
    change rangeInv T hT 1 ∈ Metric.ball (0 : E) δ
    rw [h2]
    exact Metric.mem_ball_self hδ
  have hb := (soleckiStage_succ_hasBasis_one H a (stage_succ_le T hT a)).mem_of_mem
    (i := W) ⟨hW, h1⟩
  refine mem_of_superset (α := Space T hT a.succ) hb fun y hy ↦ ?_
  have hsub : (PolishSubgroup.inclusion (soleckiStage_contains H a) '' W : Set (Space T hT a)) ⊆
      incl T hT a '' Metric.closedBall 0 δ := by
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨e, he⟩ := h.property
    have h2 := rangeInv_eq T hT h (e := e.toAdd) he.symm
    have h3 : rangeInv T hT h ∈ Metric.ball (0 : E) δ := hh
    rw [h2] at h3
    exact ⟨e.toAdd, Metric.ball_subset_closedBall h3, Subtype.ext he⟩
  exact closure_mono hsub hy

/-- Every neighbourhood of zero in the next stage contains the trace of the closure of the image of
some ball. -/
theorem exists_step_preimage_subset {N : Set (Space T hT a.succ)}
    (hN : N ∈ 𝓝 (0 : Space T hT a.succ)) :
    ∃ δ > 0, ∀ y, step T hT a y ∈ ballClosure (incl T hT a) δ → y ∈ N := by
  let H := rangeSubgroup T hT
  let _ : TopologicalSpace H.subgroup := H.topology
  obtain ⟨W, ⟨hW, h1⟩, hWN⟩ :=
    (soleckiStage_succ_hasBasis_one H a (stage_succ_le T hT a)).mem_iff.mp hN
  let U : Set E := {e | rangeHomeo T hT (Multiplicative.ofAdd e) ∈ W}
  have hU : IsOpen U := hW.preimage (rangeHomeo T hT).continuous
  have h0 : (0 : E) ∈ U := by
    have h2 : rangeHomeo T hT (Multiplicative.ofAdd 0) = 1 :=
      Subtype.ext ((coe_rangeHomeo T hT 0).trans (by rw [map_zero, ofAdd_zero, H.subgroup.coe_one]))
    change rangeHomeo T hT (Multiplicative.ofAdd 0) ∈ W
    rwa [h2]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  refine ⟨δ / 2, half_pos hδ, fun y hy ↦ hWN ?_⟩
  have hsub : incl T hT a '' Metric.closedBall 0 (δ / 2) ⊆
      (PolishSubgroup.inclusion (soleckiStage_contains H a) '' W : Set (Space T hT a)) := by
    rintro _ ⟨e, he, rfl⟩
    refine ⟨rangeHomeo T hT (Multiplicative.ofAdd e), hball ?_, Subtype.ext (coe_rangeHomeo T hT e)⟩
    rw [mem_closedBall_zero_iff] at he
    rw [mem_ball_zero_iff]
    linarith
  exact closure_mono hsub hy

/-- If the range equals the next stage, the closures of the images of balls control the norm. -/
theorem exists_norm_le_of_stage_succ
    (h : (soleckiStage (rangeSubgroup T hT) a.succ).subgroup ≤ (rangeSubgroup T hT).subgroup) :
    ∃ δ > 0, ∀ e, incl T hT a e ∈ ballClosure (incl T hT a) δ → ‖e‖ ≤ 1 := by
  let H := rangeSubgroup T hT
  let _ : TopologicalSpace H.subgroup := H.topology
  let φ : Space T hT a.succ → E := fun y ↦ rangeInv T hT (PolishSubgroup.inclusion h y)
  have hφ : Continuous φ :=
    (continuous_rangeInv T hT).comp (PolishSubgroup.continuous_subgroup_inclusion h)
  have hφe (e : E) : φ (incl T hT a.succ e) = e :=
    rangeInv_eq T hT (PolishSubgroup.inclusion h (incl T hT a.succ e)) rfl
  have hN : φ ⁻¹' Metric.closedBall 0 1 ∈ 𝓝 (0 : Space T hT a.succ) := by
    refine hφ.continuousAt ?_
    have h0 : φ 0 = 0 := by
      have h1 := hφe 0
      rwa [map_zero] at h1
    rw [h0]
    exact Metric.closedBall_mem_nhds 0 one_pos
  obtain ⟨δ, hδ, hsub⟩ := exists_step_preimage_subset T hT a hN
  refine ⟨δ, hδ, fun e he ↦ ?_⟩
  have h1 := hsub (incl T hT a.succ e) he
  rw [mem_preimage, hφe, mem_closedBall_zero_iff] at h1
  exact h1

/-- The next stage is the range if the range contains every vector that it approximates modulo the
closures of the images of balls. -/
theorem stage_succ_le_range (h : ∀ y : Space T hT a,
      (∀ t > 0, ∃ e, y - incl T hT a e ∈ ballClosure (incl T hT a) t) → y ∈ range (incl T hT a)) :
    (soleckiStage (rangeSubgroup T hT) a.succ).subgroup ≤ (rangeSubgroup T hT).subgroup := by
  intro x hx
  let y : Space T hT a.succ := ⟨x.toAdd, hx⟩
  have h1 : step T hT a y ∈ range (incl T hT a) := by
    refine h _ fun t ht ↦ ?_
    have hN : {z | y - z ∈ {w | step T hT a w ∈ ballClosure (incl T hT a) t}} ∈ 𝓝 y := by
      have hcont : Continuous fun z : Space T hT a.succ ↦ y - z :=
        continuous_const.sub continuous_id
      refine hcont.continuousAt ?_
      rw [sub_self]
      exact step_preimage_mem_nhds T hT a ht
    obtain ⟨z, hz, e, rfl⟩ := mem_closure_iff_nhds.mp (denseRange_incl T hT a.succ y) _ hN
    exact ⟨e, hz⟩
  exact (mem_range_incl T hT a).mp h1

section Maps

variable {E' Y' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [SeparableSpace E'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
  [SeparableSpace Y'] (T' : E' →L[ℝ] Y') (hT' : Function.Injective T')

/-- The map of stages that is induced by a continuous linear map of pairs. -/
def map (g : Y →L[ℝ] Y') (hg : ∀ e, g (T e) ∈ range T') :
    Space T hT a →ₗ[ℝ] Space T' hT' a where
  toFun y := ⟨g (val T hT a y), soleckiStage_mapsTo (rangeSubgroup T hT) (rangeSubgroup T' hT')
    g.toLinearMap.toAddMonoidHom.toMultiplicative g.continuous
    (by rintro _ ⟨e, rfl⟩; exact hg e.toAdd) a (mem_stage T hT a y)⟩
  map_add' x y := Subtype.ext (by
    change g (val T hT a (x + y)) = g (val T hT a x) + g (val T hT a y)
    rw [map_add, map_add])
  map_smul' c x := Subtype.ext (by
    change g (val T hT a (c • x)) = c • g (val T hT a x)
    rw [map_smul, map_smul])

@[simp] theorem val_map (g : Y →L[ℝ] Y') (hg : ∀ e, g (T e) ∈ range T') (y : Space T hT a) :
    val T' hT' a (map T hT a T' hT' g hg y) = g (val T hT a y) := rfl

theorem continuous_map (g : Y →L[ℝ] Y') (hg : ∀ e, g (T e) ∈ range T') :
    Continuous (map T hT a T' hT' g hg) :=
  continuous_of_val T' hT' a _ (g.continuous.comp (continuous_val T hT a))

end Maps

end Papers.ComplexityPolishSubgroups20261115.OperatorStage
