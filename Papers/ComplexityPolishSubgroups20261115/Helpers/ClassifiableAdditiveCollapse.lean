module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.AnalyticBaire
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BaireRestriction
public import Papers.ComplexityPolishSubgroups20261115.Foundations.ClosedCosetCover
public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishGDeltaSubspace
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CosetOrbitAction
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CosetOrbitPointclasses
public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchAdditiveCollapse
public import Papers.ComplexityPolishSubgroups20261115.Helpers.Relativize
public import Papers.ComplexityPolishSubgroups20261115.Helpers.VaughtDenseGDelta

/-!
# The additive collapse for classifiable coset relations

Let `φ : N → K` be a continuous homomorphism of Polish groups, and let `f` be a Borel map from `K`
to a space with a continuous action of a Polish group `Γ` such that two points of `K` are in the
same coset of the range of `φ` exactly if their images are in the same orbit. Assume that `Γ` has a
countable basis that is invariant under right translations, as the group of all permutations of the
natural numbers has. If the range of `φ` is of additive class three, then it is of additive class
two.

The proof is a direct Baire category argument. It uses neither the boundedness of Scott ranks nor a
change of topology. For a basic open set `Q` of `Γ` and a point `x`, the *piece* of `x` is the set
of the points `y` of a comeagre set, on which `f` is continuous, with `f y ∈ Q • f x`. The *type* of
`x` is the set of the basic open sets of `K` that meet its piece.

* Each point has a piece that is, on some open set, nonempty and densely covered by one of the
  countably many `G_δ` sets that make up the range (`exists_mem_trace`).
* Two points with such pieces and with the same type are in the same coset, because the two cosets
  are comeagre in the same closed set (`inv_mul_mem_range_of_same_type`).
* On a coset, only countably many types occur, and the type depends continuously on the point of a
  comeagre set. So a neighbourhood of the identity of `N` has its closure, near the identity of `K`,
  inside the range.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.ClassifiableCollapse

open Set Topology TopologicalSpace Filter BorelHierarchy AnalyticBaire

/-! ## Generalities on Baire category -/

/-- A set with the Baire property that is not meagre is comeagre in some open set that it meets. -/
theorem exists_open_of_not_isMeagre {Y : Type*} [TopologicalSpace Y] [BaireSpace Y] {E : Set Y}
    (hE : BaireMeasurableSet E) (h : ¬ IsMeagre E) :
    ∃ O, IsOpen O ∧ ¬ IsMeagre (O ∩ E) ∧ IsMeagre (O \ E) := by
  obtain ⟨O, hO, hne, hOE⟩ := VaughtTransforms.exists_open_of_baireMeasurable_nonmeagre hE h
  refine ⟨O, hO, fun h' ↦ not_isMeagre_of_isOpen hO hne ?_, hOE⟩
  simpa only [inter_union_sdiff] using h'.union hOE

/-- Countably many sets with the Baire property are relatively open in one comeagre set. -/
theorem exists_residual_forall_open {Y ι : Type*} [TopologicalSpace Y] [Countable ι]
    {E : ι → Set Y} (hE : ∀ i, BaireMeasurableSet (E i)) :
    ∃ W ∈ residual Y, ∀ i, ∃ O, IsOpen O ∧ ∀ x ∈ W, x ∈ E i ↔ x ∈ O := by
  choose O hO hEO using fun i ↦ (hE i).residualEq_isOpen
  refine ⟨⋂ i, {x | x ∈ E i ↔ x ∈ O i}, countable_iInter_mem.mpr fun i ↦ ?_, fun i ↦
    ⟨O i, hO i, fun x hx ↦ mem_iInter.mp hx i⟩⟩
  exact (hEO i).mono fun x hx ↦ iff_of_eq hx

/-- A set that is not meagre meets every comeagre set. -/
theorem exists_mem_of_not_isMeagre {Y : Type*} [TopologicalSpace Y] {E R : Set Y}
    (h : ¬ IsMeagre E) (hR : R ∈ residual Y) : ∃ x ∈ E, x ∈ R := by
  by_contra! hne
  refine h (IsMeagre.mono (s := Rᶜ) (fun x hx ↦ hne x hx) ?_)
  rwa [IsMeagre, compl_compl]

variable {N K : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [PolishSpace N]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [PolishSpace K]

/-- A comeagre set of `K` contains comeagrely many points of the coset of a comeagre set of points
(one half of the theorem of Kuratowski and Ulam). -/
theorem residual_mul_mem {φ : N →* K} (hφ : Continuous φ) {R : Set K} (hR : R ∈ residual K) :
    {x : K | {n : N | x * φ n ∈ R} ∈ residual N} ∈ residual K := by
  obtain ⟨T, hTR, hT, hTd⟩ := mem_residual.mp hR
  let _ : MulAction N K := CosetComplexity.rightCosetAction φ
  have : ContinuousSMul N K := ⟨CosetComplexity.continuous_rightCosetAction_smul φ hφ⟩
  obtain ⟨h1, h2⟩ := VaughtTransforms.isGδ_dense_star_univ (G := N) hT hTd
  refine Filter.mem_of_superset (residual_of_dense_Gδ h1 h2) fun x hx ↦ ?_
  have h3 : IsMeagre {n : N | n ∈ univ ∧ x * (φ n)⁻¹ ∉ T} := hx
  have h4 := h3.preimage_of_isOpenMap (continuous_inv (G := N)) (Homeomorph.inv N).isOpenMap
  refine Filter.mem_of_superset h4 fun n hn ↦ hTR ?_
  by_contra h5
  exact hn ⟨trivial, by simpa using h5⟩

/-! ## Pieces and types -/

variable {Γ X : Type*} [Group Γ] [TopologicalSpace Γ] [PolishSpace Γ]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [MulAction Γ X] [ContinuousSMul Γ X]

/-- The points `y` of `C` with `f y ∈ Q • f x`. -/
def piece (C : Set K) (f : K → X) (Q : Set Γ) (x : K) : Set K :=
  {y | y ∈ C ∧ ∃ h ∈ Q, f y = h • f x}

/-- The points whose piece meets `U`. -/
def hits (C : Set K) (f : K → X) (Q : Set Γ) (U : Set K) : Set K :=
  {x | (piece C f Q x ∩ U).Nonempty}

/-- The points whose piece meets `U` in a point of the translate of `F`. -/
def hitsIn (C : Set K) (f : K → X) (Q : Set Γ) (F U : Set K) : Set K :=
  {x | ∃ y ∈ piece C f Q x ∩ U, x⁻¹ * y ∈ F}

/-- The points whose piece meets `U` and is densely covered there by the translate of `F`. -/
def trace (C : Set K) (f : K → X) (Q : Set Γ) (F U : Set K) : Set K :=
  hits C f Q U ∩ ⋂ U' : {U' : countableBasis K // (U' : Set K) ⊆ U},
    (hits C f Q U'.1)ᶜ ∪ hitsIn C f Q F U'.1

omit [Group K] [IsTopologicalGroup K] [Group Γ] in
theorem baireMeasurableSet_proj {E : Set (K × (K × Γ))}
    (hE : @MeasurableSet _ (borel (K × (K × Γ))) E) :
    BaireMeasurableSet {x : K | ∃ y h, (x, y, h) ∈ E} := by
  let _ : MeasurableSpace (K × (K × Γ)) := borel _
  have : BorelSpace (K × (K × Γ)) := ⟨rfl⟩
  have h : {x : K | ∃ y h, (x, y, h) ∈ E} = Prod.fst '' E := by
    ext x
    exact ⟨fun ⟨y, h, hx⟩ ↦ ⟨_, hx, rfl⟩, fun ⟨p, hp, hx⟩ ↦ ⟨p.2.1, p.2.2, hx ▸ hp⟩⟩
  rw [h]
  exact (hE.analyticSet.image_of_continuous continuous_fst).baireMeasurableSet

omit [Group K] [IsTopologicalGroup K] in
theorem measurableSet_graph {f : K → X} (hf : @Measurable K X (borel K) (borel X) f) {C U : Set K}
    (hC : IsGδ C) (hU : IsOpen U) {Q : Set Γ} (hQ : IsOpen Q) :
    @MeasurableSet _ (borel (K × (K × Γ)))
      {p | (p.2.1 ∈ C ∧ p.2.2 ∈ Q ∧ f p.2.1 = p.2.2 • f p.1) ∧ p.2.1 ∈ U} := by
  let _ : MeasurableSpace K := borel K
  let _ : MeasurableSpace Γ := borel Γ
  let _ : MeasurableSpace X := borel X
  have : BorelSpace K := ⟨rfl⟩
  have : BorelSpace Γ := ⟨rfl⟩
  have : BorelSpace X := ⟨rfl⟩
  rw [← BorelSpace.measurable_eq (α := K × (K × Γ))]
  have h1 : Measurable fun p : K × (K × Γ) ↦ p.2.1 := measurable_snd.fst
  have h2 : Measurable fun p : K × (K × Γ) ↦ p.2.2 := measurable_snd.snd
  have h3 : Measurable fun p : K × (K × Γ) ↦ p.2.2 • f p.1 :=
    (continuous_smul (M := Γ) (X := X)).measurable.comp (h2.prodMk (hf.comp measurable_fst))
  exact ((h1 hC.measurableSet).inter ((h2 hQ.measurableSet).inter
    (measurableSet_eq_fun (hf.comp h1) h3))).inter (h1 hU.measurableSet)

omit [Group K] [IsTopologicalGroup K] in
theorem baireMeasurableSet_hits {f : K → X} (hf : @Measurable K X (borel K) (borel X) f)
    {C U : Set K} (hC : IsGδ C) (hU : IsOpen U) {Q : Set Γ} (hQ : IsOpen Q) :
    BaireMeasurableSet (hits C f Q U) := by
  refine (congrArg BaireMeasurableSet ?_).mp
    (baireMeasurableSet_proj (measurableSet_graph hf hC hU hQ))
  ext x
  constructor
  · rintro ⟨y, h, ⟨h1, h2, h3⟩, h4⟩
    exact ⟨y, ⟨h1, h, h2, h3⟩, h4⟩
  · rintro ⟨y, ⟨h1, h, h2, h3⟩, h4⟩
    exact ⟨y, h, ⟨h1, h2, h3⟩, h4⟩

theorem baireMeasurableSet_hitsIn {f : K → X} (hf : @Measurable K X (borel K) (borel X) f)
    {C U F : Set K} (hC : IsGδ C) (hU : IsOpen U) (hF : IsGδ F) {Q : Set Γ} (hQ : IsOpen Q) :
    BaireMeasurableSet (hitsIn C f Q F U) := by
  have hF' : @MeasurableSet _ (borel (K × (K × Γ))) {p | p.1⁻¹ * p.2.1 ∈ F} := by
    let _ : MeasurableSpace (K × (K × Γ)) := borel _
    have : BorelSpace (K × (K × Γ)) := ⟨rfl⟩
    exact (IsGδ.preimage (f := fun p : K × (K × Γ) ↦ p.1⁻¹ * p.2.1)
      (continuous_fst.inv.mul continuous_snd.fst) hF).measurableSet
  refine (congrArg BaireMeasurableSet ?_).mp
    (baireMeasurableSet_proj ((measurableSet_graph hf hC hU hQ).inter hF'))
  ext x
  constructor
  · rintro ⟨y, h, ⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
    exact ⟨y, ⟨⟨h1, h, h2, h3⟩, h4⟩, h5⟩
  · rintro ⟨y, ⟨⟨h1, h, h2, h3⟩, h4⟩, h5⟩
    exact ⟨y, h, ⟨⟨h1, h2, h3⟩, h4⟩, h5⟩

theorem baireMeasurableSet_trace {f : K → X} (hf : @Measurable K X (borel K) (borel X) f)
    {C U F : Set K} (hC : IsGδ C) (hU : IsOpen U) (hF : IsGδ F) {Q : Set Γ} (hQ : IsOpen Q) :
    BaireMeasurableSet (trace C f Q F U) := by
  have : Countable (countableBasis K) := (countable_countableBasis K).to_subtype
  exact (baireMeasurableSet_hits hf hC hU hQ).inter (.iInter fun U' ↦
    (baireMeasurableSet_hits hf hC (isOpen_of_mem_countableBasis U'.1.2) hQ).compl.union
      (baireMeasurableSet_hitsIn hf hC (isOpen_of_mem_countableBasis U'.1.2) hF hQ))

omit [IsTopologicalGroup K] [SecondCountableTopology X] in
/-- Each point of `C` has a piece that is densely covered, on some open set, by one of countably
many sets that make up the coset. -/
theorem exists_mem_trace {ι : Type*} {Q : ι → Set Γ} (hQ : IsTopologicalBasis (range Q))
    {f : K → X} {C : Set K} (hC : IsGδ C) (hfC : ContinuousOn f C) {H : Subgroup K}
    (hred : ∀ x y, (∃ h : Γ, f y = h • f x) → x⁻¹ * y ∈ H) {F : ℕ → Set K}
    (hF : (H : Set K) ⊆ ⋃ j, F j) {x : K} (hx : x ∈ C) :
    ∃ i, ∃ U : countableBasis K, ∃ j, x ∈ trace C f (Q i) (F j) U := by
  let G : Set (K × Γ) := Prod.fst ⁻¹' C
  have hG : IsGδ G := IsGδ.preimage continuous_fst hC
  let P : Set (K × Γ) := {p | p.1 ∈ C ∧ f p.1 = p.2 • f x}
  have hPG : IsClosed ((↑) ⁻¹' P : Set G) := by
    have h1 : Continuous fun p : G ↦ f p.1.1 :=
      hfC.comp_continuous (continuous_fst.comp continuous_subtype_val) fun p ↦ p.2
    have h2 : Continuous fun p : G ↦ p.1.2 • f x :=
      (continuous_snd.comp continuous_subtype_val).smul continuous_const
    convert isClosed_eq h1 h2 using 1
    ext p
    exact and_iff_right p.2
  obtain ⟨T, hT, hTP⟩ := isClosed_induced_iff.mp hPG
  have hP : P = G ∩ T := by
    ext p
    constructor
    · intro hp
      exact ⟨hp.1, (Set.ext_iff.mp hTP ⟨p, hp.1⟩).mpr hp⟩
    · rintro ⟨hpG, hpT⟩
      exact (Set.ext_iff.mp hTP ⟨p, hpG⟩).mp hpT
  have hPδ : IsGδ P := by
    let _ : PseudoMetricSpace (K × Γ) := pseudoMetrizableSpacePseudoMetric _
    rw [hP]
    exact hG.inter hT.isGδ
  have : PolishSpace P := polishSpace_of_isGDelta hPδ
  have : Nonempty P := ⟨⟨(x, 1), hx, (one_smul Γ (f x)).symm⟩⟩
  let E (j : ℕ) : Set P := {p | x⁻¹ * p.1.1 ∈ F j}
  have hcover : ⋃ j, closure (E j) = univ := by
    refine eq_univ_of_forall fun p ↦ ?_
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hF (hred x p.1.1 ⟨p.1.2, p.2.2⟩))
    exact mem_iUnion.mpr ⟨j, subset_closure hj⟩
  obtain ⟨j, p, hp⟩ := nonempty_interior_of_iUnion_of_closed (fun _ ↦ isClosed_closure) hcover
  obtain ⟨O, hO, hOp⟩ := isOpen_induced_iff.mp (isOpen_interior (s := closure (E j)))
  have hpO : p.1 ∈ O := by
    change p ∈ (↑) ⁻¹' O
    rwa [hOp]
  obtain ⟨_, ⟨U, hU, _, ⟨i, rfl⟩, rfl⟩, hpU, hUO⟩ :=
    ((isBasis_countableBasis K).prod hQ).exists_subset_of_mem_open hpO hO
  refine ⟨i, ⟨U, hU⟩, j, ⟨p.1.1, ⟨p.2.1, p.1.2, hpU.2, p.2.2⟩, hpU.1⟩, mem_iInter.mpr fun U' ↦ ?_⟩
  by_cases hit : x ∈ hits C f (Q i) U'.1
  · right
    obtain ⟨y, ⟨hyC, h, hh, hy⟩, hyU⟩ := hit
    let q : P := ⟨(y, h), hyC, hy⟩
    have hqO : q ∈ interior (closure (E j)) := by
      rw [← hOp]
      exact hUO ⟨U'.2 hyU, hh⟩
    have hopen : IsOpen ((↑) ⁻¹' ((U'.1 : Set K) ×ˢ Q i) : Set P) :=
      ((isOpen_of_mem_countableBasis U'.1.2).prod (hQ.isOpen (mem_range_self i))).preimage
        continuous_subtype_val
    obtain ⟨r, hr, hrE⟩ := mem_closure_iff.mp (interior_subset hqO) _ hopen ⟨hyU, hh⟩
    exact ⟨r.1.1, ⟨⟨r.2.1, r.1.2, hr.2, r.2.2⟩, hr.1⟩, hrE⟩
  · exact Or.inl hit

omit [TopologicalSpace Γ] [PolishSpace Γ] [TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [ContinuousSMul Γ X] in
/-- Two points with densely covered pieces and the same type are in the same coset. -/
theorem inv_mul_mem_of_same_type {f : K → X} {C F U : Set K} (hF : IsGδ F) (hU : IsOpen U)
    {Q : Set Γ} {H : Subgroup K} (hFH : F ⊆ H) {x x' : K} (hx : x ∈ trace C f Q F U)
    (hx' : x' ∈ trace C f Q F U)
    (htype : ∀ U' : countableBasis K, x ∈ hits C f Q U' ↔ x' ∈ hits C f Q U') : x⁻¹ * x' ∈ H := by
  let Z : Set K := closure (piece C f Q x ∩ U)
  have hZ : IsClosed Z := isClosed_closure
  have : PolishSpace Z := hZ.polishSpace
  have : Nonempty Z := ⟨⟨hx.1.some, subset_closure hx.1.some_mem⟩⟩
  have hdense (z : K) (hz : z ∈ trace C f Q F U)
      (hzt : ∀ U' : countableBasis K, x ∈ hits C f Q U' ↔ z ∈ hits C f Q U') :
      Dense {w : Z | z⁻¹ * w.1 ∈ F} := by
    have hsub : piece C f Q z ∩ U ⊆ Z := by
      rintro y ⟨hyz, hyU⟩
      refine mem_closure_iff.mpr fun O hO hyO ↦ ?_
      obtain ⟨B, hB, hyB, hBO⟩ :=
        (isBasis_countableBasis K).exists_subset_of_mem_open (mem_inter hyO hyU) (hO.inter hU)
      obtain ⟨w, hw, hwB⟩ := (hzt ⟨B, hB⟩).mpr ⟨y, hyz, hyB⟩
      exact ⟨w, (hBO hwB).1, hw, (hBO hwB).2⟩
    refine dense_iff_inter_open.mpr ?_
    rintro O hO ⟨w, hw⟩
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.mp hO
    obtain ⟨y, hyO, hyx, hyU⟩ := mem_closure_iff.mp w.2 O' hO' hw
    obtain ⟨B, hB, hyB, hBO⟩ :=
      (isBasis_countableBasis K).exists_subset_of_mem_open (mem_inter hyO hyU) (hO'.inter hU)
    have hzB : z ∈ hits C f Q B := (hzt ⟨B, hB⟩).mp ⟨y, hyx, hyB⟩
    obtain ⟨v, ⟨hv, hvB⟩, hvF⟩ := (mem_iInter.mp hz.2 ⟨⟨B, hB⟩, fun w hw ↦ (hBO hw).2⟩).resolve_left
      fun h ↦ h hzB
    exact ⟨⟨v, hsub ⟨hv, (hBO hvB).2⟩⟩, (hBO hvB).1, hvF⟩
  have hG (z : K) : IsGδ {w : Z | z⁻¹ * w.1 ∈ F} :=
    IsGδ.preimage (f := fun w : Z ↦ z⁻¹ * w.1) (continuous_const.mul continuous_subtype_val) hF
  obtain ⟨w, hw, hw'⟩ := (Dense.inter_of_Gδ (hG x) (hG x') (hdense x hx fun _ ↦ Iff.rfl)
    (hdense x' hx' htype)).nonempty
  have h := H.mul_mem (hFH hw) (H.inv_mem (hFH hw'))
  simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using h

/-! ## Types along a coset -/

omit [Group K] [IsTopologicalGroup K] [PolishSpace K] [TopologicalSpace K] [TopologicalSpace Γ]
  [PolishSpace Γ] [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ContinuousSMul Γ X] in
/-- The type of a point of a coset is one of countably many types of a fixed point. -/
theorem exists_hits_iff {ι : Type*} {Q : ι → Set Γ}
    (hinv : ∀ i (g : Γ), ∃ j, ∀ h, h ∈ Q j ↔ h * g⁻¹ ∈ Q i) (C : Set K) (f : K → X) (i : ι)
    {x x' : K} (h : ∃ g : Γ, f x' = g • f x) :
    ∃ j, ∀ U, x' ∈ hits C f (Q i) U ↔ x ∈ hits C f (Q j) U := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨j, hj⟩ := hinv i g
  refine ⟨j, fun U ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨y, ⟨hyC, h, hh, hy⟩, hyU⟩
    exact ⟨y, ⟨hyC, h * g, (hj _).mpr (by rwa [mul_inv_cancel_right]), by
      rw [hy, hg, mul_smul]⟩, hyU⟩
  · rintro ⟨y, ⟨hyC, h, hh, hy⟩, hyU⟩
    exact ⟨y, ⟨hyC, h * g⁻¹, (hj _).mp hh, by
      rw [hy, hg, smul_smul, inv_mul_cancel_right]⟩, hyU⟩

/-- The points of `W` that have the same type as almost all the points of their translate by a set
`V` of `N`. -/
def stable (φ : N →* K) (W C : Set K) (f : K → X) (Q : Set Γ) (V : Set N) : Set K :=
  {x | x ∈ W ∧ IsMeagre {v : N | v ∈ V ∧ ¬ (x * φ v ∈ W ∧
    ∀ U : countableBasis K, x * φ v ∈ hits C f Q U ↔ x ∈ hits C f Q U)}}

omit [IsTopologicalGroup K] [TopologicalSpace Γ] [PolishSpace Γ] [TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [ContinuousSMul Γ X] in
/-- Every coset has many points whose type is locally constant along the coset. -/
theorem exists_mem_stable [ContinuousMul K] {φ : N →* K} (hφ : Continuous φ) {ι : Type*}
    [Countable ι] {Q : ι → Set Γ} (hinv : ∀ i (g : Γ), ∃ j, ∀ h, h ∈ Q j ↔ h * g⁻¹ ∈ Q i)
    {W C : Set K} {f : K → X} (i : ι)
    (hW : ∀ U : countableBasis K, ∃ O, IsOpen O ∧ ∀ x ∈ W, x ∈ hits C f (Q i) U ↔ x ∈ O) {x : K}
    (hx : {n : N | x * φ n ∈ W} ∈ residual N) (hred : ∀ n, ∃ g : Γ, f (x * φ n) = g • f x)
    {O₀ R : Set N} (hO₀ : IsOpen O₀) (hne : O₀.Nonempty) (hR : R ∈ residual N) :
    ∃ n ∈ O₀, n ∈ R ∧ ∃ V : countableBasis N, (1 : N) ∈ (V : Set N) ∧
      x * φ n ∈ stable φ W C f (Q i) V := by
  let good : Set N := {n | x * φ n ∈ W}
  let E (j : ι) : Set N :=
    (O₀ ∩ good) ∩ {n | ∀ U : countableBasis K, x * φ n ∈ hits C f (Q i) U ↔ x ∈ hits C f (Q j) U}
  have hcover : O₀ ∩ good ⊆ ⋃ j, E j := by
    intro n hn
    obtain ⟨j, hj⟩ := exists_hits_iff hinv C f i (hred n)
    exact mem_iUnion.mpr ⟨j, hn, fun U ↦ hj U⟩
  have hnm : ¬ IsMeagre (O₀ ∩ good) := by
    intro h
    have hg : IsMeagre goodᶜ := by rwa [IsMeagre, compl_compl]
    refine not_isMeagre_of_isOpen hO₀ hne ((h.union hg).mono fun n hn ↦ ?_)
    by_cases hng : n ∈ good
    · exact Or.inl ⟨hn, hng⟩
    · exact Or.inr hng
  obtain ⟨j, hj⟩ : ∃ j, ¬ IsMeagre (E j) := by
    by_contra! h
    exact hnm ((isMeagre_iUnion h).mono hcover)
  have hEB : BaireMeasurableSet (E j) := by
    choose O hO hWO using hW
    have : Countable (countableBasis K) := (countable_countableBasis K).to_subtype
    have hEq : E j = (O₀ ∩ good) ∩ ⋂ U : countableBasis K,
        {n | x * φ n ∈ O U ↔ x ∈ hits C f (Q j) U} := by
      ext n
      refine and_congr_right fun hn ↦ ?_
      simp only [mem_ofPred_eq, mem_iInter]
      exact forall_congr' fun U ↦ by rw [hWO U _ hn.2]
    rw [hEq]
    refine (hO₀.baireMeasurableSet.inter (.of_mem_residual hx)).inter (.iInter fun U ↦ ?_)
    have hopen : IsOpen {n : N | x * φ n ∈ O U} := (hO U).preimage (continuous_const.mul hφ)
    by_cases hU : x ∈ hits C f (Q j) U
    · simpa only [hU, iff_true] using hopen.baireMeasurableSet
    · simp only [hU, iff_false]
      exact hopen.baireMeasurableSet.compl
  obtain ⟨O, hO, hOE, hdiff⟩ := exists_open_of_not_isMeagre hEB hj
  obtain ⟨n, ⟨hnO, hnE⟩, hnR⟩ := exists_mem_of_not_isMeagre hOE hR
  obtain ⟨V, hV, h1V, hVO⟩ := (isBasis_countableBasis N).exists_subset_of_mem_open
    (show (1 : N) ∈ (fun v ↦ n * v) ⁻¹' O by simpa using hnO)
    (hO.preimage (continuous_const.mul continuous_id))
  refine ⟨n, hnE.1.1, hnR, ⟨V, hV⟩, h1V, hnE.1.2, ?_⟩
  have hm := hdiff.preimage_of_isOpenMap (Homeomorph.mulLeft n).continuous
    (Homeomorph.mulLeft n).isOpenMap
  refine IsMeagre.mono (fun v hv ↦ ?_) hm
  refine ⟨hVO hv.1, fun hvE ↦ hv.2 ?_⟩
  have hvE' : n * v ∈ E j := hvE
  have h1 : x * φ n * φ v = x * φ (n * v) := by rw [map_mul, mul_assoc]
  rw [h1]
  exact ⟨hvE'.1.2, fun U ↦ (hvE'.2 U).trans (hnE.2 U).symm⟩

omit [TopologicalSpace Γ] [PolishSpace Γ] [TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [ContinuousSMul Γ X] in
/-- In every nonempty open set, the points that are stable for some neighbourhood of the identity
do not form a meagre set. -/
theorem exists_not_isMeagre_stable {φ : N →* K} (hφ : Continuous φ) {ι : Type*} [Countable ι]
    {Q : ι → Set Γ} (hinv : ∀ i (g : Γ), ∃ j, ∀ h, h ∈ Q j ↔ h * g⁻¹ ∈ Q i) {W C : Set K}
    (hWr : W ∈ residual K) {f : K → X} (i : ι)
    (hW : ∀ U : countableBasis K, ∃ O, IsOpen O ∧ ∀ x ∈ W, x ∈ hits C f (Q i) U ↔ x ∈ O)
    (hred : ∀ x n, ∃ g : Γ, f (x * φ n) = g • f x) {G : Set K} (hG : IsOpen G) (hne : G.Nonempty) :
    ∃ V : countableBasis N, (1 : N) ∈ (V : Set N) ∧ ¬ IsMeagre (stable φ W C f (Q i) V ∩ G) := by
  by_contra! hall
  let T : Set K := ⋃ V : {V : countableBasis N // (1 : N) ∈ (V : Set N)},
    stable φ W C f (Q i) V.1 ∩ G
  have hT : IsMeagre T := by
    have : Countable (countableBasis N) := (countable_countableBasis N).to_subtype
    exact isMeagre_iUnion fun V ↦ hall V.1 V.2
  obtain ⟨x, hxG, hxT, hxW⟩ := exists_mem_of_not_isMeagre (not_isMeagre_of_isOpen hG hne)
    (Filter.inter_mem (residual_mul_mem hφ (R := Tᶜ) hT) (residual_mul_mem hφ hWr))
  obtain ⟨n, hnG, hnT, V, h1V, hnV⟩ := exists_mem_stable hφ hinv i hW hxW (hred x)
    (hG.preimage (continuous_const.mul hφ)) ⟨1, by simpa using hxG⟩ hxT
  exact hnT (mem_iUnion.mpr ⟨⟨V, h1V⟩, hnV, hnG⟩)

/-! ## The collapse -/

/-- **The additive collapse for classifiable coset relations.** Let `φ : N → K` be a continuous
homomorphism of Polish groups whose coset relation is Borel reducible to the orbit relation of a
continuous action of a Polish group `Γ` with a countable basis that is invariant under right
translations. If the range of `φ` is of additive class three, then it is of additive class two. -/
theorem isSigma_two_range_of_reduction {φ : N →* K} (hφ : Continuous φ) {ι : Type*} [Countable ι]
    {Q : ι → Set Γ} (hQ : IsTopologicalBasis (range Q))
    (hinv : ∀ i (g : Γ), ∃ j, ∀ h, h ∈ Q j ↔ h * g⁻¹ ∈ Q i) {f : K → X}
    (hf : @Measurable K X (borel K) (borel X) f)
    (hred : ∀ x y, x⁻¹ * y ∈ φ.range ↔ ∃ g : Γ, f y = g • f x)
    (hthree : IsSigma K 3 (φ.range : Set K)) : IsSigma K 2 (φ.range : Set K) := by
  let _ : PseudoMetricSpace K := pseudoMetrizableSpacePseudoMetric K
  have : Countable (countableBasis K) := (countable_countableBasis K).to_subtype
  obtain ⟨F, r, hr, hFr⟩ := hthree.exists_iUnion_lowerPi (by norm_num : (1 : Ordinal.{0}) < 3)
  have hF (j : ℕ) : IsGδ (F j) := by
    have hj : r j < (2 : Ordinal.{0}) + 1 := by
      simpa only [show (2 : Ordinal.{0}) + 1 = 3 by norm_num] using (hr j).2.1
    exact CosetComplexity.isGδ_of_isPi_two ((hr j).2.2.mono (hr j).1 (Order.lt_add_one_iff.mp hj))
  obtain ⟨C, hC, hCd, hfC⟩ : ∃ C : Set K, IsGδ C ∧ Dense C ∧ ContinuousOn f C := by
    let _ : MeasurableSpace K := borel K
    let _ : MeasurableSpace X := borel X
    have : BorelSpace K := ⟨rfl⟩
    have : BorelSpace X := ⟨rfl⟩
    exact exists_dense_isGδ_continuousOn_of_measurable hf
  have hQo (i : ι) : IsOpen (Q i) := hQ.isOpen (mem_range_self i)
  have hUo (U : countableBasis K) : IsOpen (U : Set K) := isOpen_of_mem_countableBasis U.2
  -- a comeagre set on which all the sets in question are relatively open and closed
  obtain ⟨W₁, hW₁, hhits⟩ := exists_residual_forall_open
    (E := fun p : ι × countableBasis K ↦ hits C f (Q p.1) p.2)
    fun p ↦ baireMeasurableSet_hits hf hC (hUo p.2) (hQo p.1)
  obtain ⟨W₂, hW₂, hhits'⟩ := exists_residual_forall_open
    (E := fun p : ι × countableBasis K ↦ (hits C f (Q p.1) p.2)ᶜ)
    fun p ↦ (baireMeasurableSet_hits hf hC (hUo p.2) (hQo p.1)).compl
  obtain ⟨W₃, hW₃, htrace⟩ := exists_residual_forall_open
    (E := fun p : ι × countableBasis K × ℕ ↦ trace C f (Q p.1) (F p.2.2) p.2.1)
    fun p ↦ baireMeasurableSet_trace hf hC (hUo p.2.1) (hF p.2.2) (hQo p.1)
  let W : Set K := C ∩ (W₁ ∩ (W₂ ∩ W₃))
  have hW : W ∈ residual K := Filter.inter_mem (residual_of_dense_Gδ hC hCd)
    (Filter.inter_mem hW₁ (Filter.inter_mem hW₂ hW₃))
  -- one of the traces is not meagre, so it contains the points of `W` in some open set
  obtain ⟨p, hp⟩ : ∃ p : ι × countableBasis K × ℕ,
      ¬ IsMeagre (trace C f (Q p.1) (F p.2.2) p.2.1 ∩ W) := by
    by_contra! h
    refine not_isMeagre_of_mem_residual hW ((isMeagre_iUnion h).mono fun x hx ↦ ?_)
    obtain ⟨i, U, j, hxt⟩ := exists_mem_trace hQ hC hfC (fun x y ↦ (hred x y).mpr) hFr.subset hx.1
    exact mem_iUnion.mpr ⟨(i, U, j), hxt, hx⟩
  obtain ⟨i, U, j⟩ := p
  obtain ⟨G, hG, hGt⟩ := htrace (i, U, j)
  have hGne : G.Nonempty := by
    obtain ⟨x, hxt, hxW⟩ := nonempty_of_not_isMeagre hp
    exact ⟨x, (hGt x hxW.2.2.2).mp hxt⟩
  obtain ⟨V, h1V, hV⟩ := exists_not_isMeagre_stable hφ hinv hW i
    (fun U ↦ by
      obtain ⟨O, hO, h⟩ := hhits (i, U)
      exact ⟨O, hO, fun x hx ↦ h x hx.2.1⟩)
    (fun x n ↦ (hred x (x * φ n)).mp (by simp)) hG hGne
  -- a point near which the stable points are not meagre
  obtain ⟨x₀, hx₀, hx₀h⟩ : ∃ x ∈ stable φ W C f (Q i) V ∩ G,
      x ∈ nonmeagreHull (stable φ W C f (Q i) V ∩ G) := by
    by_contra! h
    have hsub : stable φ W C f (Q i) V ∩ G ⊆ (stable φ W C f (Q i) V ∩ G) \
        nonmeagreHull (stable φ W C f (Q i) V ∩ G) := fun x hx ↦ ⟨hx, h x hx⟩
    exact hV ((isMeagre_diff_nonmeagreHull _).mono hsub)
  have hkey (k : K) (hk : x₀ * k ∈ G) (hkV : k ∈ closure (φ '' (V : Set N))) : k ∈ φ.range := by
    have hmul : Continuous fun x : K ↦ x * k := continuous_id.mul continuous_const
    have hkW : (fun x : K ↦ x * k) ⁻¹' W ∈ residual K := by
      have h1 : IsMeagre Wᶜ := by rwa [IsMeagre, compl_compl]
      have h2 := h1.preimage_of_isOpenMap hmul (isOpenMap_mul_right k)
      rwa [IsMeagre, ← preimage_compl, compl_compl] at h2
    obtain ⟨x, ⟨⟨hxs, hxG⟩, hxkG⟩, hxkW⟩ :=
      exists_mem_of_not_isMeagre (hx₀h _ (hG.preimage hmul) hk) hkW
    have hnear (O : Set K) (hO : IsOpen O) (hxkO : x * k ∈ O) :
        ∃ v ∈ (V : Set N), x * φ v ∈ O ∧ x * φ v ∈ W ∧
          ∀ U : countableBasis K, x * φ v ∈ hits C f (Q i) U ↔ x ∈ hits C f (Q i) U := by
      obtain ⟨_, hvO, v, hv, rfl⟩ :=
        mem_closure_iff.mp hkV _ (hO.preimage (continuous_const.mul continuous_id)) hxkO
      have hne : ((V : Set N) ∩ (fun v ↦ x * φ v) ⁻¹' O).Nonempty := ⟨v, hv, hvO⟩
      obtain ⟨w, ⟨hwV, hwO⟩, hw⟩ := exists_mem_of_not_isMeagre
        (not_isMeagre_of_isOpen ((isOpen_of_mem_countableBasis V.2).inter
          (hO.preimage (continuous_const.mul hφ))) hne) hxs.2
      have hw' : x * φ w ∈ W ∧
          ∀ U : countableBasis K, x * φ w ∈ hits C f (Q i) U ↔ x ∈ hits C f (Q i) U := by
        by_contra h
        exact hw ⟨hwV, h⟩
      exact ⟨w, hwV, hwO, hw'⟩
    have htype (U' : countableBasis K) : x ∈ hits C f (Q i) U' ↔ x * k ∈ hits C f (Q i) U' := by
      constructor
      · intro hx
        by_contra hxk
        obtain ⟨O, hO, h⟩ := hhits' (i, U')
        obtain ⟨v, -, hvO, hvW, hv⟩ := hnear O hO ((h _ hxkW.2.2.1).mp hxk)
        exact (h _ hvW.2.2.1).mpr hvO ((hv U').mpr hx)
      · intro hxk
        obtain ⟨O, hO, h⟩ := hhits (i, U')
        obtain ⟨v, -, hvO, hvW, hv⟩ := hnear O hO ((h _ hxkW.2.1).mp hxk)
        exact (hv U').mp ((h _ hvW.2.1).mpr hvO)
    have h := inv_mul_mem_of_same_type (H := φ.range) (hF j) (hUo U)
      (fun y hy ↦ hFr.symm.subset (mem_iUnion.mpr ⟨j, hy⟩)) ((hGt x hxs.1.2.2.2).mpr hxG)
      ((hGt _ hxkW.2.2.2).mpr hxkG) htype
    rwa [inv_mul_cancel_left] at h
  -- the range contains a closed set whose preimage is a neighbourhood of the identity
  have hG1 : (fun k : K ↦ x₀ * k) ⁻¹' G ∈ 𝓝 (1 : K) :=
    (hG.preimage (continuous_const.mul continuous_id)).mem_nhds (by simpa using hx₀.2)
  obtain ⟨L, hL, hLc, hLG⟩ := exists_mem_nhds_isClosed_subset hG1
  refine isSigma_two_range_of_isClosed_subset φ (hLc.inter isClosed_closure)
    (fun k hk ↦ hkey k (hLG hk.1) hk.2) ?_
  have h1 : φ ⁻¹' L ∈ 𝓝 (1 : N) := hφ.continuousAt.preimage_mem_nhds (by rwa [map_one])
  exact Filter.mem_of_superset
    (Filter.inter_mem h1 ((isOpen_of_mem_countableBasis V.2).mem_nhds h1V))
    fun v hv ↦ ⟨hv.1, subset_closure ⟨v, hv.2, rfl⟩⟩

end Papers.ComplexityPolishSubgroups20261115.ClassifiableCollapse

open Papers.ComplexityPolishSubgroups20261115 in
#print axioms ClassifiableCollapse.isSigma_two_range_of_reduction
