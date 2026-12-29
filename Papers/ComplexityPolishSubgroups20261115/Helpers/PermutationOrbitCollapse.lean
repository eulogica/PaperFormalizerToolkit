module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.CategoryQuantifier
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableStructureDirectCollapse
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableStructureSigmaCollapse

/-!
# The collapse of Hjorth, Kechris and Louveau for permutation actions

If the orbit relation of a Borel action of the group of all permutations of the natural numbers on a
Polish space is potentially of additive class three, then it is potentially of additive class two
(Hjorth, Kechris and Louveau; Gao, *Invariant Descriptive Set Theory*, Theorem 12.5.7). The theorem
is proved for the Borel actions of a Polish group with a countable basis that is invariant under
right translations.

The proof is a direct Baire category argument. The *type* of a point `x` for a basic open set `Q` of
the group is the set of the basic open sets `U` of the space such that `h • x ∈ U` for a set of
elements `h` of `Q` that is not meagre; it determines a closed set. For each `x` there is a `Q` for
which the orbit of `x` contains a dense `G_δ` subset of this closed set. For such pairs, equality of
types implies that the points are in the same orbit, and it is a closed condition once countably
many Borel sets have been made open and closed.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.PermutationOrbitCollapse

open Set Topology TopologicalSpace Filter BorelHierarchy

/-- One half of the theorem of Kuratowski and Ulam, for the square of a Polish group. -/
theorem exists_isMeagre_section {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [PolishSpace Γ] {M : Set (Γ × Γ)} (hM : IsMeagre M) {O : Set Γ} (hO : IsOpen O)
    (hne : O.Nonempty) : ∃ k ∈ O, IsMeagre {h | (k, h) ∈ M} := by
  have hφ : Continuous (MonoidHom.inr Γ Γ) := continuous_const.prodMk continuous_id
  obtain ⟨a, ha⟩ := hne
  obtain ⟨x, hxO, hx⟩ := ClassifiableCollapse.exists_mem_of_not_isMeagre
    (not_isMeagre_of_isOpen (hO.prod isOpen_univ) ⟨(a, 1), ha, trivial⟩)
    (ClassifiableCollapse.residual_mul_mem hφ hM)
  have h1 : IsMeagre {n : Γ | (x.1, x.2 * n) ∈ M} := by
    refine IsMeagre.mono (fun n hn ↦ ?_) (show IsMeagre {n | x * MonoidHom.inr Γ Γ n ∈ Mᶜ}ᶜ by
      rw [IsMeagre, compl_compl]
      exact hx)
    simp only [mem_compl_iff, mem_ofPred_eq, not_not]
    change (x.1 * 1, x.2 * n) ∈ M
    rwa [mul_one]
  refine ⟨x.1, hxO.1, ?_⟩
  have h2 := h1.preimage_of_isOpenMap (Homeomorph.mulLeft x.2⁻¹).continuous
    (Homeomorph.mulLeft x.2⁻¹).isOpenMap
  refine IsMeagre.mono (fun h hh ↦ ?_) h2
  change (x.1, x.2 * (x.2⁻¹ * h)) ∈ M
  rwa [mul_inv_cancel_left]

/-- Countably many Borel sets are open and closed in a finer Polish topology. -/
theorem exists_polish_isClopen {X κ : Type*} [t : TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [Countable κ] {S : κ → Set X}
    (hS : ∀ s, MeasurableSet (S s)) :
    ∃ t' : TopologicalSpace X, t' ≤ t ∧ @PolishSpace X t' ∧ ∀ s, @IsClopen X t' (S s) := by
  classical
  let f : X → κ → Bool := fun x s ↦ decide (x ∈ S s)
  have hf : Measurable f := measurable_pi_lambda _ fun s ↦ by
    refine measurable_to_bool ?_
    have h : (fun x ↦ f x s) ⁻¹' {true} = S s := by
      ext x
      simp [f]
    rw [h]
    exact hS s
  obtain ⟨t', ht', hcont, hpolish⟩ := hf.exists_continuous
  refine ⟨t', ht', hpolish, fun s ↦ ?_⟩
  have h : S s = (fun x ↦ f x s) ⁻¹' {true} := by
    ext x
    simp [f]
  rw [h]
  let _ : TopologicalSpace X := t'
  exact (isClopen_discrete _).preimage ((continuous_apply s).comp hcont)

variable {Γ X ι : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [PolishSpace Γ]
  [MulAction Γ X] [tX : TopologicalSpace X]

/-- The points `x` such that `h • x ∈ U` for a set of elements `h` of `Q` that is not meagre. -/
def often (Q : Set Γ) (U : Set X) : Set X := {x | ¬ IsMeagre (Q ∩ {h | h • x ∈ U})}

/-- The points `x` such that `(k • x, h • x) ∈ F` for almost all pairs in the product of `Q` and
some other basic open set. -/
def good (Q : ι → Set Γ) (F : ℕ → Set (X × X)) (i : ι) : Set X :=
  {x | ∃ i' j, (Q i').Nonempty ∧ (Q i).Nonempty ∧
    IsMeagre ((Q i' ×ˢ Q i) ∩ {p : Γ × Γ | (p.1 • x, p.2 • x) ∈ (F j)ᶜ})}

omit [IsTopologicalGroup Γ] in
theorem measurableSet_often [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Γ]
    [BorelSpace Γ] (hact : Measurable fun p : Γ × X ↦ p.1 • p.2) {Q : Set Γ} (hQ : IsOpen Q)
    {U : Set X} (hU : MeasurableSet U) : MeasurableSet (often Q U) :=
  CategoryQuantifier.measurableSet_nonmeagreOn (A := {p : X × Γ | p.2 • p.1 ∈ U})
    ((hact.comp (measurable_snd.prodMk measurable_fst)) hU) Q hQ

omit [IsTopologicalGroup Γ] in
theorem measurableSet_good [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Γ]
    [BorelSpace Γ] [Countable ι] (hact : Measurable fun p : Γ × X ↦ p.1 • p.2) {Q : ι → Set Γ}
    (hQ : ∀ i, IsOpen (Q i)) {F : ℕ → Set (X × X)} (hF : ∀ j, MeasurableSet (F j)) (i : ι) :
    MeasurableSet (good Q F i) := by
  have h (i' : ι) (j : ℕ) : MeasurableSet {x : X |
      IsMeagre ((Q i' ×ˢ Q i) ∩ {p : Γ × Γ | (p.1 • x, p.2 • x) ∈ (F j)ᶜ})} := by
    have hA : MeasurableSet {p : X × (Γ × Γ) | (p.2.1 • p.1, p.2.2 • p.1) ∈ (F j)ᶜ} :=
      ((hact.comp (measurable_snd.fst.prodMk measurable_fst)).prodMk
        (hact.comp (measurable_snd.snd.prodMk measurable_fst))) (hF j).compl
    convert (CategoryQuantifier.measurableSet_nonmeagreOn hA _
      ((hQ i').prod (hQ i))).compl using 1
    ext x
    simp [CategoryQuantifier.nonmeagreOn]
  have hEq : good Q F i = ⋃ i', ⋃ j, {x | (Q i').Nonempty ∧ (Q i).Nonempty} ∩
      {x : X | IsMeagre ((Q i' ×ˢ Q i) ∩ {p : Γ × Γ | (p.1 • x, p.2 • x) ∈ (F j)ᶜ})} := by
    ext x
    simp only [good, mem_ofPred_eq, mem_iUnion, mem_inter_iff, and_assoc]
  rw [hEq]
  exact .iUnion fun i' ↦ .iUnion fun j ↦ (MeasurableSet.const _).inter (h i' j)

omit [IsTopologicalGroup Γ] in
/-- For each point, some basic open set is good. -/
theorem exists_mem_good [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Γ]
    [BorelSpace Γ] (hact : Measurable fun p : Γ × X ↦ p.1 • p.2) {Q : ι → Set Γ}
    (hQ : IsTopologicalBasis (range Q)) {F : ℕ → Set (X × X)} (hF : ∀ j, MeasurableSet (F j))
    (hE : ∀ (x : X) (k h : Γ), (k • x, h • x) ∈ ⋃ j, F j) (x : X) : ∃ i, x ∈ good Q F i := by
  let D (j : ℕ) : Set (Γ × Γ) := {p | (p.1 • x, p.2 • x) ∈ F j}
  have hD (j : ℕ) : MeasurableSet (D j) :=
    ((hact.comp (measurable_fst.prodMk measurable_const)).prodMk
      (hact.comp (measurable_snd.prodMk measurable_const))) (hF j)
  obtain ⟨j, hj⟩ : ∃ j, ¬ IsMeagre (D j) := by
    by_contra! h
    refine not_isMeagre_of_isOpen (isOpen_univ (X := Γ × Γ)) univ_nonempty
      ((isMeagre_iUnion h).mono fun p _ ↦ ?_)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hE x p.1 p.2)
    exact mem_iUnion.mpr ⟨j, hj⟩
  obtain ⟨V, hV, ⟨p, hp⟩, hVD⟩ :=
    VaughtTransforms.exists_open_of_baireMeasurable_nonmeagre (hD j).baireMeasurableSet hj
  obtain ⟨_, ⟨_, ⟨i', rfl⟩, _, ⟨i, rfl⟩, rfl⟩, hpQ, hQV⟩ :=
    (hQ.prod hQ).exists_subset_of_mem_open hp hV
  have hsub : (Q i' ×ˢ Q i) ∩ {p : Γ × Γ | (p.1 • x, p.2 • x) ∈ (F j)ᶜ} ⊆ V \ D j :=
    fun q hq ↦ ⟨hQV hq.1, hq.2⟩
  exact ⟨i, i', j, ⟨_, hpQ.1⟩, ⟨_, hpQ.2⟩, hVD.mono hsub⟩

omit [PolishSpace Γ] [TopologicalSpace X] in
/-- A translate of a point has the same type and is good for a translate of the basic open set. -/
theorem exists_good_smul {Q : ι → Set Γ}
    (hinv : ∀ i (g : Γ), ∃ j, ∀ h, h ∈ Q j ↔ h * g⁻¹ ∈ Q i) {F : ℕ → Set (X × X)} {i : ι} {x : X}
    (hx : x ∈ good Q F i) (g : Γ) :
    ∃ i', g • x ∈ good Q F i' ∧ ∀ U : Set X, g • x ∈ often (Q i') U ↔ x ∈ often (Q i) U := by
  obtain ⟨a, j, ⟨k₀, hk₀⟩, ⟨h₀, hh₀⟩, hm⟩ := hx
  obtain ⟨i', hi'⟩ := hinv i g⁻¹
  obtain ⟨a', ha'⟩ := hinv a g⁻¹
  simp only [inv_inv] at hi' ha'
  refine ⟨i', ⟨a', j, ⟨k₀ * g⁻¹, (ha' _).mpr (by rwa [inv_mul_cancel_right])⟩,
    ⟨h₀ * g⁻¹, (hi' _).mpr (by rwa [inv_mul_cancel_right])⟩, ?_⟩, fun U ↦ not_congr ?_⟩
  · have h1 := hm.preimage_of_isOpenMap
      ((Homeomorph.mulRight g).prodCongr (Homeomorph.mulRight g)).continuous
      ((Homeomorph.mulRight g).prodCongr (Homeomorph.mulRight g)).isOpenMap
    refine IsMeagre.mono (fun p hp ↦ ?_) h1
    refine ⟨⟨(ha' _).mp hp.1.1, (hi' _).mp hp.1.2⟩, ?_⟩
    change ((p.1 * g) • x, (p.2 * g) • x) ∈ (F j)ᶜ
    rw [mul_smul, mul_smul]
    exact hp.2
  · rw [← isMeagre_preimage_homeomorph_iff (Homeomorph.mulRight g)
      (Q i ∩ {h | h • x ∈ U})]
    refine iff_of_eq (congrArg IsMeagre ?_)
    ext h
    refine and_congr (hi' h) ?_
    change h • g • x ∈ U ↔ (h * g) • x ∈ U
    rw [mul_smul]

/-- Two good points with the same type are in the same orbit. -/
theorem exists_smul_eq_of_same_type [PolishSpace X] {Q : ι → Set Γ} (hQ : ∀ i, IsOpen (Q i))
    {F : ℕ → Set (X × X)} (hF : ∀ j, IsGδ (F j)) (hE : ∀ j, ∀ p ∈ F j, ∃ g : Γ, g • p.1 = p.2)
    {i i' : ι} {x x' : X} (hx : x ∈ good Q F i) (hx' : x' ∈ good Q F i')
    (htype : ∀ U : countableBasis X, x ∈ often (Q i) (U : Set X) ↔ x' ∈ often (Q i') (U : Set X)) :
    ∃ g : Γ, g • x = x' := by
  let Z : Set X := ⋂ U : {U : countableBasis X // x ∉ often (Q i) (U : Set X)}, (U.1 : Set X)ᶜ
  have hZ : IsClosed Z :=
    isClosed_iInter fun U ↦ (isOpen_of_mem_countableBasis U.1.2).isClosed_compl
  have : PolishSpace Z := hZ.polishSpace
  -- almost all the translates of a good point with this type lie in `Z`
  have hZm {a : ι} {z : X}
      (hzt : ∀ U : countableBasis X, x ∈ often (Q i) (U : Set X) ↔ z ∈ often (Q a) (U : Set X)) :
      IsMeagre {h | h ∈ Q a ∧ h • z ∉ Z} := by
    have : Countable (countableBasis X) := (countable_countableBasis X).to_subtype
    have h1 (U : {U : countableBasis X // x ∉ often (Q i) (U : Set X)}) :
        IsMeagre (Q a ∩ {h | h • z ∈ (U.1 : Set X)}) := by
      by_contra h
      exact U.2 ((hzt U.1).mpr h)
    refine (isMeagre_iUnion h1).mono ?_
    rintro h ⟨hh, hz⟩
    simp only [Z, mem_iInter, mem_compl_iff, not_forall, not_not] at hz
    obtain ⟨U, hU⟩ := hz
    exact mem_iUnion.mpr ⟨U, hh, hU⟩
  have hkey {a : ι} {z : X} (hz : z ∈ good Q F a)
      (hzt : ∀ U : countableBasis X, x ∈ often (Q i) (U : Set X) ↔ z ∈ often (Q a) (U : Set X)) :
      Z.Nonempty ∧ ∃ (k : Γ) (j : ℕ), Dense {w : Z | (k • z, w.1) ∈ F j} := by
    obtain ⟨b, j, hb, ha, hm⟩ := hz
    obtain ⟨k, hk, hkm⟩ := exists_isMeagre_section hm (hQ b) hb
    have hkm' : IsMeagre {h | h ∈ Q a ∧ (k • z, h • z) ∉ F j} := by
      refine IsMeagre.mono (fun h hh ↦ ?_) hkm
      exact ⟨⟨hk, hh.1⟩, hh.2⟩
    have hpick {O : Set X} (hO : ¬ IsMeagre (Q a ∩ {h | h • z ∈ O})) :
        ∃ h : Γ, h • z ∈ O ∧ h • z ∈ Z ∧ (k • z, h • z) ∈ F j := by
      by_contra! hno
      refine hO (((hZm hzt).union hkm').mono ?_)
      rintro h ⟨hh, hhO⟩
      by_cases hhZ : h • z ∈ Z
      · exact Or.inr ⟨hh, hno h hhO hhZ⟩
      · exact Or.inl ⟨hh, hhZ⟩
    constructor
    · obtain ⟨h, -, hZ', -⟩ := hpick (O := univ)
        (by simpa using not_isMeagre_of_isOpen (hQ a) ha)
      exact ⟨_, hZ'⟩
    · refine ⟨k, j, dense_iff_inter_open.mpr ?_⟩
      rintro O hO ⟨w, hw⟩
      obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.mp hO
      obtain ⟨U, hU, hwU, hUO⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hw hO'
      have hUt : x ∈ often (Q i) U := by
        by_contra h
        exact mem_iInter.mp w.2 ⟨⟨U, hU⟩, h⟩ hwU
      obtain ⟨h, hhU, hhZ, hhF⟩ := hpick ((hzt ⟨U, hU⟩).mp hUt)
      exact ⟨⟨h • z, hhZ⟩, hUO hhU, hhF⟩
  obtain ⟨⟨z₀, hz₀⟩, k, j, hd⟩ := hkey hx fun _ ↦ Iff.rfl
  obtain ⟨-, k', j', hd'⟩ := hkey hx' htype
  have : Nonempty Z := ⟨⟨z₀, hz₀⟩⟩
  have hG (z : X) (j : ℕ) : IsGδ {w : Z | (z, w.1) ∈ F j} :=
    IsGδ.preimage (f := fun w : Z ↦ (z, w.1))
      (continuous_const.prodMk continuous_subtype_val) (hF j)
  obtain ⟨w, hw, hw'⟩ := (Dense.inter_of_Gδ (hG _ j) (hG _ j') hd hd').nonempty
  obtain ⟨g, hg⟩ := hE j _ hw
  obtain ⟨g', hg'⟩ := hE j' _ hw'
  refine ⟨k'⁻¹ * g'⁻¹ * g * k, ?_⟩
  simp only [mul_smul]
  rw [show g • k • x = g' • k' • x' from hg.trans hg'.symm, inv_smul_smul, inv_smul_smul]

/-- **The collapse of Hjorth, Kechris and Louveau** for Borel actions of a Polish group with a
countable basis that is invariant under right translations: if the orbit relation is of additive
class three, then it is potentially of additive class two. -/
theorem exists_topology_isSigma_two [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] [MeasurableSpace Γ] [BorelSpace Γ] [Countable ι]
    (hact : Measurable fun p : Γ × X ↦ p.1 • p.2) {Q : ι → Set Γ}
    (hQ : IsTopologicalBasis (range Q))
    (hinv : ∀ i (g : Γ), ∃ j, ∀ h, h ∈ Q j ↔ h * g⁻¹ ∈ Q i)
    (hthree : IsSigma (X × X) 3 {p : X × X | ∃ g : Γ, g • p.1 = p.2}) :
    ∃ t' : TopologicalSpace X, @PolishSpace X t' ∧ @borel X t' = @borel X tX ∧
      @IsSigma (X × X) (@instTopologicalSpaceProd X X t' t') 2
        {p : X × X | ∃ g : Γ, g • p.1 = p.2} := by
  let _ : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric X
  have hQo (i : ι) : IsOpen (Q i) := hQ.isOpen (mem_range_self i)
  obtain ⟨F, r, hr, hFr⟩ := hthree.exists_iUnion_lowerPi (by norm_num : (1 : Ordinal.{0}) < 3)
  have hF (j : ℕ) : IsGδ (F j) := by
    have hj : r j < (2 : Ordinal.{0}) + 1 := by
      simpa only [show (2 : Ordinal.{0}) + 1 = 3 by norm_num] using (hr j).2.1
    exact CosetComplexity.isGδ_of_isPi_two ((hr j).2.2.mono (hr j).1 (Order.lt_add_one_iff.mp hj))
  have hE1 (x : X) (k h : Γ) : (k • x, h • x) ∈ ⋃ j, F j := by
    rw [← hFr]
    exact ⟨h * k⁻¹, by simp [mul_smul]⟩
  have hE2 (j : ℕ) (p) (hp : p ∈ F j) : ∃ g : Γ, g • p.1 = p.2 :=
    hFr.symm.subset (mem_iUnion.mpr ⟨j, hp⟩)
  have : Countable (countableBasis X) := (countable_countableBasis X).to_subtype
  let S : ι ⊕ (ι × countableBasis X) → Set X :=
    Sum.elim (good Q F) fun p ↦ often (Q p.1) (p.2 : Set X)
  have hS (s) : MeasurableSet (S s) := by
    rcases s with i | ⟨i, U⟩
    · exact measurableSet_good hact hQo (fun j ↦ (hF j).measurableSet) i
    · exact measurableSet_often hact (hQo i) (isOpen_of_mem_countableBasis U.2).measurableSet
  let C (p : ι × ι) : Set (X × X) := {z | (z.1 ∈ good Q F p.1 ∧ z.2 ∈ good Q F p.2) ∧
    ∀ U : countableBasis X, z.1 ∈ often (Q p.1) (U : Set X) ↔ z.2 ∈ often (Q p.2) (U : Set X)}
  have hEq : {p : X × X | ∃ g : Γ, g • p.1 = p.2} = ⋃ p, C p := by
    ext ⟨x, x'⟩
    constructor
    · rintro ⟨g, hg⟩
      change g • x = x' at hg
      subst hg
      obtain ⟨i, hi⟩ := exists_mem_good hact hQ (fun j ↦ (hF j).measurableSet) hE1 x
      obtain ⟨i', hi', ht⟩ := exists_good_smul hinv hi g
      exact mem_iUnion.mpr ⟨(i, i'), ⟨hi, hi'⟩, fun U ↦ (ht U).symm⟩
    · intro h
      obtain ⟨p, hp, ht⟩ := mem_iUnion.mp h
      exact exists_smul_eq_of_same_type hQo hF hE2 hp.1 hp.2 ht
  have : Nonempty ι := by
    obtain ⟨_, ⟨i, -⟩, -⟩ := hQ.exists_subset_of_mem_open (mem_univ (1 : Γ)) isOpen_univ
    exact ⟨i⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (ι × ι)
  rw [hEq, ← he.iUnion_comp C]
  have hCeq (p : ι × ι) : C p = (Prod.fst ⁻¹' S (.inl p.1) ∩ Prod.snd ⁻¹' S (.inl p.2)) ∩
      ⋂ U, {z : X × X | z.1 ∈ S (.inr (p.1, U)) ↔ z.2 ∈ S (.inr (p.2, U))} := by
    ext z
    refine and_congr_right fun _ ↦ ?_
    rw [mem_iInter]
    rfl
  simp only [hCeq]
  obtain ⟨t', ht', hpolish, hclopen⟩ := exists_polish_isClopen hS
  refine ⟨t', hpolish, MeasureTheory.borel_eq_borel_of_le hpolish inferInstance ht', ?_⟩
  let _ : TopologicalSpace X := t'
  refine isSigma_two_iUnion_of_isClosed _ fun n ↦ ?_
  refine (((hclopen _).1.preimage continuous_fst).inter
    ((hclopen _).1.preimage continuous_snd)).inter (isClosed_iInter fun U ↦ ?_)
  have h1 := (hclopen (.inr ((e n).1, U))).preimage (continuous_fst (X := X) (Y := X))
  have h2 := (hclopen (.inr ((e n).2, U))).preimage (continuous_snd (X := X) (Y := X))
  have h3 := (h1.inter h2).union (h1.compl.inter h2.compl)
  convert h3.1 using 1
  ext z
  simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_compl_iff]
  tauto

end Papers.ComplexityPolishSubgroups20261115.PermutationOrbitCollapse

namespace Papers.ComplexityPolishSubgroups20261115.Literature

open Set BorelHierarchy PotentialOrbitComplexity

universe v

/-- Hjorth–Kechris–Louveau, as stated in Gao, *Invariant Descriptive Set Theory*,
Theorem 12.5.7 (i)–(ii), pp. 296–297. -/
theorem gaoPermOrbitSigmaCollapse : Gao1257SigmaCollapseStatement.{v} := by
  intro X tX pX _ _
  have hEq : orbitRelation (G := Equiv.Perm ℕ) (X := X) =
      {p : X × X | ∃ g : Equiv.Perm ℕ, g • p.1 = p.2} := by
    ext p
    exact MulAction.mem_orbit_iff
  constructor
  · rintro ⟨t, hPolish, hBorel, h⟩
    refine ⟨t, hPolish, hBorel, ?_⟩
    let _ : TopologicalSpace X := t
    let _ : PseudoMetricSpace (X × X) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
    exact h.mono (by norm_num) (by exact_mod_cast (show (2 : ℕ) ≤ 3 by decide))
  · let mX : MeasurableSpace X := borel X
    let mP : MeasurableSpace (Equiv.Perm ℕ) := borel _
    have bP : BorelSpace (Equiv.Perm ℕ) := ⟨rfl⟩
    have hact : Measurable fun p : Equiv.Perm ℕ × X ↦ p.1 • p.2 := by
      have bX : BorelSpace X := ⟨rfl⟩
      exact continuous_smul.measurable
    rintro ⟨t, hPolish, hBorel, h⟩
    rw [hEq] at h ⊢
    obtain ⟨t', h1, h2, h3⟩ := @PermutationOrbitCollapse.exists_topology_isSigma_two
      (Equiv.Perm ℕ) X _ _ _ _ _ _ t hPolish mX (@BorelSpace.mk X t mX hBorel.symm) mP bP _ hact _
      CountableStructures.isTopologicalBasis_inverseCylinder
      CountableStructures.inverseCylinder_invariant h
    exact ⟨t', h1, h2.trans hBorel, h3⟩

/-- The additive half of the theorem: the potential class collapses from three to two. -/
-- @node: lem:countable-structures-additive-collapse
theorem hklCountableAdditiveCollapse
    (X : Type v) [TopologicalSpace X] [PolishSpace X] [MulAction (Equiv.Perm ℕ) X]
    [ContinuousSMul (Equiv.Perm ℕ) X] :
    PotentialComplexity.Sigma 3 (orbitRelation (G := Equiv.Perm ℕ) (X := X)) →
      PotentialComplexity.Sigma 2 (orbitRelation (G := Equiv.Perm ℕ) (X := X)) :=
  (gaoPermOrbitSigmaCollapse X).mpr

end Papers.ComplexityPolishSubgroups20261115.Literature

#print axioms Papers.ComplexityPolishSubgroups20261115.Literature.gaoPermOrbitSigmaCollapse
