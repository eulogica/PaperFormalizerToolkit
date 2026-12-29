module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishGroupRangeQuotient
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CompactHilbertCoordinates
public import Papers.ComplexityPolishSubgroups20261115.Helpers.HjorthUnboundedSubgroupStatement
public import Papers.ComplexityPolishSubgroups20261115.Helpers.IndependentNullSequence
public import Papers.ComplexityPolishSubgroups20261115.Helpers.JamesSumDualCountable
public import Papers.ComplexityPolishSubgroups20261115.TTheoremMain
public import Mathlib.Topology.Instances.ZMod

/-!
# Polish subgroups of unbounded Borel rank in uncountable Abelian Polish groups

Hjorth's theorem is deduced from the realisation of all complexity classes in countable powers. Let
`p` and `g` be the prime number and the sequence of `exists_fast_seq`. The integer sequences `x`
with `x i / 2 ^ i` square summable form a Polish group, and `x ↦ ∑ x i • g i` is a continuous
homomorphism on it whose kernel consists of sequences of multiples of `p`. Given a Polish subgroup
`N` of `(ℤ/p)^ℕ`, let `H` be the image of the group of the sequences whose reduction modulo `p` lies
in `N`. Then `N` is the preimage of `H` under the continuous map that sends a sequence of residues
to the sum with the least nonnegative representatives as coefficients. So `H` is at least as
complex as `N`.
-/

public section

namespace Papers.ComplexityPolishSubgroups20261115.Hjorth2006

open Set Filter Topology TopologicalSpace BidualImages FractionalOrdinal
open scoped ENNReal

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The square summable sequences `u` for which all `u i * 2 ^ i` are integers. -/
@[expose] def growthGroup : AddSubgroup RealSequenceHilbert where
  carrier := {u | ∀ i, ∃ n : ℤ, (n : ℝ) = u i * 2 ^ i}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' {u v} hu hv i := by
    obtain ⟨m, hm⟩ := hu i
    obtain ⟨n, hn⟩ := hv i
    exact ⟨m + n, by rw [Int.cast_add, hm, hn, lp.coeFn_add, Pi.add_apply, add_mul]⟩
  neg_mem' {u} hu i := by
    obtain ⟨m, hm⟩ := hu i
    exact ⟨-m, by rw [Int.cast_neg, hm, lp.coeFn_neg, Pi.neg_apply, neg_mul]⟩

theorem continuous_coord (i : ℕ) : Continuous fun u : RealSequenceHilbert ↦ u i :=
  (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 i).continuous

theorem isClosed_growthGroup : IsClosed (growthGroup : Set RealSequenceHilbert) := by
  have : (growthGroup : Set RealSequenceHilbert) =
      ⋂ i, (fun u : RealSequenceHilbert ↦ u i * 2 ^ i) ⁻¹' range ((↑) : ℤ → ℝ) := by
    ext u
    simp [growthGroup]
  rw [this]
  exact isClosed_iInter fun i ↦
    Int.isClosedEmbedding_coe_real.isClosed_range.preimage ((continuous_coord i).mul_const _)

instance : PolishSpace growthGroup :=
  have : SeparableSpace RealSequenceHilbert := JamesSumDual.separableSpace_lpTwo
  have : SecondCountableTopology RealSequenceHilbert :=
    UniformSpace.secondCountable_of_separable _
  isClosed_growthGroup.polishSpace

/-- The integers `u i * 2 ^ i`. -/
noncomputable def coeff (u : growthGroup) (i : ℕ) : ℤ := (u.2 i).choose

theorem cast_coeff (u : growthGroup) (i : ℕ) :
    (coeff u i : ℝ) = (u : RealSequenceHilbert) i * 2 ^ i := (u.2 i).choose_spec

theorem coeff_add (u v : growthGroup) (i : ℕ) : coeff (u + v) i = coeff u i + coeff v i := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_add, cast_coeff, cast_coeff, cast_coeff, AddSubgroup.coe_add, lp.coeFn_add,
    Pi.add_apply, add_mul]

theorem continuous_coeff (i : ℕ) : Continuous fun u ↦ coeff u i := by
  rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
  have : (((↑) : ℤ → ℝ) ∘ fun u ↦ coeff u i) =
      fun u : growthGroup ↦ (u : RealSequenceHilbert) i * 2 ^ i := funext fun u ↦ cast_coeff u i
  rw [this]
  exact ((continuous_coord i).comp continuous_subtype_val).mul_const _

theorem abs_coeff_le (u : growthGroup) (i : ℕ) : |(coeff u i : ℝ)| ≤ ‖u‖ * 2 ^ i := by
  rw [cast_coeff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ i)]
  exact mul_le_mul_of_nonneg_right
    (lp.norm_apply_le_norm two_ne_zero (u : RealSequenceHilbert) i) (by positivity)

/-- A [bounded](hyp:hx) integer sequence belongs to the group. -/
theorem exists_coeff_eq {x : ℕ → ℤ} {C : ℝ} (hx : ∀ i, |(x i : ℝ)| ≤ C) :
    ∃ u : growthGroup, ∀ i, coeff u i = x i := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hx 0)
  have hmem : Memℓp (fun i ↦ (x i : ℝ) / 2 ^ i) 2 := by
    refine memℓp_gen ?_
    have hs : Summable fun i : ℕ ↦ C ^ 2 * (1 / 4 : ℝ) ^ i :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine hs.of_nonneg_of_le (fun i ↦ by positivity) fun i ↦ ?_
    have h2 : ((2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2, Real.rpow_natCast, Real.norm_eq_abs, abs_div, div_pow,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ i), div_eq_mul_inv]
    refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hx i) 2) (le_of_eq ?_) (by positivity)
      (by positivity)
    rw [← pow_mul, mul_comm, pow_mul, ← inv_pow]
    norm_num
  let u : RealSequenceHilbert := ⟨fun i ↦ (x i : ℝ) / 2 ^ i, hmem⟩
  have hu (i : ℕ) : (x i : ℝ) = u i * 2 ^ i := (div_mul_cancel₀ _ (by positivity)).symm
  refine ⟨⟨u, fun i ↦ ⟨x i, hu i⟩⟩, fun i ↦ ?_⟩
  apply Int.cast_injective (α := ℝ)
  rw [cast_coeff]
  exact (hu i).symm

section Transfer

variable {A : Type*} [NormedAddCommGroup A] [CompleteSpace A] {p : ℕ} {g : ℕ → A}

/-- The homomorphism `x ↦ ∑ x i • g i` on the integer sequences of the group. -/
noncomputable def seriesHom (hg : ∀ (x : ℕ → ℤ) (C : ℝ), (∀ i, |(x i : ℝ)| ≤ C * 2 ^ i) →
    ∀ i, ‖x i • g i‖ ≤ C * (1 / 2) ^ i) : growthGroup →+ A :=
  have hs (u : growthGroup) : Summable fun i ↦ coeff u i • g i :=
    .of_norm_bounded ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      (hg _ _ (abs_coeff_le u))
  .mk' (fun u ↦ ∑' i, coeff u i • g i) fun u v ↦ by
    rw [← (hs u).tsum_add (hs v)]
    exact tsum_congr fun i ↦ by rw [coeff_add, add_smul]

variable (hg : ∀ (x : ℕ → ℤ) (C : ℝ), (∀ i, |(x i : ℝ)| ≤ C * 2 ^ i) →
    ∀ i, ‖x i • g i‖ ≤ C * (1 / 2) ^ i)

theorem seriesHom_apply (u : growthGroup) : seriesHom hg u = ∑' i, coeff u i • g i := by
  rfl

theorem continuous_seriesHom : Continuous (seriesHom hg) := by
  refine AddMonoidHomClass.continuous_of_bound _ 2 fun u ↦ ?_
  rw [mul_comm]
  exact tsum_of_norm_bounded (hasSum_geometric_two.mul_left _) (hg _ _ (abs_coeff_le u))

/-- The sum of the series whose coefficients are the least nonnegative representatives of a sequence
of residues. -/
noncomputable def residueSum (p : ℕ) (g : ℕ → A) (t : ℕ → Multiplicative (ZMod p)) : A :=
  ∑' i, ((t i).toAdd.val : ℤ) • g i

theorem abs_val_le [NeZero p] (a : ZMod p) : |((a.val : ℤ) : ℝ)| ≤ p := by
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (ZMod.val_lt a).le

include hg in
theorem continuous_residueSum [NeZero p] : Continuous (residueSum p g) := by
  refine continuous_tsum (u := fun i ↦ (p : ℝ) * (1 / 2) ^ i) (fun i ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) fun i t ↦ ?_
  · exact (continuous_of_discreteTopology (f := fun a : ZMod p ↦ ((a.val : ℤ) • g i))).comp
      (continuous_toAdd.comp (continuous_apply i))
  · refine hg (fun i ↦ (t i).toAdd.val) p (fun i ↦ (abs_val_le _).trans ?_) i
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ one_le_two)

/-- Reduction modulo `p` of the integer sequences of the group. -/
noncomputable def reduction (p : ℕ) :
    Multiplicative growthGroup →* (ℕ → Multiplicative (ZMod p)) :=
  .mk' (fun u i ↦ .ofAdd ((coeff u.toAdd i : ℤ) : ZMod p)) fun u v ↦ funext fun i ↦ by
    rw [toAdd_mul, coeff_add, Int.cast_add, ofAdd_add, Pi.mul_apply]

theorem continuous_reduction (p : ℕ) : Continuous (reduction p) :=
  continuous_pi fun i ↦ continuous_ofAdd.comp
    ((continuous_of_discreteTopology (f := fun n : ℤ ↦ (n : ZMod p))).comp
      ((continuous_coeff i).comp continuous_toAdd))

theorem exists_residueSum_eq [NeZero p] (t : ℕ → Multiplicative (ZMod p)) :
    ∃ u : growthGroup, seriesHom hg u = residueSum p g t ∧ reduction p (.ofAdd u) = t := by
  obtain ⟨u, hu⟩ := exists_coeff_eq fun i ↦ abs_val_le (t i).toAdd
  refine ⟨u, tsum_congr fun i ↦ by rw [hu], funext fun i ↦ ?_⟩
  change Multiplicative.ofAdd ((coeff u i : ℤ) : ZMod p) = t i
  rw [hu, Int.cast_natCast, ZMod.natCast_val, ZMod.cast_id', id, ofAdd_toAdd]

end Transfer

/-- For [a continuous homomorphism of a Polish group into the sequences of residues](hyp:hι) there
is a Polish subgroup of the given group such that [the image of the homomorphism is its preimage
under the map given by the series](goal). -/
theorem exists_polishSubgroup_residueSum {A : Type*} [NormedCommGroup A] [CompleteSpace A]
    [PolishSpace A] {p : ℕ} [NeZero p] {g : ℕ → Additive A}
    (hg : ∀ (x : ℕ → ℤ) (C : ℝ), (∀ i, |(x i : ℝ)| ≤ C * 2 ^ i) →
      (∀ i, ‖x i • g i‖ ≤ C * (1 / 2) ^ i) ∧ (∑' i, x i • g i = 0 → ∀ i, (p : ℤ) ∣ x i))
    {M : Type*} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [PolishSpace M]
    (ι : M →* (ℕ → Multiplicative (ZMod p))) (hι : Continuous ι) :
    ∃ H : PolishSubgroup A, ∀ t, (residueSum p g t).toMul ∈ H.subgroup ↔ t ∈ ι.range := by
  have : CompleteSpace (Additive A) := inferInstanceAs (CompleteSpace A)
  have hg1 := fun x C hx ↦ (hg x C hx).1
  let S : Subgroup (Multiplicative growthGroup × M) :=
    MonoidHom.eqLocus ((reduction p).comp (.fst _ M)) (ι.comp (.snd (Multiplicative growthGroup) M))
  have hS : IsClosed (S : Set (Multiplicative growthGroup × M)) :=
    isClosed_eq ((continuous_reduction p).comp continuous_fst) (hι.comp continuous_snd)
  have : PolishSpace (Multiplicative growthGroup) := inferInstanceAs (PolishSpace growthGroup)
  have : PolishSpace S := hS.polishSpace
  let φ : Multiplicative growthGroup →* A := AddMonoidHom.toMultiplicativeLeft (seriesHom hg1)
  have hφ : Continuous φ := continuous_toMul.comp ((continuous_seriesHom hg1).comp continuous_toAdd)
  let f : S →* A := (φ.comp (.fst _ _)).comp S.subtype
  have hf : Continuous f := hφ.comp (continuous_fst.comp continuous_subtype_val)
  refine ⟨.ofContinuousHom f hf, fun t ↦ ?_⟩
  rw [PolishSubgroup.ofContinuousHom_subgroup]
  obtain ⟨u, hu, hut⟩ := exists_residueSum_eq hg1 t
  constructor
  · rintro ⟨⟨⟨v, m⟩, hvm⟩, hv⟩
    refine ⟨m, ?_⟩
    have h1 : reduction p v = ι m := hvm
    have h2 : seriesHom hg1 v.toAdd = seriesHom hg1 u := by
      rw [hu]
      exact congrArg Additive.ofMul hv
    rw [← h1, ← hut]
    have h3 : seriesHom hg1 (v.toAdd - u) = 0 := by rw [map_sub, h2, sub_self]
    have h4 := (hg _ _ (abs_coeff_le (v.toAdd - u))).2 h3
    funext i
    change Multiplicative.ofAdd ((coeff v.toAdd i : ℤ) : ZMod p) =
      Multiplicative.ofAdd ((coeff u i : ℤ) : ZMod p)
    have h5 : coeff v.toAdd i = coeff (v.toAdd - u) i + coeff u i := by
      rw [← coeff_add, sub_add_cancel]
    rw [h5, Int.cast_add, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h4 i), zero_add]
  · rintro ⟨m, hm⟩
    refine ⟨⟨⟨.ofAdd u, m⟩, hut.trans hm.symm⟩, ?_⟩
    exact congrArg Additive.toMul hu

/-- In [an uncountable](hyp:hA) complete separable normed Abelian group [the multiplicative Borel
classes do not bound the complexity of the Polish subgroups](goal). -/
theorem cofinalNotPi_of_normed (A : Type*) [NormedCommGroup A] [CompleteSpace A] [PolishSpace A]
    (hA : ¬Countable A) : CofinalNotPi A := by
  intro a ha
  have : SecondCountableTopology (Additive A) := inferInstanceAs (SecondCountableTopology A)
  have : CompleteSpace (Additive A) := inferInstanceAs (CompleteSpace A)
  obtain ⟨p, g, hp, -, hg⟩ := exists_fast_seq (A := Additive A) hA
  have : Fact p.Prime := ⟨hp⟩
  have : PolishSpace (Multiplicative (ZMod p)) := inferInstanceAs (PolishSpace (ZMod p))
  obtain ⟨N, -, -, -, hN⟩ := theorem_main (K := Multiplicative (ZMod p)) (.half a)
    (.inl ⟨a, .inr rfl⟩)
  let _ : TopologicalSpace N.subgroup := N.topology
  have : PolishSpace N.subgroup := N.polish
  have : IsTopologicalGroup N.subgroup := N.topologicalGroup
  obtain ⟨H, hH⟩ := exists_polishSubgroup_residueSum hg N.subgroup.subtype N.continuous_inclusion
  refine ⟨H, fun hPi ↦ ?_⟩
  have hcont : Continuous fun t ↦ (residueSum p g t).toMul :=
    continuous_toMul.comp (continuous_residueSum fun x C hx ↦ (hg x C hx).1)
  have hNPi : BorelHierarchy.IsPi (ℕ → Multiplicative (ZMod p)) a.val
      (N.subgroup : Set (ℕ → Multiplicative (ZMod p))) := by
    convert hPi.preimage hcont using 1
    ext t
    exact (N.subgroup.range_subtype ▸ hH t).symm
  let : PseudoMetricSpace (ℕ → Multiplicative (ZMod p)) := pseudoMetrizableSpacePseudoMetric _
  have hcum : Cumulative (ℕ → Multiplicative (ZMod p)) (.whole a)
      (N.subgroup : Set (ℕ → Multiplicative (ZMod p))) := by
    by_cases hs : ∃ β : Ordinal.{0}, a.val = β + 1
    · exact (cumulative_whole_of_successor _ a hs _).mpr
        (hNPi.mono (zero_lt_one.trans_le ha) (le_add_self.trans le_self_add))
    · exact (cumulative_whole_of_not_successor _ a hs _).mpr
        (hNPi.mono (zero_lt_one.trans_le ha) le_add_self)
  have := (((CosetComplexity.theorem_polishable_complexity N).2.2.2 (.whole a)).2.mp hcum)
  rw [hN] at this
  exact absurd this (not_le_of_gt (FractionalOrdinal.whole_lt_half a))

/-- Hjorth, *Subgroups of abelian Polish groups*, 2006, p. 297: in every uncountable Abelian Polish
group [the multiplicative Borel classes do not bound the complexity of the Polish
subgroups](goal). -/
theorem publishedStatement : PublishedStatement := by
  intro G i t _ hPolish hG
  obtain ⟨L, hL⟩ := exists_compatibleCompleteGroupNorm_of_polishCommGroup G
  let m := SequenceGroups.lengthNormedGroup G L hL
  have hTop : m.toMetricSpace.toUniformSpace.toTopologicalSpace = t :=
    SequenceGroups.lengthNormedGroup_topology G L hL
  have hComplete : @CompleteSpace G m.toMetricSpace.toUniformSpace :=
    SequenceGroups.lengthNormedGroup_complete G L hL
  have hGroup : m.toCommGroup = i := rfl
  clear_value m
  subst hTop hGroup
  exact cofinalNotPi_of_normed G hG

end Papers.ComplexityPolishSubgroups20261115.Hjorth2006

#print axioms Papers.ComplexityPolishSubgroups20261115.Hjorth2006.publishedStatement
