module

public import Papers.NiemiecUniversalGroups260925151v1.T1
public import Papers.NiemiecUniversalGroups260925151v1.T13
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Dynamics

/-! Comeagerness of the set of topological generators. -/

public section

set_option linter.unusedVariables false
set_option linter.style.openClassical false
set_option warn.classDefReducibility false
open scoped Classical

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology

variable (U : ℝ≥0∞ → ℕ → Type u) [∀ r N, AddCommGroup (U r N)]
  (v : ∀ r N, AddGroupNorm (U r N))

-- @node: dense_integerMultiple_hits_of_dyadicRoots
/-- In a normed abelian group, suppose [finite-order elements are dense](hyp:hd) and
[every finite-order element has a root of every power-of-two order whose norm is divided
by that same power of two](hyp:hroots). If [O is open](hyp:hO) and [nonempty](hyp:hne),
[the elements having an integer multiple in O form a dense set](goal). -/
lemma dense_integerMultiple_hits_of_dyadicRoots
    {G : Type*} [NormedAddCommGroup G]
    (hd : Dense {x : G | IsOfFinAddOrder x})
    (hroots : ∀ (n : ℕ) (a : G), IsOfFinAddOrder a →
      ∃ t : G, (2 ^ n : ℕ) • t = a ∧ ‖t‖ = ‖a‖ / (2 : ℝ) ^ n)
    {O : Set G} (hO : IsOpen O) (hne : O.Nonempty) :
    Dense {x : G | ∃ m : ℤ, m • x ∈ O} := by
  classical
  obtain ⟨a, haO, ha⟩ := hd.inter_open_nonempty O hO hne
  apply dense_iff_inter_open.mpr
  intro V hV hVne
  obtain ⟨b, hbV, hb⟩ := hd.inter_open_nonempty V hV hVne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV b hbV
  obtain ⟨M, hM⟩ := (hb.finite_zmultiples.image (fun z : G ↦ ‖z‖)).bddAbove
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((‖a‖ + M) / ε)
    (by norm_num : (1 : ℝ) < 2)
  have hbound : ‖a - (2 ^ n : ℕ) • b‖ ≤ ‖a‖ + M := by
    apply (norm_sub_le _ _).trans
    exact add_le_add le_rfl (hM ⟨(2 ^ n : ℕ) • b,
      AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples b) _, rfl⟩)
  have hfin : IsOfFinAddOrder (a - (2 ^ n : ℕ) • b) := by
    simpa only [sub_eq_add_neg] using ha.add (hb.nsmul (n := 2 ^ n)).neg
  obtain ⟨t, ht, htnorm⟩ := hroots n (a - (2 ^ n : ℕ) • b) hfin
  have htε : ‖t‖ < ε := by
    rw [htnorm]
    apply (div_le_div_of_nonneg_right hbound (by positivity)).trans_lt
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mpr
    have hh := (div_lt_iff₀ hε).mp hn
    nlinarith
  refine ⟨b + t, hball ?_, ⟨((2 ^ n : ℕ) : ℤ), ?_⟩⟩
  · simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using htε
  · have heq : (2 ^ n : ℕ) • (b + t) = a := by
      rw [nsmul_add, ht]
      abel
    simpa only [natCast_zsmul, heq] using haO

-- @node: generators_residual_of_dyadicRoots
/-- In a normed abelian group with a countable topological basis, if
[finite-order elements are dense](hyp:hd) and [every finite-order element has a root of every
power-of-two order whose norm is divided by that same power of two](hyp:hroots),
[the elements whose integer multiples are dense form a residual set](goal). -/
lemma generators_residual_of_dyadicRoots
    {G : Type*} [NormedAddCommGroup G] [SecondCountableTopology G]
    (hd : Dense {x : G | IsOfFinAddOrder x})
    (hroots : ∀ (n : ℕ) (a : G), IsOfFinAddOrder a →
      ∃ t : G, (2 ^ n : ℕ) • t = a ∧ ‖t‖ = ‖a‖ / (2 : ℝ) ^ n) :
    topologicalGenerators G ∈ residual G := by
  let B := countableBasis G
  let W : B → Set G := fun O ↦ {x | ∃ m : ℤ, m • x ∈ (O : Set G)}
  have hopen : ∀ O : B, IsOpen (W O) := by
    intro O
    have heq : W O = ⋃ m : ℤ, (fun x : G ↦ m • x) ⁻¹' (O : Set G) := by
      ext x
      simp only [W, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
    rw [heq]
    apply isOpen_iUnion
    intro m
    exact (isOpen_of_mem_countableBasis O.property).preimage (by fun_prop)
  have hdense : ∀ O : B, Dense (W O) := fun O ↦
    dense_integerMultiple_hits_of_dyadicRoots hd hroots
      (isOpen_of_mem_countableBasis O.property)
      (nonempty_of_mem_countableBasis O.property)
  have hres : (⋂ O : B, W O) ∈ residual G :=
    countable_iInter_mem.mpr (fun O ↦ residual_of_dense_open (hopen O) (hdense O))
  apply Filter.mem_of_superset hres
  intro x hx
  apply (isBasis_countableBasis G).dense_iff.mpr
  intro O hO _
  obtain ⟨m, hm⟩ := Set.mem_iInter.mp hx ⟨O, hO⟩
  exact ⟨m • x, hm, AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples x) m⟩

-- @node: thm:g-r-0-is-generically-monothetic
/-- Assume [the Niemiec characterization](hyp:niemiecCharacterization_of_gate) and
[the Niemiec extension property](hyp:niemiecExtensionProperty_of_gate).
For [a diameter parameter](hyp:r) [equal to one or infinity](hyp:hr),
[the elements whose integer multiples
are dense in the exponent-zero family member form a residual set](goal). -/
theorem niemiecGenericallyMonothetic
    (niemiecCharacterization_of_gate : niemiecCharacterization U v)
    (niemiecExtensionProperty_of_gate :
      niemiecExtensionProperty U v niemiecCharacterization_of_gate)
    (r : ℝ≥0∞) (hr : ExactHalvesDiameterParameter r) :
    topologicalGenerators (rootGroup U v niemiecCharacterization_of_gate r) ∈
      residual (rootGroup U v niemiecCharacterization_of_gate r) := by
  obtain ⟨A, _, p, hs, ⟨e, he⟩, _⟩ :=
    niemiecCharacterization_of_gate r hr 0 (Or.inl rfl)
  have hclass : ValuedGroupClassZero A p r := by
    simpa only [InValuedClass, show ¬ 2 ≤ (0 : ℕ) by omega, ↓reduceDIte]
      using hs.1.2
  have : SeparableSpace (WithValue A p) := hclass.separable.separable
  have : SeparableSpace (rootGroup U v niemiecCharacterization_of_gate r) :=
    e.surjective.denseRange.separableSpace he.continuous
  have hd : Dense {x : rootGroup U v niemiecCharacterization_of_gate r |
      IsOfFinAddOrder x} := by
    apply (e.surjective.denseRange.dense_image he.continuous (hs.2.2.2 rfl)).mono
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨n, hn, by simpa only [map_nsmul, map_zero] using congrArg e hnx⟩
  apply generators_residual_of_dyadicRoots hd
  intro n a ha
  obtain ⟨t, _, ht, hnorm⟩ := dyadicRoots U v
    niemiecCharacterization_of_gate niemiecExtensionProperty_of_gate r hr n a ha
  exact ⟨t, ht, hnorm⟩

end Papers.NiemiecUniversalGroups260925151v1
