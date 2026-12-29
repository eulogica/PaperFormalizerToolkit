module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.KechrisWadgeCompletenessStatement
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.Sequences

/-!
# Zero-dimensional Polish spaces as retracts of the Baire space

A Polish space with a basis of clopen sets is homeomorphic to a closed subset of the Baire space
(Kechris, *Classical Descriptive Set Theory*, Theorem 7.8). As non-empty closed subsets of the
Baire space are retracts, the space is a retract of the Baire space.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace Filter

/-- A second countable metric space with a clopen basis has a countable partition into clopen
sets of small diameter: [a locally constant label](goal) whose fibres have distances below
[the given bound](hyp:he). -/
theorem HasClopenBasis.exists_label {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    (hX : HasClopenBasis X) {e : ℝ} (he : 0 < e) :
    ∃ p : X → ℕ, Continuous p ∧ ∀ x y, p x = p y → dist x y < e := by
  classical
  choose U hU hxU hUb using fun x : X ↦
    hX.exists_subset_of_mem_open (Metric.mem_ball_self (x := x) (half_pos he)) Metric.isOpen_ball
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.countable_cover_nhds fun x ↦ (hU x).isOpen.mem_nhds (hxU x)
  rcases T.eq_empty_or_nonempty with rfl | hne
  · have : IsEmpty X := by
      constructor
      intro x
      have hx : x ∈ (univ : Set X) := mem_univ x
      rw [← hcov] at hx
      simp at hx
    exact ⟨fun _ ↦ 0, continuous_const, fun x ↦ isEmptyElim x⟩
  obtain ⟨t, rfl⟩ := hT.exists_eq_range hne
  have hex (x : X) : ∃ n, x ∈ U (t n) := by
    have hx : x ∈ (univ : Set X) := mem_univ x
    rw [← hcov] at hx
    simpa using hx
  refine ⟨fun x ↦ Nat.find (hex x), ?_, fun x y hxy ↦ ?_⟩
  · rw [continuous_discrete_rng]
    intro n
    have hEq : (fun x ↦ Nat.find (hex x)) ⁻¹' {n} = U (t n) \ ⋃ m ∈ Finset.range n, U (t m) := by
      ext x
      simp [Nat.find_eq_iff]
    rw [hEq]
    exact (hU _).isOpen.sdiff (isClosed_biUnion_finset fun m _ ↦ (hU _).isClosed)
  · have h1 := hUb _ (Nat.find_spec (hex x))
    have h2 := hUb _ (Nat.find_spec (hex y))
    change Nat.find (hex x) = Nat.find (hex y) at hxy
    rw [← hxy] at h2
    calc dist x y ≤ dist x (t (Nat.find (hex x))) + dist y (t (Nat.find (hex x))) :=
          dist_triangle_right _ _ _
      _ < e / 2 + e / 2 := add_lt_add h1 h2
      _ = e := add_halves e

/-- A Polish space with a clopen basis embeds in the Baire space with closed image. -/
theorem HasClopenBasis.exists_isClosedEmbedding {X : Type*} [TopologicalSpace X] [PolishSpace X]
    (hX : HasClopenBasis X) : ∃ e : X → ℕ → ℕ, IsClosedEmbedding e := by
  let : UpgradedIsCompletelyMetrizableSpace X := upgradeIsCompletelyMetrizable X
  choose p hp hdist using fun n : ℕ ↦ hX.exists_label (e := 1 / (n + 1 : ℝ)) (by positivity)
  let e (x : X) (n : ℕ) : ℕ := p n x
  have he : Continuous e := continuous_pi hp
  have hinj : Function.Injective e := by
    intro x y hxy
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact ((hdist n x y (congrFun hxy n)).trans hn).le
  refine ⟨e, IsClosedEmbedding.of_continuous_injective_isClosedMap he hinj fun C hC ↦ ?_⟩
  refine IsSeqClosed.isClosed fun u y hu huy ↦ ?_
  choose v hv hvu using hu
  have hcauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hn' : ∀ᶠ k in atTop, u k n = y n := by
      have := ((continuous_apply n).tendsto y).comp huy
      rwa [nhds_discrete, tendsto_pure] at this
    obtain ⟨N, hN⟩ := eventually_atTop.mp hn'
    refine ⟨N, fun k hk ↦ (hdist n _ _ ?_).trans hn⟩
    have h1 := hN k hk
    have h2 := hN N le_rfl
    rw [← hvu] at h1 h2
    exact h1.trans h2.symm
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x, hC.mem_of_tendsto hx (Eventually.of_forall hv), ?_⟩
  refine tendsto_nhds_unique ((he.tendsto x).comp hx) ?_
  have hEq : e ∘ v = u := funext hvu
  rwa [hEq]

/-- A [non-empty Polish space with a clopen basis](hyp:hX) is
[a retract of the Baire space](goal). -/
theorem HasClopenBasis.exists_baire_retract {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [Nonempty X] (hX : HasClopenBasis X) :
    ∃ (s : X → ℕ → ℕ) (r : (ℕ → ℕ) → X), Continuous s ∧ Continuous r ∧ ∀ x, r (s x) = x := by
  obtain ⟨e, he⟩ := hX.exists_isClosedEmbedding
  obtain ⟨f, hf, -, hfc⟩ :=
    PiNat.exists_retraction_subtype_of_isClosed he.isClosed_range (range_nonempty e)
  let h := he.isEmbedding.toHomeomorph
  refine ⟨e, fun c ↦ h.symm (f c), he.continuous, h.symm.continuous.comp hfc, fun x ↦ ?_⟩
  have h1 : f (e x) = h x := hf ⟨e x, mem_range_self x⟩
  change h.symm (f (e x)) = x
  rw [h1, h.symm_apply_apply]

end Papers.ComplexityPolishSubgroups20261115

#print axioms Papers.ComplexityPolishSubgroups20261115.HasClopenBasis.exists_baire_retract
