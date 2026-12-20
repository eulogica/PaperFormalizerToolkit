module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelBranchChoice
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.MetricSpace.CantorScheme

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.BorelBranchChoice

open Set Filter Topology

variable {X : Type*} (P : List ℕ → Set X) (root : ∀ x, x ∈ P [])
  (extend : ∀ x s, x ∈ P s → ∃ k, x ∈ P (k :: s))

/-- The infinite branch obtained by reading each chosen child in order. -/
noncomputable def branch (x : X) (n : ℕ) : ℕ :=
  (selectedPrefix P root extend (n + 1) x).val.headD 0

theorem branch_res (x : X) (n : ℕ) :
    PiNat.res (branch P root extend x) n = (selectedPrefix P root extend n x).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨k, hk⟩ := prefix_succ_eq_cons P root extend n x
    rw [PiNat.res_succ, ih, hk]
    simp [branch, hk]

theorem measurable_branch [MeasurableSpace X] (hP : ∀ s, MeasurableSet (P s)) :
    Measurable (branch P root extend) := by
  apply measurable_pi_lambda
  intro n
  have hHead : @Measurable (List ℕ) ℕ ⊤ _ (fun s ↦ s.headD 0) :=
    fun _ _ ↦ trivial
  exact hHead.comp (measurable_prefix P hP root extend (n + 1))

/-- Borel tests on the parameter determine a measurable selector in a
complete metric realization of a closed shrinking scheme. The domain C
has its induced measurable space. Its Borelness need not be known. -/
theorem exists_measurable_fiber_selector_of_scheme
    {Y Z : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [MetricSpace Z] [CompleteSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {π : Z → Y} (hπ : Continuous π) (C : Set Y) (S : List ℕ → Set Z)
    (hClosed : ∀ s, IsClosed (S s)) (hAnti : CantorScheme.Antitone S)
    (hDiam : CantorScheme.VanishingDiam S)
    (Q : List ℕ → Set C) (hQ : ∀ s, MeasurableSet (Q s)) (hRoot : ∀ x, x ∈ Q [])
    (hExtend : ∀ x s, x ∈ Q s → ∃ k, x ∈ Q (k :: s))
    (hWitness : ∀ x s, x ∈ Q s → ∃ z ∈ S s, π z = x.val) :
    ∃ g : C → Z, Measurable g ∧ ∀ x, π (g x) = x.val := by
  let b := branch Q hRoot hExtend
  have hInhabited (x : C) : ∃ z, (∀ n, z ∈ S (PiNat.res (b x) n)) ∧ π z = x.val := by
    have hNodes (n : ℕ) : x ∈ Q (PiNat.res (b x) n) := by
      rw [branch_res]
      exact (selectedPrefix Q hRoot hExtend n x).property
    choose z hz hzπ using fun n ↦ hWitness x (PiNat.res (b x) n) (hNodes n)
    have hNested : Antitone (fun n ↦ S (PiNat.res (b x) n)) := by
      apply antitone_nat_of_succ_le
      intro n
      exact hAnti _ _
    have hCauchy : CauchySeq z := by
      refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := hDiam.dist_lt ε hε (b x)
      exact ⟨N, fun m hm n hn ↦ hN _ (hNested hm (hz m)) _ (hNested hn (hz n))⟩
    obtain ⟨z₀, hz₀⟩ := cauchySeq_tendsto_of_complete hCauchy
    refine ⟨z₀, fun n ↦ (hClosed _).mem_of_tendsto hz₀ ?_, ?_⟩
    · exact eventually_atTop.mpr ⟨n, fun m hm ↦ hNested hm (hz m)⟩
    · have hz₀' : Tendsto (fun n ↦ π (z n)) atTop (𝓝 (π z₀)) := hπ.continuousAt.tendsto.comp hz₀
      exact tendsto_nhds_unique hz₀' (by simpa only [hzπ] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ x.val) atTop (𝓝 x.val)))
  have hDomain (x : C) : b x ∈ (CantorScheme.inducedMap S).1 := by
    obtain ⟨z, hz, _⟩ := hInhabited x
    exact ⟨z, mem_iInter.mpr hz⟩
  let g : C → Z := fun x ↦ (CantorScheme.inducedMap S).2 ⟨b x, hDomain x⟩
  refine ⟨g, hDiam.map_continuous.measurable.comp ((measurable_branch Q hRoot hExtend hQ).subtype_mk), ?_⟩
  intro x
  obtain ⟨z, hz, hzπ⟩ := hInhabited x
  have heq : g x = z := by
    by_contra h
    obtain ⟨N, hN⟩ := hDiam.dist_lt (dist (g x) z) (dist_pos.mpr h) (b x)
    exact (lt_irrefl _) (hN _ (CantorScheme.map_mem ⟨b x, hDomain x⟩ N) _ (hz N))
  exact heq ▸ hzπ

end Papers.ComplexityPolishSubgroups20261115.BorelBranchChoice
