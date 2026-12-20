module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.EventuallyZeroBoolRows
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableStructureRealizationConvergingRows
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableStructureRealizationRootInsertion

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Set Filter Topology BorelHierarchy
open scoped Ordinal

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- Read the columns of a binary matrix on the even steps and insert the
identity on odd steps. Each column then converges exactly when it is eventually zero. -/
def binaryRowPulse (g : G) (b : ℕ → ℕ → Bool) (n : ℕ) (i : PNat) : G :=
  if n % 2 = 0 ∧ b i.natPred (n / 2) = true then g else 1

omit [DiscreteTopology G] in
theorem continuous_binaryRowPulse (g : G) : Continuous (binaryRowPulse g) := by
  apply continuous_pi
  intro n
  apply continuous_pi
  intro i
  have hd : Continuous (fun v : Bool ↦ if n % 2 = 0 ∧ v = true then g else 1) :=
    continuous_of_discreteTopology
  exact hd.comp ((continuous_apply (n / 2)).comp (continuous_apply i.natPred))

theorem binaryRowPulse_converges_iff (g : G) (hg : g ≠ 1) (b : ℕ → ℕ → Bool) :
    (∃ y : PNat → G, Tendsto (binaryRowPulse g b) atTop (𝓝 y)) ↔
      b ∈ eventuallyZeroBoolRows := by
  rw [mem_eventuallyZeroBoolRows]
  constructor
  · rintro ⟨y, hy⟩ i
    let k := i.succPNat
    have hLim := tendsto_pi_nhds.mp hy k
    have hOpen : IsOpen ({y k} : Set G) := isOpen_discrete _
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hLim.eventually (hOpen.mem_nhds (mem_singleton _)))
    have hIdentity : y k = 1 := by
      have hh : binaryRowPulse g b (2 * N + 1) k = y k := hN _ (by omega)
      have hodd : (2 * N + 1) % 2 ≠ 0 := by omega
      simpa only [binaryRowPulse, hodd, false_and, if_false] using hh.symm
    refine ⟨N, fun m hm ↦ ?_⟩
    have hh : binaryRowPulse g b (2 * m) k = y k := hN _ (by omega)
    have heven : (2 * m) % 2 = 0 := by omega
    have hhalf : (2 * m) / 2 = m := by omega
    by_contra hne
    have ht : b i m = true := by cases hv : b i m <;> simp_all
    have hg' : g = 1 := by
      simpa [binaryRowPulse, heven, hhalf, k, ht, hIdentity] using hh
    exact hg hg'
  · intro hb
    refine ⟨fun _ ↦ 1, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
    obtain ⟨N, hN⟩ := hb i.natPred
    apply tendsto_const_nhds.congr'
    refine eventually_atTop.mpr ⟨2 * N, fun n hn ↦ ?_⟩
    have hn' : N ≤ n / 2 := by omega
    simp [binaryRowPulse, hN (n / 2) hn']

variable {H : Type v} [NormedCommGroup H]

/-- The binary obstruction transfers along the given product identification
and the checked section of the distinguished row. -/
theorem CofinalSystem.not_isSigma_three_nonarchRelativeConvergentStage [Nontrivial G]
    (s : CofinalSystem) {α : CountableOrdinal} (hα : α.val ≠ 0)
    (e : H ≃* (PNat → G)) (he : Continuous e) (heInv : Continuous e.symm) :
    ¬ IsSigma (s.NonarchBefore H α) 3
      {x | s.beforeProjection x ∈ s.stageCarrier α.val} := by
  intro hSigma
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let rows (b : ℕ → ℕ → Bool) (n : ℕ) := e.symm (binaryRowPulse g b n)
  have hrows : Continuous rows := continuous_pi fun n ↦
    heInv.comp ((continuous_apply n).comp (continuous_binaryRowPulse g))
  let code := fun b ↦ s.rootInsert (α := α) (rows b)
  have hc : Continuous code := (s.continuous_rootInsert (α := α)).comp hrows
  have heq : code ⁻¹' {x | s.beforeProjection x ∈ s.stageCarrier α.val} =
      eventuallyZeroBoolRows := by
    ext b
    change s.beforeProjection (s.rootInsert (rows b)) ∈ s.stageCarrier α.val ↔ _
    rw [s.mem_nonarchRelativeConvergentStage_iff hα, s.nonarchRootRowHom_rootInsert]
    refine Iff.trans ?_ (binaryRowPulse_converges_iff g hg b)
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨e y, by simpa [rows, Function.comp_def] using he.continuousAt.tendsto.comp hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨e.symm y, heInv.continuousAt.tendsto.comp hy⟩
  apply not_isSigma_three_eventuallyZeroBoolRows
  rw [← heq]
  exact hSigma.preimage hc

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
