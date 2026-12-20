module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.EventuallyZeroBoolRows
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Topology.Sequences

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Filter Set Topology BorelHierarchy

variable {G : Type*} [One G] [TopologicalSpace G]

/-- At the even location of a binary entry, use its row's prescribed
group element if the entry is true. Odd locations always have value one. -/
def scaledBinaryPulse (g : ℕ → G) (b : ℕ → ℕ → Bool) (n : ℕ) : G :=
  let p := Nat.unpair (n / 2)
  if n % 2 = 0 ∧ b p.1 p.2 = true then g p.1 else 1

theorem continuous_scaledBinaryPulse (g : ℕ → G) : Continuous (scaledBinaryPulse g) := by
  apply continuous_pi
  intro n
  let p := Nat.unpair (n / 2)
  let f (v : Bool) : G := if n % 2 = 0 ∧ v = true then g p.1 else 1
  have hf : Continuous f := continuous_of_discreteTopology
  exact hf.comp ((continuous_apply p.2).comp (continuous_apply p.1))

omit [TopologicalSpace G] in
theorem scaledBinaryPulse_odd (g : ℕ → G) (b : ℕ → ℕ → Bool) (n : ℕ) :
    scaledBinaryPulse g b (2 * n + 1) = 1 := by
  have h : (2 * n + 1) % 2 ≠ 0 := by omega
  unfold scaledBinaryPulse
  exact if_neg (fun hp ↦ h hp.1)

omit [TopologicalSpace G] in
theorem scaledBinaryPulse_pair (g : ℕ → G) (b : ℕ → ℕ → Bool) (i j : ℕ) :
    scaledBinaryPulse g b (2 * Nat.pair i j) = if b i j = true then g i else 1 := by
  have hEven : (2 * Nat.pair i j) % 2 = 0 := by omega
  have hDiv : (2 * Nat.pair i j) / 2 = Nat.pair i j := by omega
  simp [scaledBinaryPulse, hEven, hDiv]

variable [T2Space G]

/-- The paper's binary-row reduction on arbitrary base groups with a
sequence of nonidentity points tending to the identity. The inserted odd
points make the limit forced, and each bad binary row contributes a
fixed nonidentity point arbitrarily far out in the output. -/
theorem scaledBinaryPulse_converges_iff (g : ℕ → G) (hg : Tendsto g atTop (𝓝 1))
    (hne : ∀ i, g i ≠ 1) (b : ℕ → ℕ → Bool) :
    (∃ a, Tendsto (scaledBinaryPulse g b) atTop (𝓝 a)) ↔ b ∈ eventuallyZeroBoolRows := by
  rw [mem_eventuallyZeroBoolRows]
  constructor
  · rintro ⟨a, ha⟩ i
    have hOdd : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun k ↦ ⟨k, fun n hn ↦ by omega⟩
    have hOddConst : (fun n : ℕ ↦ scaledBinaryPulse g b (2 * n + 1)) = fun _ ↦ (1 : G) :=
      funext (scaledBinaryPulse_odd g b)
    have hOne : Tendsto (fun _ : ℕ ↦ (1 : G)) atTop (𝓝 a) := hOddConst ▸ ha.comp hOdd
    have ha1 : a = 1 := tendsto_nhds_unique hOne tendsto_const_nhds
    subst a
    have hOpen : IsOpen ({g i} : Set G)ᶜ := isClosed_singleton.isOpen_compl
    have h1 : (1 : G) ∈ ({g i} : Set G)ᶜ := (hne i).symm
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ha.eventually (hOpen.mem_nhds h1))
    refine ⟨N, fun j hj ↦ ?_⟩
    by_contra hjFalse
    have hjTrue : b i j = true := by cases h : b i j <;> simp_all
    have hPair := Nat.right_le_pair i j
    have hPulse := hN (2 * Nat.pair i j) (by omega)
    rw [scaledBinaryPulse_pair, if_pos hjTrue] at hPulse
    exact hPulse (mem_singleton _)
  · intro hb
    choose M hM using hb
    refine ⟨1, tendsto_def.mpr fun U hU ↦ ?_⟩
    obtain ⟨I, hI⟩ := eventually_atTop.mp (hg.eventually hU)
    let J := (Finset.range I).sup M
    have hOne : (1 : G) ∈ U := mem_of_mem_nhds hU
    change ∀ᶠ n : ℕ in atTop, scaledBinaryPulse g b n ∈ U
    refine eventually_atTop.mpr ⟨2 * Nat.pair I J + 1, fun n hn ↦ ?_⟩
    let p := Nat.unpair (n / 2)
    by_cases hpulse : n % 2 = 0 ∧ b p.1 p.2 = true
    · have hi : I ≤ p.1 := by
        by_contra hSmall
        have hi : p.1 < I := lt_of_not_ge hSmall
        have hj : p.2 < M p.1 := by
          by_contra hj'
          have hf := hM p.1 p.2 (le_of_not_gt hj')
          rw [hpulse.2] at hf
          contradiction
        have hJ : M p.1 ≤ J := Finset.le_sup (f := M) (Finset.mem_range.mpr hi)
        have hPair := (Nat.pair_lt_pair_left p.2 hi).trans
          (Nat.pair_lt_pair_right I (hj.trans_le hJ))
        have hUnpair : Nat.pair p.1 p.2 = n / 2 := Nat.pair_unpair _
        omega
      change (if n % 2 = 0 ∧ b p.1 p.2 = true then g p.1 else 1) ∈ U
      rw [if_pos hpulse]
      exact hI p.1 hi
    · change (if n % 2 = 0 ∧ b p.1 p.2 = true then g p.1 else 1) ∈ U
      rwa [if_neg hpulse]

section Nondiscrete

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [FirstCountableTopology H]

omit [T2Space H] in
/-- In a nondiscrete first-countable topological group the identity is
a limit of nonidentity points. -/
theorem exists_nonidentity_sequence_tendsto_one_of_nondiscrete
    (h : ¬ DiscreteTopology H) :
    ∃ g : ℕ → H, (∀ n, g n ≠ 1) ∧ Tendsto g atTop (𝓝 1) := by
  have hClosure : (1 : H) ∈ closure (({1} : Set H)ᶜ) := by
    rw [closure_compl]
    intro hInterior
    have hEq : interior ({1} : Set H) = {1} :=
      subset_antisymm interior_subset (singleton_subset_iff.mpr hInterior)
    exact h (discreteTopology_iff_isOpen_singleton_one.mpr (hEq ▸ isOpen_interior))
  exact mem_closure_iff_seq_limit.mp hClosure

/-- The generic terminal convergence condition is never third additive
over the manuscript's nondiscrete base group. The continuous reduction
uses the verified binary eventual-zero matrix obstruction. -/
theorem not_isSigma_three_convergent_rows (h : ¬ DiscreteTopology H) :
    ¬ IsSigma (ℕ → H) 3 {r | ∃ a, Tendsto r atTop (𝓝 a)} := by
  obtain ⟨g, hne, hg⟩ := exists_nonidentity_sequence_tendsto_one_of_nondiscrete h
  intro hSigma
  have hPreimage : scaledBinaryPulse g ⁻¹' {r | ∃ a, Tendsto r atTop (𝓝 a)} =
      eventuallyZeroBoolRows := by
    ext b
    exact scaledBinaryPulse_converges_iff g hg hne b
  exact not_isSigma_three_eventuallyZeroBoolRows
    (hPreimage ▸ hSigma.preimage (continuous_scaledBinaryPulse g))

end Nondiscrete

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
