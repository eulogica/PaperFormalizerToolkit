module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorInsertionSummableRowClass
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceBVRows
public import Mathlib.Data.Nat.Pairing

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Filter Set Topology BorelHierarchy
open CofinalSystem

variable {G : Type*} [NormedCommGroup G]

/-- The manuscript's test that the row returns arbitrarily close to the identity. -/
private def returnToOneSet (G : Type*) [NormedCommGroup G] : Set (ℕ → G) :=
  ⋂ k : ℕ, ⋃ n : {n : ℕ // (Nat.unpair k).2 ≤ n},
    {r | dist (r n.val) 1 < 1 / ((Nat.unpair k).1 + 1 : ℝ)}

private theorem mem_returnToOneSet (r : ℕ → G) :
    r ∈ returnToOneSet G ↔ ∀ m N : ℕ, ∃ n ≥ N, dist (r n) 1 < 1 / (m + 1 : ℝ) := by
  simp only [returnToOneSet, mem_iInter, mem_iUnion, mem_ofPred_eq]
  constructor
  · intro h m N
    obtain ⟨n, hn⟩ := h (Nat.pair m N)
    have hN : N ≤ n.val := by simpa only [Nat.unpair_pair] using n.property
    have hNear : dist (r n.val) 1 < 1 / (m + 1 : ℝ) := by
      simpa only [Nat.unpair_pair] using hn
    exact ⟨n.val, hN, hNear⟩
  · intro h k
    obtain ⟨n, hN, hNear⟩ := h (Nat.unpair k).1 (Nat.unpair k).2
    exact ⟨⟨n, hN⟩, hNear⟩

private theorem isPi_two_returnToOneSet : IsPi (ℕ → G) 2 (returnToOneSet G) := by
  change IsSigma (ℕ → G) 2 (returnToOneSet G)ᶜ
  unfold returnToOneSet
  rw [compl_iInter]
  refine isSigma_two_iff_exists_closed.mpr ⟨_, fun k ↦ ?_, rfl⟩
  apply IsOpen.isClosed_compl
  exact isOpen_iUnion fun n ↦ isOpen_lt ((continuous_apply n.val).dist continuous_const)
    continuous_const

theorem continuous_incrementHom (G : Type*) [NormedCommGroup G] :
    Continuous (incrementHom (G := G)) := by
  apply continuous_pi
  intro n
  exact (continuous_apply (n + 1)).inv.mul (continuous_apply n)

/-- Finite variation implies convergence, by reconstructing the
vanishing row of increments and a fixed multiplicative factor. -/
theorem exists_limit_of_finite_increment_length [CompleteSpace G] (r : ℕ → G)
    (hr : incrementHom r ∈ finiteLengthRows (normGroupNorm G)) :
    ∃ a, Tendsto r atTop (𝓝 a) := by
  have hRange : incrementHom r ∈ range (l1RowHom G) := by
    rw [l1RowHom_range_fixedLength G (normGroupNorm G) fun _ ↦ rfl]
    exact hr
  obtain ⟨f, hf⟩ := hRange
  let v := l1Tail G f
  have hInc : incrementHom v = incrementHom r := (l1Tail_increment G f).trans hf
  let q := r * v⁻¹
  have hQ : incrementHom q = 1 := by
    change incrementHom (r * v⁻¹) = 1
    rw [map_mul, map_inv, hInc, mul_inv_cancel]
  have hStep (n : ℕ) : q n = q (n + 1) := by
    have h := congrFun hQ n
    change (q (n + 1))⁻¹ * q n = 1 at h
    have h' := congrArg (fun a ↦ q (n + 1) * a) h
    simpa [mul_assoc] using h'
  have hConst (n : ℕ) : q n = q 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (hStep n).symm.trans ih
  have hEq : r = fun n ↦ q 0 * v n := by
    funext n
    rw [← hConst n]
    change r n = (r n * (v n)⁻¹) * v n
    simp
  rw [hEq]
  exact ⟨q 0 * 1, tendsto_const_nhds.mul (l1Tail_tendsto_one G f)⟩

private theorem tendsto_one_of_returnToOne_of_tendsto (r : ℕ → G) (a : G)
    (hNear : r ∈ returnToOneSet G) (hLimit : Tendsto r atTop (𝓝 a)) :
    Tendsto r atTop (𝓝 1) := by
  by_cases ha : a = 1
  · exact ha ▸ hLimit
  · have hDist := dist_pos.mpr ha
    let ε := dist a 1 / 2
    have hε : 0 < ε := half_pos hDist
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hLimit ε hε
    obtain ⟨n, hn, hnNear⟩ := (mem_returnToOneSet r).mp hNear m N
    have hLt : dist a 1 < dist a 1 := calc
      dist a 1 ≤ dist a (r n) + dist (r n) 1 := dist_triangle _ _ _
      _ < ε + ε := add_lt_add (by rw [dist_comm]; exact hN n hn) (hnNear.trans hm)
      _ = dist a 1 := add_halves _
    exact (lt_irrefl _ hLt).elim

private theorem returnToOne_of_tendsto (r : ℕ → G) (h : Tendsto r atTop (𝓝 1)) :
    r ∈ returnToOneSet G := by
  apply (mem_returnToOneSet r).mpr
  intro m N
  have hPos : (0 : ℝ) < 1 / (m + 1) := by positivity
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp h _ hPos
  exact ⟨max N K, le_max_left _ _, hK _ (le_max_right _ _)⟩

/-- The exact first-difference presentation of the paper's bv₀ row subgroup. -/
theorem isDifferencePi_two_finiteVariationRows [CompleteSpace G] :
    IsDifferencePi (ℕ → G) 2 (finiteVariationRows (normGroupNorm G) : Set (ℕ → G)) := by
  let C := incrementHom (G := G) ⁻¹' (finiteLengthRows (normGroupNorm G) : Set (ℕ → G))
  have hC : IsSigma (ℕ → G) 2 C := isSigma_two_finiteLengthRows.preimage (continuous_incrementHom G)
  refine ⟨returnToOneSet G, Cᶜ, isPi_two_returnToOneSet,
    by simpa only [IsPi, compl_compl] using hC, ?_⟩
  rw [sdiff_compl]
  ext r
  change (Tendsto r atTop (𝓝 1) ∧ incrementHom r ∈ finiteLengthRows (normGroupNorm G)) ↔
    r ∈ returnToOneSet G ∧ incrementHom r ∈ finiteLengthRows (normGroupNorm G)
  constructor
  · exact fun h ↦ ⟨returnToOne_of_tendsto r h.1, h.2⟩
  · rintro ⟨hNear, hFin⟩
    obtain ⟨a, ha⟩ := exists_limit_of_finite_increment_length r hFin
    exact ⟨tendsto_one_of_returnToOne_of_tendsto r a hNear ha, hFin⟩

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
