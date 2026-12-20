module

public import Papers.DixmierSpectra260926319v2.Certificate.UniformOrbitFusionLimit
public import Papers.DixmierSpectra260926319v2.Certificate.EventualEqualityQuotient
public import Mathlib.Data.Finset.Range

/-!
# Orbit equivalence of the branch limits

An initial finite difference becomes a fixed left translation on the tail of
the branch. A later unequal bit separates the branches from the corresponding
closed piece of the orbit relation.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter Set Topology TopologicalSpace

namespace ClosedOrbitCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]

/-- Close each initial finite family of orbit pieces under transposition and
add the diagonal. -/
def increasingSymmetric [T2Space X] (K : ClosedOrbitCover G X) : ClosedOrbitCover G X where
  piece n := diagonal X ∪ ⋃ i ∈ Finset.range (n + 1), K.piece i ∪ Prod.swap ⁻¹' K.piece i
  closed_piece n := isClosed_diagonal.union (isClosed_biUnion_finset fun i _ ↦
    (K.closed_piece i).union ((K.closed_piece i).preimage continuous_swap))
  covers x y := by
    constructor
    · intro h
      obtain ⟨i, hi⟩ := (K.covers x y).1 h
      exact ⟨i, Or.inr (mem_iUnion.2 ⟨i, mem_iUnion.2
        ⟨Finset.mem_range.2 (Nat.lt_succ_self i), Or.inl hi⟩⟩)⟩
    · rintro ⟨n, h | h⟩
      · have hxy : x = y := h
        exact hxy ▸ MulAction.mem_orbit_iff.2 ⟨1, one_smul _ _⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        obtain ⟨_, hi | hi⟩ := mem_iUnion.1 hi
        · exact (K.covers x y).2 ⟨i, hi⟩
        · obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 ((K.covers y x).2 ⟨i, hi⟩)
          exact MulAction.mem_orbit_iff.2 ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩

theorem monotone_increasingSymmetric [T2Space X] (K : ClosedOrbitCover G X) :
    Monotone K.increasingSymmetric.piece := by
  intro n m hnm p hp
  rcases hp with hp | hp
  · exact Or.inl hp
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    obtain ⟨hi, hp⟩ := mem_iUnion.1 hi
    exact Or.inr (mem_iUnion.2 ⟨i, mem_iUnion.2
      ⟨Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le (Nat.succ_le_succ hnm)), hp⟩⟩)

theorem swap_mem_increasingSymmetric [T2Space X] (K : ClosedOrbitCover G X)
    {n : ℕ} {x y : X} (h : (x, y) ∈ K.increasingSymmetric.piece n) :
    (y, x) ∈ K.increasingSymmetric.piece n := by
  rcases h with h | h
  · exact Or.inl (mem_diagonal_iff.2 (mem_diagonal_iff.1 h).symm)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    obtain ⟨hi, h⟩ := mem_iUnion.1 hi
    exact Or.inr (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hi, h.elim Or.inr Or.inl⟩⟩)

end ClosedOrbitCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G]
  [SeparableSpace G] [MetricSpace X] [CompleteSpace X] [ContinuousSMul G X]

local notation "𝒟[" G ", " X "]" => GoodOrbitClosure G (inferInstance : TopologicalSpace X)

namespace OrbitFusionData

variable {r : 𝒟[G, X] → X} {B : ℕ → Set X} {K : ClosedOrbitCover G X}
  (d : OrbitFusionData r B K)

/-- After the last disagreement, both word sequences append the same suffixes. -/
theorem branchLimit_mem_orbit_of_E0 (C : 𝒟[G, X]) {a b : ℕ → Bool} (h : beckerKechrisE0 a b) :
    d.branchLimit C b ∈ MulAction.orbit G (d.branchLimit C a) := by
  obtain ⟨N, hN⟩ := h
  let g := d.branchWord N C b * (d.branchWord N C a)⁻¹
  have hWord : ∀ n, N ≤ n → d.branchWord n C b = g * d.branchWord n C a := by
    refine Nat.le_induction ?_ ?_
    · simp [g, mul_assoc]
    · intro n hn ih
      rw [d.branchWord_succ n C b, d.branchWord_succ n C a, hN n hn]
      cases hb : b n with
      | false =>
        change d.branchWord n C b = g * d.branchWord n C a
        exact ih
      | true =>
        change d.branchWord n C b * denseSeq G (d.shiftIndex n C) =
          g * (d.branchWord n C a * denseSeq G (d.shiftIndex n C))
        rw [ih, mul_assoc]
  have ht : Tendsto (fun n ↦ g • (d.branchWord n C a • r C)) atTop
      (𝓝 (g • d.branchLimit C a)) :=
    (continuous_const_smul g).continuousAt.tendsto.comp (d.tendsto_branchLimit C a)
  have hEq : (fun n ↦ g • (d.branchWord n C a • r C)) =ᶠ[atTop]
      (fun n ↦ d.branchWord n C b • r C) :=
    (eventually_ge_atTop N).mono fun n hn ↦ by
      change g • (d.branchWord n C a • r C) = d.branchWord n C b • r C
      rw [hWord n hn]
      exact (mul_smul g (d.branchWord n C a) (r C)).symm
  exact MulAction.mem_orbit_iff.2
    ⟨g, tendsto_nhds_unique_of_eventuallyEq ht (d.tendsto_branchLimit C b) hEq⟩

private theorem branchLimits_avoid_of_zero_one (C : 𝒟[G, X]) (a b : ℕ → Bool) (n : ℕ)
    (ha : a n = false) (hb : b n = true) :
    (d.branchLimit C a, d.branchLimit C b) ∉ K.piece n := by
  apply Set.disjoint_left.1 ((d.window_step n C).avoids
    (fun i : Fin n ↦ a i.val) (fun i : Fin n ↦ b i.val))
  constructor
  · have h := d.branchLimit_mem_branchClosed (n + 1) C a
    simpa only [branchClosed, d.branchWord_succ, ha] using h
  · have h := d.branchLimit_mem_branchClosed (n + 1) C b
    simpa only [branchClosed, d.branchWord_succ, hb] using h

theorem branchLimits_avoid_of_ne (C : 𝒟[G, X]) (a b : ℕ → Bool) (n : ℕ)
    (hSwap : ∀ {x y : X}, (x, y) ∈ K.piece n → (y, x) ∈ K.piece n)
    (h : a n ≠ b n) :
    (d.branchLimit C a, d.branchLimit C b) ∉ K.piece n := by
  cases ha : a n <;> cases hb : b n
  · exact (h (ha.trans hb.symm)).elim
  · exact d.branchLimits_avoid_of_zero_one C a b n ha hb
  · intro hMem
    exact d.branchLimits_avoid_of_zero_one C b a n hb ha (hSwap hMem)
  · exact (h (ha.trans hb.symm)).elim

theorem branchLimit_mem_orbit_iff (C : 𝒟[G, X]) (a b : ℕ → Bool)
    (hMono : Monotone K.piece)
    (hSwap : ∀ {n : ℕ} {x y : X}, (x, y) ∈ K.piece n → (y, x) ∈ K.piece n) :
    d.branchLimit C b ∈ MulAction.orbit G (d.branchLimit C a) ↔ beckerKechrisE0 a b := by
  classical
  refine ⟨?_, d.branchLimit_mem_orbit_of_E0 C⟩
  intro h
  obtain ⟨N, hN⟩ := (K.covers _ _).1 h
  refine ⟨N, fun n hn ↦ by_contra fun hne ↦ ?_⟩
  exact d.branchLimits_avoid_of_ne C a b n hSwap hne (hMono hn hN)

theorem injective_branchLimit (C : 𝒟[G, X])
    (hDiag : ∀ n, diagonal X ⊆ K.piece n)
    (hSwap : ∀ {n : ℕ} {x y : X}, (x, y) ∈ K.piece n → (y, x) ∈ K.piece n) :
    Function.Injective (d.branchLimit C) := by
  intro a b h
  funext n
  by_contra hne
  have hMem : (d.branchLimit C a, d.branchLimit C b) ∈ K.piece n :=
    hDiag n (mem_diagonal_iff.2 h)
  exact d.branchLimits_avoid_of_ne C a b n hSwap hne hMem

end OrbitFusionData

section Uniform

variable [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- On the whole Borel family of good orbit closures, the fusion constructs a
jointly Borel reduction of equality of the closure and eventual equality. -/
theorem exists_uniformOrbitFusionReduction (K : ClosedOrbitCover G X) :
    ∃ f : 𝒟[G, X] × (ℕ → Bool) → X, Measurable f ∧
      (∀ C, Continuous (fun a ↦ f (C, a))) ∧
      (∀ C, Function.Injective (fun a ↦ f (C, a))) ∧
      (∀ C a, closure (MulAction.orbit G (f (C, a))) = C.val) ∧
      (∀ p q, (p.1 = q.1 ∧ beckerKechrisE0 p.2 q.2) ↔ f q ∈ MulAction.orbit G (f p)) := by
  let L := K.increasingSymmetric
  obtain ⟨r, B, hr, hC, _, _, hBasis, ⟨d⟩⟩ := exists_orbitFusionData L
  refine ⟨fun p ↦ d.branchLimit p.1 p.2, d.measurable_branchLimit hr,
    d.continuous_branchLimit, fun C ↦ d.injective_branchLimit C (fun _ _ hp ↦ Or.inl hp)
      K.swap_mem_increasingSymmetric, d.closure_orbit_branchLimit hC hBasis, ?_⟩
  rintro ⟨C, a⟩ ⟨D, b⟩
  change (C = D ∧ beckerKechrisE0 a b) ↔
    d.branchLimit D b ∈ MulAction.orbit G (d.branchLimit C a)
  constructor
  · rintro ⟨rfl, h⟩
    exact d.branchLimit_mem_orbit_of_E0 C h
  · intro h
    have hClos : C.val = D.val := by
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 h
      calc
        C.val = closure (MulAction.orbit G (d.branchLimit C a)) :=
          (d.closure_orbit_branchLimit hC hBasis C a).symm
        _ = closure (MulAction.orbit G (d.branchLimit D b)) := by
          rw [← hg, MulAction.orbit_smul]
        _ = D.val := d.closure_orbit_branchLimit hC hBasis D b
    have heq : C = D := Subtype.ext hClos
    subst D
    exact ⟨rfl, (d.branchLimit_mem_orbit_iff C a b K.monotone_increasingSymmetric
      K.swap_mem_increasingSymmetric).1 h⟩

end Uniform

end Papers.DixmierSpectra260926319v2.Certificate

end
