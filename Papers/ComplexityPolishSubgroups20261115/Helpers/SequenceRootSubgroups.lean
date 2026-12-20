module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceBeforePseudolengthTopology
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The literal S_alpha and D_alpha carriers are actual subgroups

Lengths and variations remain extended-valued on all rows. Their finite-value
carriers are genuine subgroups, proved using the GroupNorm inequalities. The
vanishing finite-variation carrier uses precisely r_(n+1)^(-1) r_n. Pullback by
actual recursive root evaluation and the injective ambient inclusion gives the
source S/D subgroups, with exact equality to the existing literal carrier sets.
No stronger topology, completeness, or tail-product inverse is assumed here.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Filter Topology
open scoped ENNReal

variable {G : Type*} [CommGroup G]

/-- Safe global extended length; finite-domain assertions are kept separate. -/
def extendedLength (L : GroupNorm G) (g : G) : ℝ≥0∞ := ENNReal.ofReal (L g)

@[simp] theorem extendedLength_one (L : GroupNorm G) : extendedLength L 1 = 0 := by
  simp [extendedLength, map_one_eq_zero]

@[simp] theorem extendedLength_inv (L : GroupNorm G) (g : G) :
    extendedLength L g⁻¹ = extendedLength L g := by
  simp [extendedLength, map_inv_eq_map]

theorem extendedLength_mul_le (L : GroupNorm G) (g h : G) :
    extendedLength L (g * h) ≤ extendedLength L g + extendedLength L h :=
  (ENNReal.ofReal_le_ofReal (map_mul_le_add L g h)).trans ENNReal.ofReal_add_le

/-- The actual finite-length-sum row subgroup, before supplying its stronger topology. -/
def finiteLengthRows (L : GroupNorm G) : Subgroup (ℕ → G) where
  carrier := {r | (∑' n : ℕ, extendedLength L (r n)) < ⊤}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change (∑' n : ℕ, extendedLength L (x n * y n)) < ⊤
    apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun n ↦ extendedLength_mul_le L (x n) (y n)))
    rw [ENNReal.tsum_add, ENNReal.add_lt_top]
    exact ⟨hx, hy⟩
  inv_mem' := by
    intro x hx
    change (∑' n : ℕ, extendedLength L ((x n)⁻¹)) < ⊤
    change (∑' n : ℕ, extendedLength L (x n)) < ⊤ at hx
    simpa only [extendedLength_inv] using hx

/-- The source's exact increment orientation, as a homomorphism of abelian row groups. -/
def incrementHom : (ℕ → G) →* (ℕ → G) where
  toFun r n := (r (n + 1))⁻¹ * r n
  map_one' := by funext n; simp
  map_mul' x y := by
    funext n
    change ((x (n + 1) * y (n + 1))⁻¹ * (x n * y n)) =
      ((x (n + 1))⁻¹ * x n) * ((y (n + 1))⁻¹ * y n)
    simp [mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Actual convergence to the group identity, not an assumed c0 topology. -/
def vanishingRows : Subgroup (ℕ → G) where
  carrier := {r | Tendsto r atTop (𝓝 1)}
  one_mem' := tendsto_const_nhds
  mul_mem' := by
    intro x y hx hy
    change Tendsto (fun n ↦ x n * y n) atTop (𝓝 1)
    simpa only [one_mul] using hx.mul hy
  inv_mem' := by
    intro x hx
    change Tendsto (fun n ↦ (x n)⁻¹) atTop (𝓝 1)
    simpa only [inv_one] using hx.inv

/-- The literal vanishing finite-variation row subgroup. -/
def finiteVariationRows (L : GroupNorm G) : Subgroup (ℕ → G) :=
  vanishingRows ⊓ (finiteLengthRows L).comap incrementHom

variable [T2Space G]

variable (s : CofinalSystem) {α : CountableOrdinal}

/-- Root child-row evaluation on the actual stage subgroup. -/
noncomputable def rootEvaluationHom (hα : α.val ≠ 0) :
    s.stageSubgroup (G := G) (α := α) α.val →* (ℕ → G) where
  toFun x := s.rootRow x.val hα
  map_one' := by
    funext n
    exact s.nodeValue_one _
  map_mul' x y := by
    funext n
    apply s.nodeValue_mul_of_mem_stage x.val y.val
      ((s.mem_stageSubgroup x.val α.val).1 x.property)
      ((s.mem_stageSubgroup y.val α.val).1 y.property)
    simpa only [s.level_root] using (s.child_lt (s.root α) hα n).le

/-- The actual ambient S_alpha subgroup, with the source finite-sum carrier. -/
noncomputable def summableSubgroup (L : GroupNorm G) (hα : α.val ≠ 0) :
    Subgroup (s.Ambient α G) :=
  ((finiteLengthRows L).comap (s.rootEvaluationHom hα)).map
    (s.stageSubgroup (G := G) (α := α) α.val).subtype

/-- The actual ambient D_alpha subgroup, with the source vanishing variation carrier. -/
noncomputable def variationSubgroup (L : GroupNorm G) (hα : α.val ≠ 0) :
    Subgroup (s.Ambient α G) :=
  ((finiteVariationRows L).comap (s.rootEvaluationHom hα)).map
    (s.stageSubgroup (G := G) (α := α) α.val).subtype

theorem mem_summableSubgroup (L : GroupNorm G) (hα : α.val ≠ 0) (x : s.Ambient α G) :
    x ∈ s.summableSubgroup L hα ↔ x ∈ s.summableCarrier (extendedLength L) hα := by
  change (∃ y : s.stageSubgroup (G := G) (α := α) α.val,
    s.rootEvaluationHom hα y ∈ finiteLengthRows L ∧ y.val = x) ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(s.mem_stageSubgroup y.val α.val).1 y.property, hy⟩
  · intro hx
    exact ⟨⟨x, (s.mem_stageSubgroup x α.val).2 hx.1⟩, hx.2, rfl⟩

theorem mem_variationSubgroup (L : GroupNorm G) (hα : α.val ≠ 0) (x : s.Ambient α G) :
    x ∈ s.variationSubgroup L hα ↔ x ∈ s.variationCarrier (extendedLength L) hα := by
  change (∃ y : s.stageSubgroup (G := G) (α := α) α.val,
    s.rootEvaluationHom hα y ∈ finiteVariationRows L ∧ y.val = x) ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(s.mem_stageSubgroup y.val α.val).1 y.property, hy.1, hy.2⟩
  · intro hx
    exact ⟨⟨x, (s.mem_stageSubgroup x α.val).2 hx.1⟩, ⟨hx.2.1, hx.2.2⟩, rfl⟩

theorem summableSubgroup_carrier (L : GroupNorm G) (hα : α.val ≠ 0) :
    (s.summableSubgroup L hα : Set (s.Ambient α G)) =
      s.summableCarrier (extendedLength L) hα := by
  ext x
  exact s.mem_summableSubgroup L hα x

theorem variationSubgroup_carrier (L : GroupNorm G) (hα : α.val ≠ 0) :
    (s.variationSubgroup L hα : Set (s.Ambient α G)) =
      s.variationCarrier (extendedLength L) hα := by
  ext x
  exact s.mem_variationSubgroup L hα x

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
