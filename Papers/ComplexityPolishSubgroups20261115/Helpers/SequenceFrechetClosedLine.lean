module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountablePowerClosedEmbedding
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Set Topology

variable {I J Z : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]

/-- The identity padding map on a group power is zero padding on the
corresponding real vector space. -/
noncomputable def linearPadPower (e : I ↪ J) : (I → Z) →L[ℝ] (J → Z) := by
  classical
  exact
    { toFun := padPower (G := Multiplicative Z) e
      map_add' := (padPower (G := Multiplicative Z) e).map_mul
      map_smul' := by
        intro t x
        funext j
        change (if h : j ∈ range e then t • x (Classical.choose h) else 0) =
          t • (if h : j ∈ range e then x (Classical.choose h) else 0)
        split_ifs <;> simp
      cont := continuous_padPower (G := Multiplicative Z) e }

theorem isClosedEmbedding_linearPadPower [T2Space Z] (e : I ↪ J) :
    IsClosedEmbedding (linearPadPower (Z := Z) e) := by
  let : T2Space (Multiplicative Z) := inferInstanceAs (T2Space Z)
  exact isClosedEmbedding_padPower (G := Multiplicative Z) e

variable [ContinuousSMul ℝ Z]

/-- The manuscript's map `(tᵢ) ↦ (tᵢ • z)` into a power of a real space. -/
def linePowerLinear (z : Z) : (I → ℝ) →L[ℝ] (I → Z) where
  toFun x i := x i • z
  map_add' x y := funext fun i ↦ add_smul (x i) (y i) z
  map_smul' t x := funext fun i ↦ mul_smul t (x i) z
  cont := continuous_pi fun i ↦ (continuous_apply i).smul continuous_const

theorem range_linePowerLinear (z : Z) :
    Set.range (linePowerLinear (I := I) z) = Set.pi Set.univ fun _ : I ↦
      (Submodule.span ℝ {z} : Set Z) := by
  change Set.range (Pi.map fun _ : I ↦ fun t : ℝ ↦ t • z) = _
  rw [Set.range_piMap]
  congr 1
  funext i
  exact Set.ext fun t ↦ Submodule.mem_span_singleton.symm

theorem isClosedEmbedding_linePowerLinear [IsTopologicalAddGroup Z] [T2Space Z] {z : Z} (hz : z ≠ 0) :
    IsClosedEmbedding (linePowerLinear (I := I) z) :=
  Topology.IsClosedEmbedding.piMap fun _ : I ↦ isClosedEmbedding_smul_left hz

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
