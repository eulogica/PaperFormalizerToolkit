module

public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Logic.Equiv.Nat

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology

variable {I J K : Type*} {G : Type*} [Group G]

/-- Place the original coordinates in specified positions, filling the unused
positions by the identity. -/
noncomputable def padPower (e : I ↪ J) : (I → G) →* (J → G) := by
  classical
  exact
    { toFun := fun x j ↦ if h : j ∈ range e then x (Classical.choose h) else 1
      map_one' := by funext j; split <;> rfl
      map_mul' := fun x y ↦ by
        funext j
        by_cases h : j ∈ range e
        · simp only [dif_pos h, Pi.mul_apply]
        · simp only [dif_neg h, Pi.mul_apply, one_mul] }

@[simp] theorem padPower_at_embedding (e : I ↪ J) (x : I → G) (i : I) :
    padPower e x (e i) = x i := by
  classical
  have h : e i ∈ range e := mem_range_self i
  change (if h : e i ∈ range e then x (Classical.choose h) else 1) = x i
  rw [dif_pos h]
  exact congrArg x (e.injective (Classical.choose_spec h))

variable [TopologicalSpace G]

theorem continuous_padPower (e : I ↪ J) : Continuous (padPower (G := G) e) := by
  classical
  apply continuous_pi
  intro j
  by_cases h : j ∈ range e
  · simpa only [padPower, MonoidHom.coe_mk, OneHom.coe_mk, dif_pos h] using
      (continuous_apply (Classical.choose h) : Continuous fun x : I → G ↦ x (Classical.choose h))
  · change Continuous (fun x : I → G ↦ if h : j ∈ range e then x (Classical.choose h) else 1)
    simpa only [dif_neg h] using (continuous_const : Continuous fun _ : I → G ↦ (1 : G))

theorem isClosedEmbedding_padPower [T2Space G] (e : I ↪ J) :
    IsClosedEmbedding (padPower (G := G) e) := by
  let read : (J → G) → (I → G) := fun y i ↦ y (e i)
  have hRead : Continuous read := continuous_pi fun i ↦ continuous_apply (e i)
  have hInv : Function.LeftInverse read (padPower (G := G) e) := fun x ↦ by
    funext i
    exact padPower_at_embedding e x i
  have hClosed : IsClosed (range (padPower (G := G) e)) := by
    have hRange : range (padPower (G := G) e) = {y | padPower e (read y) = y} := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact congrArg (padPower e) (hInv x)
      · intro hy
        exact ⟨read y, hy⟩
    rw [hRange]
    exact isClosed_eq ((continuous_padPower e).comp hRead) continuous_id
  exact ⟨hInv.isEmbedding hRead (continuous_padPower e), hClosed⟩

/-- Reading a nested power as a product-indexed power. -/
def flattenPower : (I → J → G) ≃* (I × J → G) where
  toEquiv :=
    { toFun := fun x ij ↦ x ij.1 ij.2
      invFun := fun y i j ↦ y (i, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_mul' := fun _ _ ↦ rfl

theorem isClosedEmbedding_flattenPower :
    IsClosedEmbedding (flattenPower (I := I) (J := J) (G := G)) := by
  let e := flattenPower (I := I) (J := J) (G := G)
  let h : (I → J → G) ≃ₜ (I × J → G) :=
    ⟨e.toEquiv, continuous_pi fun ij ↦ (continuous_apply ij.2).comp (continuous_apply ij.1),
      continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j)⟩
  exact h.isClosedEmbedding

/-- The pointwise homomorphism on a power of a closed subgroup has closed image. -/
theorem isClosedEmbedding_piMap {A B : Type*} [Group A] [Group B]
    [TopologicalSpace A] [TopologicalSpace B] {f : A →* B}
    (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (MonoidHom.piMap (fun _ : K ↦ f)) := by
  change IsClosedEmbedding (fun x : K → A ↦ fun k ↦ f (x k))
  exact IsClosedEmbedding.piMap fun _ ↦ hf

end Papers.ComplexityPolishSubgroups20261115
