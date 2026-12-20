module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceBVRows

/-!
# The actual variation norm and uniform-row control

The carrier is exactly the source's vanishing finite-variation row subgroup.
Its stronger metric is induced by the proved inverse tail/increment equivalence,
not the ambient pointwise topology. The norm is proved to be the actual sum of
increment norms. No scalar/vector structure is present.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Set Filter Topology TopologicalSpace
open scoped ENNReal OnePoint BigOperators

variable (G : Type*) [NormedCommGroup G]

/-- A type copy of the literal BV0 subgroup, to keep its stronger metric distinct. -/
def BVRows : Type _ := CofinalSystem.finiteVariationRows (normGroupNorm G)

instance bvRowsCommGroup : CommGroup (BVRows G) := by
  unfold BVRows
  infer_instance

def bvRowVal (r : BVRows G) : ℕ → G := r.1

theorem bvRowVal_injective : Function.Injective (bvRowVal G) := by
  intro r s h
  exact Subtype.ext h

variable [CompleteSpace G]

noncomputable def l1ToBVHom : L1Rows G →* BVRows G where
  toFun f := ⟨l1Tail G f, Set.ext_iff.1 (l1TailHom_range G) _ |>.1 ⟨f, rfl⟩⟩
  map_one' := Subtype.ext (l1TailHom G).map_one
  map_mul' f g := Subtype.ext ((l1TailHom G).map_mul f g)

noncomputable def l1BVEquiv : L1Rows G ≃* BVRows G :=
  MulEquiv.ofBijective (l1ToBVHom G) ⟨
    fun f g h ↦ l1TailHom_injective G (congrArg (bvRowVal G) h),
    fun r ↦ by
      obtain ⟨f, hf⟩ := Set.ext_iff.1 (l1TailHom_range G) r.1 |>.2 r.2
      exact ⟨f, Subtype.ext hf⟩⟩

theorem l1BVEquiv_row (f : L1Rows G) :
    bvRowVal G (l1BVEquiv G f) = l1Tail G f := rfl

theorem l1BVEquiv_symm_increment (r : BVRows G) :
    l1RowHom G ((l1BVEquiv G).symm r) = CofinalSystem.incrementHom (bvRowVal G r) := by
  rw [← l1Tail_increment G ((l1BVEquiv G).symm r)]
  have h := congrArg (bvRowVal G) ((l1BVEquiv G).apply_symm_apply r)
  rw [l1BVEquiv_row] at h
  rw [h]

/-- The actual variation norm; its inverse-coordinate map is an isometry by construction. -/
noncomputable instance bvRowsNormedCommGroup : NormedCommGroup (BVRows G) :=
  NormedCommGroup.induced _ (L1Rows G) (l1BVEquiv G).symm.toMonoidHom
    (l1BVEquiv G).symm.injective

noncomputable def bvL1IsometryEquiv : BVRows G ≃ᵢ L1Rows G where
  toEquiv := (l1BVEquiv G).symm.toEquiv
  isometry_toFun := fun _ _ ↦ rfl

theorem bv_norm_eq_variation (r : BVRows G) :
    ‖r‖ = ∑' n : ℕ, ‖CofinalSystem.incrementHom (bvRowVal G r) n‖ := by
  change ‖(l1BVEquiv G).symm r‖ = _
  rw [l1_norm_eq_tsum, l1BVEquiv_symm_increment]

instance bvRowsComplete : CompleteSpace (BVRows G) :=
  ((bvL1IsometryEquiv G).isometry_toFun.isUniformInducing.completeSpace_congr
    (bvL1IsometryEquiv G).surjective).2 inferInstance

instance bvRowsPolish [SeparableSpace G] : PolishSpace (BVRows G) :=
  (bvL1IsometryEquiv G).toHomeomorph.isClosedEmbedding.polishSpace

theorem bvRows_leftIsometric : IsIsometricSMul (BVRows G) (BVRows G) := inferInstance

omit [CompleteSpace G] in
theorem l1Tail_norm_le (f : L1Rows G) (n : ℕ) : ‖l1Tail G f n‖ ≤ ‖f‖ := by
  have hs : Summable (fun k : ℕ ↦ ‖Multiplicative.toAdd f k‖) := l1_norm_summable G f
  have heq := hs.sum_add_tsum_nat_add n
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range n, ‖Multiplicative.toAdd f k‖ :=
    Finset.sum_nonneg fun k _ ↦ norm_nonneg _
  change ‖(∑' k : ℕ, Multiplicative.toAdd f (k + n) : Additive G)‖ ≤ ‖f‖
  calc
    ‖(∑' k : ℕ, Multiplicative.toAdd f (k + n) : Additive G)‖ ≤
        ∑' k : ℕ, ‖Multiplicative.toAdd f (k + n)‖ :=
      norm_tsum_le_tsum_norm ((summable_nat_add_iff n).2 hs)
    _ ≤ ∑' k : ℕ, ‖Multiplicative.toAdd f k‖ := by
      calc
        _ ≤ (∑ k ∈ Finset.range n, ‖Multiplicative.toAdd f k‖) +
            ∑' k : ℕ, ‖Multiplicative.toAdd f (k + n)‖ := le_add_of_nonneg_left hnonneg
        _ = _ := heq
    _ = ‖f‖ := (l1_norm_eq_tsum G f).symm

theorem l1Tail_lipschitz_eval (n : ℕ) : LipschitzWith 1 (fun f : L1Rows G ↦ l1Tail G f n) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one, one_mul, dist_eq_norm_inv_mul]
  have h := l1Tail_norm_le G (f⁻¹ * g) n
  change ‖l1TailHom G (f⁻¹ * g) n‖ ≤ _ at h
  simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply] at h
  change ‖(l1Tail G f n)⁻¹ * l1Tail G g n‖ ≤ ‖f⁻¹ * g‖ at h
  exact h

noncomputable def l1TailConvergentRow (f : L1Rows G) : C(OnePoint ℕ, G) :=
  OnePoint.continuousMapMkNat (l1Tail G f) 1 (l1Tail_tendsto_one G f)

theorem l1TailConvergentRow_lipschitz : LipschitzWith 1 (l1TailConvergentRow G) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one, one_mul]
  apply ContinuousMap.dist_le_iff_of_nonempty.2
  intro a
  refine OnePoint.rec ?_ (fun n ↦ ?_) a
  · change dist (1 : G) 1 ≤ dist f g
    simpa only [dist_self] using (dist_nonneg : 0 ≤ dist f g)
  · exact (l1Tail_lipschitz_eval G n).dist_le_mul f g |>.trans_eq (one_mul _)

noncomputable def bvToConvergentRow (r : BVRows G) : C(OnePoint ℕ, G) :=
  l1TailConvergentRow G ((l1BVEquiv G).symm r)

theorem bvToConvergentRow_lipschitz : LipschitzWith 1 (bvToConvergentRow G) := by
  change LipschitzWith 1 (l1TailConvergentRow G ∘ (bvL1IsometryEquiv G).toFun)
  simpa only [mul_one] using (l1TailConvergentRow_lipschitz G).comp
    (bvL1IsometryEquiv G).isometry_toFun.lipschitz

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
