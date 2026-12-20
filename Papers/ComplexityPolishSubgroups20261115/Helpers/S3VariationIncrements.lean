module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.S3ProductLength
public import Papers.ComplexityPolishSubgroups20261115.Helpers.S3VariationBlocks

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.S3VariationExample

open Filter Topology

noncomputable section

def aAt (i : ℕ) : G := Pi.mulSingle i a
def bAt (i : ℕ) : G := Pi.mulSingle i b

@[simp] theorem aAt_inv (i : ℕ) : (aAt i)⁻¹ = aAt i := by
  rw [aAt, ← Pi.mulSingle_inv, a_inv]

@[simp] theorem length_aAt (i : ℕ) : length (aAt i) = epsilon i :=
  (length_mulSingle i a).trans (ell_a i)

@[simp] theorem length_bAt (i : ℕ) : length (bAt i) = delta i :=
  (length_mulSingle i b).trans (ell_b i)

theorem length_conjAt_lower (i : ℕ) : delta i ≤ length ((bAt i)⁻¹ * aAt i * bAt i) := by
  rw [aAt, bAt, ← Pi.mulSingle_inv, ← Pi.mulSingle_mul, ← Pi.mulSingle_mul, length_mulSingle]
  exact delta_le_ell_conjugate i

def xLocal (i k : ℕ) : G :=
  if 0 < k ∧ k < width i ∧ k % 2 = 0 then aAt i else 1

def yLocal (i k : ℕ) : G :=
  if 0 < k ∧ k < width i then bAt i else 1

def localState (i k : ℕ) : G × G := (xLocal i k, yLocal i k)

@[simp] theorem localState_zero (i : ℕ) : localState i 0 = (1, 1) := by
  simp [localState, xLocal, yLocal]

@[simp] theorem localState_end (i : ℕ) : localState i (width i) = (1, 1) := by
  simp [localState, xLocal, yLocal]

noncomputable def state (n : ℕ) : G × G := localState (locate n).1 (locate n).2.val

noncomputable def xSeq (n : ℕ) : G := (state n).1
noncomputable def ySeq (n : ℕ) : G := (state n).2

theorem state_encode (i : ℕ) (k : Fin (width i)) : state (encode ⟨i, k⟩) = localState i k.val := by
  exact congrArg (fun s : Step ↦ localState s.1 s.2.val) (locate_encode ⟨i, k⟩)

theorem state_next (i : ℕ) (k : Fin (width i)) :
    state (encode ⟨i, k⟩ + 1) = localState i (k.val + 1) := by
  by_cases hk : k.val + 1 < width i
  · exact congrArg (fun s : Step ↦ localState s.1 s.2.val) (locate_encode_succ_inside i k hk)
  · have hLast : k.val + 1 = width i := by have h := k.isLt; omega
    rw [hLast, localState_end]
    exact (congrArg (fun s : Step ↦ localState s.1 s.2.val)
      (locate_encode_succ_boundary i k hLast)).trans (localState_zero (i + 1))

@[simp] theorem xLocal_zero (i : ℕ) : xLocal i 0 = 1 := by simp [xLocal]
@[simp] theorem xLocal_one (i : ℕ) : xLocal i 1 = 1 := by simp [xLocal]
@[simp] theorem xLocal_end (i : ℕ) : xLocal i (width i) = 1 := by simp [xLocal]
@[simp] theorem xLocal_last (i : ℕ) : xLocal i (transitions i + 1) = 1 := by
  have hp := transitions_mod_two i
  have hOdd : (transitions i + 1) % 2 ≠ 0 := by omega
  simp [xLocal, hOdd]

@[simp] theorem yLocal_zero (i : ℕ) : yLocal i 0 = 1 := by simp [yLocal]
@[simp] theorem yLocal_end (i : ℕ) : yLocal i (width i) = 1 := by simp [yLocal]
theorem yLocal_inside (i k : ℕ) (h0 : 0 < k) (hw : k < width i) : yLocal i k = bAt i := by
  simp [yLocal, h0, hw]

theorem xLocal_internal_increment (i k : ℕ) (h0 : 0 < k) (hw : k + 1 < width i) :
    (xLocal i k)⁻¹ * xLocal i (k + 1) = aAt i := by
  have hUpper : k < width i := by omega
  have hPos : 0 < k + 1 := by omega
  by_cases he : k % 2 = 0
  · have ho : (k + 1) % 2 ≠ 0 := by omega
    simp [xLocal, h0, hw, hUpper, hPos, he, ho]
  · have ho : (k + 1) % 2 = 0 := by omega
    simp [xLocal, h0, hw, hUpper, hPos, he, ho]

/-- The sum of these lengths is the total variation, with the symmetric length
also making the opposite increment orientation equivalent. -/
def variationTerm (u : ℕ → G) (n : ℕ) : ℝ := length ((u n)⁻¹ * u (n + 1))

theorem variationTerm_rev (u : ℕ → G) (n : ℕ) :
    length ((u (n + 1))⁻¹ * u n) = variationTerm u n := by
  unfold variationTerm
  conv_lhs => rw [← length_inv, mul_inv_rev, inv_inv]

theorem x_variationTerm_encode (i : ℕ) (k : Fin (width i)) :
    variationTerm xSeq (encode ⟨i, k⟩) =
      if k.val = 0 ∨ k.val + 1 = width i then 0 else epsilon i := by
  rw [variationTerm, xSeq, xSeq, state_encode, state_next]
  change length ((xLocal i k.val)⁻¹ * xLocal i (k.val + 1)) = _
  by_cases h0 : k.val = 0
  · simp [h0]
  · by_cases hEnd : k.val + 1 = width i
    · have he : k.val = transitions i + 1 := by unfold width at hEnd; omega
      rw [if_pos (Or.inr hEnd), hEnd, xLocal_end, he, xLocal_last, inv_one, one_mul, length_one]
    · have hw : k.val + 1 < width i := by have h := k.isLt; omega
      rw [xLocal_internal_increment i k.val (Nat.pos_of_ne_zero h0) hw, length_aAt,
        if_neg (not_or.mpr ⟨h0, hEnd⟩)]

theorem y_variationTerm_encode (i : ℕ) (k : Fin (width i)) :
    variationTerm ySeq (encode ⟨i, k⟩) =
      if k.val = 0 ∨ k.val + 1 = width i then delta i else 0 := by
  rw [variationTerm, ySeq, ySeq, state_encode, state_next]
  change length ((yLocal i k.val)⁻¹ * yLocal i (k.val + 1)) = _
  by_cases h0 : k.val = 0
  · have hw : 1 < width i := by have h := transitions_pos i; unfold width; omega
    rw [h0, yLocal_zero, zero_add, yLocal_inside i 1 (by decide) hw, inv_one, one_mul, length_bAt]
    simp
  · by_cases hEnd : k.val + 1 = width i
    · rw [hEnd, yLocal_inside i k.val (Nat.pos_of_ne_zero h0) k.isLt, yLocal_end, mul_one,
        length_inv, length_bAt]
      simp
    · have hw : k.val + 1 < width i := by have h := k.isLt; omega
      rw [yLocal_inside i k.val (Nat.pos_of_ne_zero h0) k.isLt,
        yLocal_inside i (k.val + 1) (by omega) hw, inv_mul_cancel, length_one,
        if_neg (not_or.mpr ⟨h0, hEnd⟩)]

/-- At each internal transition the actual product increment is the conjugate supported
in the same coordinate. Its lower bound is the expensive generator's cost. -/
theorem product_variationTerm_internal (i : ℕ) (k : Fin (width i))
    (h0 : 0 < k.val) (hw : k.val + 1 < width i) :
    delta i ≤ variationTerm (xSeq * ySeq) (encode ⟨i, k⟩) := by
  change delta i ≤ length (((xSeq (encode ⟨i, k⟩)) * ySeq (encode ⟨i, k⟩))⁻¹ *
    ((xSeq (encode ⟨i, k⟩ + 1)) * ySeq (encode ⟨i, k⟩ + 1)))
  rw [xSeq, ySeq, xSeq, ySeq, state_encode, state_next]
  change delta i ≤ length ((xLocal i k.val * yLocal i k.val)⁻¹ *
    (xLocal i (k.val + 1) * yLocal i (k.val + 1)))
  rw [yLocal_inside i k.val h0 k.isLt, yLocal_inside i (k.val + 1) (by omega) hw]
  have he : (xLocal i k.val * bAt i)⁻¹ * (xLocal i (k.val + 1) * bAt i) =
      (bAt i)⁻¹ * (xLocal i k.val)⁻¹ * xLocal i (k.val + 1) * bAt i := by
    simp only [mul_inv_rev, mul_assoc]
  rw [he, show (bAt i)⁻¹ * (xLocal i k.val)⁻¹ * xLocal i (k.val + 1) =
      (bAt i)⁻¹ * ((xLocal i k.val)⁻¹ * xLocal i (k.val + 1)) from mul_assoc ..,
    xLocal_internal_increment i k.val h0 hw]
  exact length_conjAt_lower i

theorem xSeq_tendsto : Tendsto xSeq atTop (𝓝 1) := by
  apply tendsto_pi_nhds.mpr
  intro i
  refine (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : S3)) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_ge_atTop (start (i + 1))] with k hk
  have hi := lt_locate_after_end i k hk
  change 1 = xLocal (locate k).1 (locate k).2.val i
  unfold xLocal
  split_ifs
  · simp [aAt, hi.ne]
  · rfl

theorem ySeq_tendsto : Tendsto ySeq atTop (𝓝 1) := by
  apply tendsto_pi_nhds.mpr
  intro i
  refine (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : S3)) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_ge_atTop (start (i + 1))] with k hk
  have hi := lt_locate_after_end i k hk
  change 1 = yLocal (locate k).1 (locate k).2.val i
  unfold yLocal
  split_ifs
  · simp [bAt, hi.ne]
  · rfl

end

end Papers.ComplexityPolishSubgroups20261115.S3VariationExample
