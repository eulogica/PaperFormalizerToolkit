module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalNonnegativeFractionQuotient
public import Papers.DixmierSpectra260926319v2.Certificate.InternalIntegerPairMultiplication

/-!
# Comparing cross products of nonnegative fractions

The strict comparison of two nonnegative fractions is invariant under
replacing either representative. Cancellation for a nonzero natural factor
here means reflection of strict order on the model's own omega.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory

namespace InternalNatural

variable (Z : ZFCModel) {omega zero : Z.1.Carrier}
  (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)

theorem mul_assoc (a b c : InternalNatural Z.1 omega) :
    mul Z hOmega hZero (mul Z hOmega hZero a b) c =
      mul Z hOmega hZero a (mul Z hOmega hZero b c) := by
  symm
  exact mul_eq_of_rep Z hOmega hZero
    (zfcModel_internalNaturalMultiplication_assoc Z hOmega hZero
      (mul_spec Z hOmega hZero a b) (mul_spec Z hOmega hZero b c)
      (mul_spec Z hOmega hZero (mul Z hOmega hZero a b) c))

theorem mul_right_strict_iff (a b d : InternalNatural Z.1 omega) (hd : d.val ≠ zero) :
    Z.1.mem (mul Z hOmega hZero a d).val (mul Z hOmega hZero b d).val ↔
      Z.1.mem a.val b.val :=
  zfcModel_internalNaturalMultiplication_right_strict_iff Z hOmega hZero hd
    (zfcModel_internalNaturalMultiplication_comm Z hOmega hZero
      (mul_spec Z hOmega hZero a d))
    (zfcModel_internalNaturalMultiplication_comm Z hOmega hZero
      (mul_spec Z hOmega hZero b d))

private theorem mul_swap (a b c : InternalNatural Z.1 omega) :
    mul Z hOmega hZero (mul Z hOmega hZero a b) c =
      mul Z hOmega hZero (mul Z hOmega hZero a c) b := by
  rw [mul_assoc Z hOmega hZero a b c, mul_assoc Z hOmega hZero a c b,
    mul_comm Z hOmega hZero b c]

/-- Replacing the numerator and denominator of the left fraction preserves comparison. -/
theorem fraction_cross_mem_congr_left (a b a' b' c d : InternalNatural Z.1 omega)
    (hb : b.val ≠ zero) (hb' : b'.val ≠ zero)
    (hCross : mul Z hOmega hZero a b' = mul Z hOmega hZero a' b) :
    Z.1.mem (mul Z hOmega hZero a d).val (mul Z hOmega hZero c b).val ↔
      Z.1.mem (mul Z hOmega hZero a' d).val (mul Z hOmega hZero c b').val := by
  let product := mul Z hOmega hZero
  have hNumerators : product (product a d) b' = product (product a' d) b := by
    calc
      product (product a d) b' = product (product a b') d := mul_swap Z hOmega hZero a d b'
      _ = product (product a' b) d := congrArg (fun x ↦ product x d) hCross
      _ = product (product a' d) b := mul_swap Z hOmega hZero a' b d
  have hDenominators : product (product c b) b' = product (product c b') b :=
    mul_swap Z hOmega hZero c b b'
  have hOld := mul_right_strict_iff Z hOmega hZero (product a d) (product c b) b' hb'
  have hNew := mul_right_strict_iff Z hOmega hZero (product a' d) (product c b') b hb
  change Z.1.mem (product (product a d) b').val (product (product c b) b').val ↔
    Z.1.mem (product a d).val (product c b).val at hOld
  rw [hNumerators, hDenominators] at hOld
  exact hOld.symm.trans hNew

/-- Replacing the numerator and denominator of the right fraction preserves comparison. -/
theorem fraction_cross_mem_congr_right (a b c d c' d' : InternalNatural Z.1 omega)
    (hd : d.val ≠ zero) (hd' : d'.val ≠ zero)
    (hCross : mul Z hOmega hZero c d' = mul Z hOmega hZero c' d) :
    Z.1.mem (mul Z hOmega hZero a d).val (mul Z hOmega hZero c b).val ↔
      Z.1.mem (mul Z hOmega hZero a d').val (mul Z hOmega hZero c' b).val := by
  let product := mul Z hOmega hZero
  have hLeft : product (product a d) d' = product (product a d') d :=
    mul_swap Z hOmega hZero a d d'
  have hRight : product (product c b) d' = product (product c' b) d := by
    calc
      product (product c b) d' = product (product c d') b := mul_swap Z hOmega hZero c b d'
      _ = product (product c' d) b := congrArg (fun x ↦ product x b) hCross
      _ = product (product c' b) d := mul_swap Z hOmega hZero c' d b
  have hOld := mul_right_strict_iff Z hOmega hZero (product a d) (product c b) d' hd'
  have hNew := mul_right_strict_iff Z hOmega hZero (product a d') (product c' b) d hd
  change Z.1.mem (product (product a d) d').val (product (product c b) d').val ↔
    Z.1.mem (product a d).val (product c b).val at hOld
  rw [hLeft, hRight] at hOld
  exact hOld.symm.trans hNew

/-- Strict cross-product order depends only on the two nonnegative fraction classes. -/
theorem fraction_cross_mem_congr (a b a' b' c d c' d' : InternalNatural Z.1 omega)
    (hb : b.val ≠ zero) (hb' : b'.val ≠ zero) (hd : d.val ≠ zero) (hd' : d'.val ≠ zero)
    (hLeft : mul Z hOmega hZero a b' = mul Z hOmega hZero a' b)
    (hRight : mul Z hOmega hZero c d' = mul Z hOmega hZero c' d) :
    Z.1.mem (mul Z hOmega hZero a d).val (mul Z hOmega hZero c b).val ↔
      Z.1.mem (mul Z hOmega hZero a' d').val (mul Z hOmega hZero c' b').val :=
  (fraction_cross_mem_congr_left Z hOmega hZero a b a' b' c d hb hb' hLeft).trans
    (fraction_cross_mem_congr_right Z hOmega hZero a' b' c d c' d' hd hd' hRight)

end InternalNatural

end Papers.DixmierSpectra260926319v2.Certificate
