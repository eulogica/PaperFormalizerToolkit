module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicCongruence

/-!
# Dyadic bonding maps and quotient images

For each pair of levels `m ≤ n`, the coefficient reduction from level `n` to
level `m` commutes with integer reduction. The resulting inclusion of kernels
induces the canonical coset bonding maps, which agree with coefficient reduction
under the levelwise first isomorphism theorem.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

def sl3DyadicRingBond {m n : ℕ} (h : m ≤ n) :
    ZMod (2 ^ n) →+* ZMod (2 ^ m) :=
  ZMod.castHom (pow_dvd_pow (2 : ℕ) h) (ZMod (2 ^ m))

/-- Coefficient reduction from level `n` to level `m`. -/
def sl3DyadicFactorBond {m n : ℕ} (h : m ≤ n) :
    SL3DyadicFactor n →* SL3DyadicFactor m :=
  Matrix.SpecialLinearGroup.map (sl3DyadicRingBond h)

theorem sl3DyadicFactorBond_reduce {m n : ℕ} (h : m ≤ n) (A : SL3Integer) :
    sl3DyadicFactorBond h (sl3DyadicReduce n A) = sl3DyadicReduce m A := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change sl3DyadicRingBond h (A i j : ZMod (2 ^ n)) = (A i j : ZMod (2 ^ m))
  exact map_intCast (sl3DyadicRingBond h) (A i j)

/-- The dyadic congruence subgroups form a descending filtration. -/
theorem sl3DyadicCongruenceKernel_antitone : Antitone sl3DyadicCongruenceKernel := by
  intro m n h A hA
  change A ∈ (sl3DyadicReduce n).ker at hA
  change A ∈ (sl3DyadicReduce m).ker
  rw [MonoidHom.mem_ker] at hA ⊢
  rw [← sl3DyadicFactorBond_reduce h A, hA, map_one]

instance instSL3DyadicCongruenceKernelNormal (n : ℕ) :
    (sl3DyadicCongruenceKernel n).Normal :=
  sl3DyadicCongruenceKernel_normal n

/-- The actual quotient by the congruence kernel at level `n`. -/
abbrev SL3DyadicQuotient (n : ℕ) := SL3Integer ⧸ sl3DyadicCongruenceKernel n

/-- The coset bonding homomorphism induced by the containment of kernels. -/
def sl3DyadicQuotientBond {m n : ℕ} (h : m ≤ n) :
    SL3DyadicQuotient n →* SL3DyadicQuotient m :=
  QuotientGroup.map (sl3DyadicCongruenceKernel n) (sl3DyadicCongruenceKernel m)
    (MonoidHom.id SL3Integer) <| by
      rw [Subgroup.comap_id]
      exact sl3DyadicCongruenceKernel_antitone h

@[simp]
theorem sl3DyadicQuotientBond_mk {m n : ℕ} (h : m ≤ n) (A : SL3Integer) :
    sl3DyadicQuotientBond h (QuotientGroup.mk' (sl3DyadicCongruenceKernel n) A) =
      QuotientGroup.mk' (sl3DyadicCongruenceKernel m) A :=
  rfl

theorem sl3DyadicQuotientBond_surjective {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (sl3DyadicQuotientBond h) := by
  intro q
  obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective (sl3DyadicCongruenceKernel m) q
  exact ⟨QuotientGroup.mk' (sl3DyadicCongruenceKernel n) A, sl3DyadicQuotientBond_mk h A⟩

/-- The canonical identification of a quotient level with the image of reduction. -/
noncomputable def sl3DyadicQuotientImageEquiv (n : ℕ) :
    SL3DyadicQuotient n ≃* (sl3DyadicReduce n).range :=
  QuotientGroup.quotientKerEquivRange (sl3DyadicReduce n)

@[simp]
theorem sl3DyadicQuotientImageEquiv_mk (n : ℕ) (A : SL3Integer) :
    (sl3DyadicQuotientImageEquiv n (QuotientGroup.mk' (sl3DyadicCongruenceKernel n) A)).val =
      sl3DyadicReduce n A :=
  rfl

theorem finite_sl3DyadicQuotient (n : ℕ) : Finite (SL3DyadicQuotient n) := by
  letI : Finite (SL3DyadicFactor n) := finite_sl3DyadicFactor n
  exact Finite.of_injective (sl3DyadicQuotientImageEquiv n)
    (sl3DyadicQuotientImageEquiv n).injective

/-- The levelwise identifications intertwine the quotient and matrix bonding maps. -/
theorem sl3DyadicQuotientImageEquiv_bond {m n : ℕ} (h : m ≤ n) (q : SL3DyadicQuotient n) :
    (sl3DyadicQuotientImageEquiv m (sl3DyadicQuotientBond h q)).val =
      sl3DyadicFactorBond h (sl3DyadicQuotientImageEquiv n q).val := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective (sl3DyadicCongruenceKernel n) q
  rw [sl3DyadicQuotientBond_mk, sl3DyadicQuotientImageEquiv_mk, sl3DyadicQuotientImageEquiv_mk]
  exact (sl3DyadicFactorBond_reduce h A).symm

end Papers.DixmierSpectra260926319v2.Certificate
