module

public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicBonding
public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicProductClosure

/-!
# The actual dyadic inverse limit

The product closure consists of the coherent families of matrix reductions.
Taking the canonical quotient-to-image equivalence at each coordinate
identifies it with the inverse limit of the actual congruence quotients.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter Set TopologicalSpace
open scoped Topology

local instance (n : ℕ) : TopologicalSpace (SL3DyadicFactor n) := ⊥
local instance (n : ℕ) : DiscreteTopology (SL3DyadicFactor n) :=
  discreteTopology_bot (SL3DyadicFactor n)

theorem mem_sl3DyadicProductClosure_iff (x : ∀ n, SL3DyadicFactor n) :
    x ∈ sl3DyadicProductClosure ↔
      (∀ n, x n ∈ (sl3DyadicReduce n).range) ∧
        ∀ (m n : ℕ) (h : m ≤ n), sl3DyadicFactorBond h (x n) = x m := by
  change x ∈ closure (Set.range sl3DyadicDiagonal) ↔ _
  constructor
  · intro hx
    constructor
    · intro n
      have hc : IsClosed {y : ∀ k, SL3DyadicFactor k | y n ∈ (sl3DyadicReduce n).range} :=
        (isClosed_discrete (↑(sl3DyadicReduce n).range : Set (SL3DyadicFactor n))).preimage
          (continuous_apply n)
      exact closure_minimal (by rintro _ ⟨A, rfl⟩; exact ⟨A, rfl⟩) hc hx
    · intro m n h
      have hc : IsClosed {y : ∀ k, SL3DyadicFactor k | sl3DyadicFactorBond h (y n) = y m} :=
        isClosed_eq
          (continuous_of_discreteTopology.comp (continuous_apply n)) (continuous_apply m)
      exact closure_minimal (by rintro _ ⟨A, rfl⟩; exact sl3DyadicFactorBond_reduce h A) hc hx
  · rintro ⟨hLevel, hBond⟩
    apply mem_closure_iff_nhds.mpr
    intro s hs
    rw [nhds_pi, Filter.mem_pi'] at hs
    obtain ⟨I, t, ht, hSub⟩ := hs
    let N := I.sup id
    obtain ⟨A, hA⟩ := hLevel N
    refine ⟨sl3DyadicDiagonal A, hSub ?_, ⟨A, rfl⟩⟩
    intro m hm
    have hmN : m ≤ N := Finset.le_sup (f := id) hm
    have hEntry : sl3DyadicReduce m A = x m := by
      rw [← sl3DyadicFactorBond_reduce hmN A, hA, hBond m N hmN]
    change sl3DyadicReduce m A ∈ t m
    exact hEntry.symm ▸ mem_of_mem_nhds (ht m)

/-- The subgroup of the product of the paper's congruence quotients
consisting of the compatible coset families. -/
def sl3DyadicQuotientLimit : Subgroup (∀ n, SL3DyadicQuotient n) where
  carrier := {q | ∀ (m n : ℕ) (h : m ≤ n), sl3DyadicQuotientBond h (q n) = q m}
  one_mem' := fun m n h => (sl3DyadicQuotientBond h).map_one
  mul_mem' := by
    intro a b ha hb m n h
    change sl3DyadicQuotientBond h (a n * b n) = a m * b m
    rw [map_mul, ha m n h, hb m n h]
  inv_mem' := by
    intro a ha m n h
    change sl3DyadicQuotientBond h (a n)⁻¹ = (a m)⁻¹
    rw [map_inv, ha m n h]

/-- The canonical tuple of congruence cosets. -/
def sl3DyadicQuotientLimitMap : SL3Integer →* ↥sl3DyadicQuotientLimit where
  toFun A := ⟨fun n => QuotientGroup.mk' (sl3DyadicCongruenceKernel n) A,
    fun _ _ h => sl3DyadicQuotientBond_mk h A⟩
  map_one' := Subtype.ext (funext fun n => (QuotientGroup.mk' (sl3DyadicCongruenceKernel n)).map_one)
  map_mul' A B :=
    Subtype.ext (funext fun n => (QuotientGroup.mk' (sl3DyadicCongruenceKernel n)).map_mul A B)

/-- The group isomorphism from the product closure to the actual inverse limit. -/
noncomputable def sl3DyadicCompletionQuotientLimitEquiv :
    SL3DyadicCompletion ≃* ↥sl3DyadicQuotientLimit where
  toFun x :=
    let hx := (mem_sl3DyadicProductClosure_iff x.val).mp x.property
    let q n := (sl3DyadicQuotientImageEquiv n).symm ⟨x.val n, hx.1 n⟩
    ⟨q, by
      intro m n h
      apply (sl3DyadicQuotientImageEquiv m).injective
      apply Subtype.ext
      rw [sl3DyadicQuotientImageEquiv_bond]
      simpa only [q, MulEquiv.apply_symm_apply] using hx.2 m n h⟩
  invFun q :=
    let x n := (sl3DyadicQuotientImageEquiv n (q.val n)).val
    ⟨x, (mem_sl3DyadicProductClosure_iff x).mpr ⟨
      fun n => (sl3DyadicQuotientImageEquiv n (q.val n)).property,
      fun m n h => (sl3DyadicQuotientImageEquiv_bond h (q.val n)).symm.trans
        (congrArg (fun z => (sl3DyadicQuotientImageEquiv m z).val) (q.property m n h))⟩⟩
  left_inv x := by
    apply Subtype.ext
    funext n
    change ((sl3DyadicQuotientImageEquiv n) ((sl3DyadicQuotientImageEquiv n).symm
      ⟨x.val n, _⟩)).val = x.val n
    rw [MulEquiv.apply_symm_apply]
  right_inv q := by
    apply Subtype.ext
    funext n
    change (sl3DyadicQuotientImageEquiv n).symm
      ⟨(sl3DyadicQuotientImageEquiv n (q.val n)).val, _⟩ = q.val n
    exact (sl3DyadicQuotientImageEquiv n).symm_apply_apply (q.val n)
  map_mul' x y := by
    apply Subtype.ext
    funext n
    let a : (sl3DyadicReduce n).range := ⟨x.val n,
      ((mem_sl3DyadicProductClosure_iff x.val).mp x.property).1 n⟩
    let b : (sl3DyadicReduce n).range := ⟨y.val n,
      ((mem_sl3DyadicProductClosure_iff y.val).mp y.property).1 n⟩
    change (sl3DyadicQuotientImageEquiv n).symm (a * b) =
      (sl3DyadicQuotientImageEquiv n).symm a * (sl3DyadicQuotientImageEquiv n).symm b
    exact (sl3DyadicQuotientImageEquiv n).symm.map_mul a b

/-- The isomorphism identifies the dense canonical homomorphisms. -/
theorem sl3DyadicCompletionQuotientLimitEquiv_map (A : SL3Integer) :
    sl3DyadicCompletionQuotientLimitEquiv (sl3DyadicCompletionMap A) =
      sl3DyadicQuotientLimitMap A := by
  apply Subtype.ext
  funext n
  apply (sl3DyadicQuotientImageEquiv n).injective
  apply Subtype.ext
  let x := sl3DyadicCompletionMap A
  let coord : (sl3DyadicReduce n).range := ⟨x.val n,
    ((mem_sl3DyadicProductClosure_iff x.val).mp x.property).1 n⟩
  change ((sl3DyadicQuotientImageEquiv n) ((sl3DyadicQuotientImageEquiv n).symm coord)).val =
    (sl3DyadicQuotientImageEquiv n (QuotientGroup.mk' (sl3DyadicCongruenceKernel n) A)).val
  exact (congrArg Subtype.val ((sl3DyadicQuotientImageEquiv n).apply_symm_apply coord)).trans
    (sl3DyadicQuotientImageEquiv_mk n A).symm

end Papers.DixmierSpectra260926319v2.Certificate
