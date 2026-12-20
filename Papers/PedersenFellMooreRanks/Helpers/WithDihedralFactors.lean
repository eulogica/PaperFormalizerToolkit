module
public import Papers.PedersenFellMooreRanks.Helpers.GroupProductRankTails
public import Papers.PedersenFellMooreRanks.Helpers.ProductFellRank
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedralRanks
public import Papers.PedersenFellMooreRanks.Helpers.FiniteRealizationProducts

/-! # Actual iterated dihedral factors and their ranks
The recursive direct product is explicitly continuously group-isomorphic to `G × D∞^(Fin n)`,
including `n = 0`. Its rank formulas use the actual product dual and weight definitions.
-/

@[expose] public section
noncomputable section

namespace Papers.PedersenFellMooreRanks
open Ordinal

/-- Starting with [a space G](hyp:G), [the family of iterated dihedral products](goal)
is [G when no factors are added](step:1), and [the preceding product times one infinite
dihedral group when one more factor is added](step:2). -/
def WithDihedralFactors (G : Type) : ℕ → Type
  | 0 => G
  | n + 1 => WithDihedralFactors G n × infiniteDihedralGroup

/-- For [a group G](hyp:G) and [a number n of added factors](hyp:n),
[the group structure on the product of G with n infinite dihedral factors](goal)
uses the original group operation and componentwise multiplication. -/
noncomputable instance withDihedralFactorsGroup (G : Type) [Group G] (n : ℕ) :
    Group (WithDihedralFactors G n) := by
  induction n with
  | zero => exact inferInstanceAs (Group G)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Group (WithDihedralFactors G n × infiniteDihedralGroup))

/-- For [a topological space G](hyp:G) and [a number n of added factors](hyp:n),
[the topology on the product of G with n infinite dihedral factors](goal) is the
iterated product topology. -/
noncomputable instance withDihedralFactorsTopology (G : Type) [TopologicalSpace G] (n : ℕ) :
    TopologicalSpace (WithDihedralFactors G n) := by
  induction n with
  | zero => exact inferInstanceAs (TopologicalSpace G)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (TopologicalSpace (WithDihedralFactors G n × infiniteDihedralGroup))

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

/-- For [a topological group G](hyp:G) and [a number n of added factors](hyp:n),
[the product with n infinite dihedral factors has continuous multiplication and
inversion](goal). -/
noncomputable instance withDihedralFactorsIsTopological (n : ℕ) :
    IsTopologicalGroup (WithDihedralFactors G n) := by
  induction n with
  | zero => exact inferInstanceAs (IsTopologicalGroup G)
  | succ n ih =>
    let := ih
    exact inferInstanceAs (IsTopologicalGroup (WithDihedralFactors G n × infiniteDihedralGroup))

/-- For [a locally compact topological space G](hyp:G) and [a number n of added
factors](hyp:n), [the product with n infinite dihedral factors is locally compact](goal). -/
noncomputable instance withDihedralFactorsLocallyCompact (n : ℕ) :
    LocallyCompactSpace (WithDihedralFactors G n) := by
  induction n with
  | zero => exact inferInstanceAs (LocallyCompactSpace G)
  | succ n ih =>
    let := ih
    exact inferInstanceAs (LocallyCompactSpace (WithDihedralFactors G n × infiniteDihedralGroup))

/-- For [a Hausdorff space G](hyp:G) and [a number n of added factors](hyp:n),
[the product with n infinite dihedral factors is Hausdorff](goal). -/
noncomputable instance withDihedralFactorsHausdorff (n : ℕ) :
    T2Space (WithDihedralFactors G n) := by
  induction n with
  | zero => exact inferInstanceAs (T2Space G)
  | succ n ih =>
    let := ih
    exact inferInstanceAs (T2Space (WithDihedralFactors G n × infiniteDihedralGroup))

/-- For [a space G with a countable basis](hyp:G) and [a number n of added
factors](hyp:n), [the product with n infinite dihedral factors also has a countable
basis](goal). -/
noncomputable instance withDihedralFactorsSecondCountable (n : ℕ) :
    SecondCountableTopology (WithDihedralFactors G n) := by
  induction n with
  | zero => exact inferInstanceAs (SecondCountableTopology G)
  | succ n ih =>
    let := ih
    exact inferInstanceAs
      (SecondCountableTopology (WithDihedralFactors G n × infiniteDihedralGroup))

/-- If [every irreducible unitary representation of G is finite-dimensional](hyp:hG),
[the same is true of the product of G with any finite number n of infinite dihedral
factors](goal). -/
lemma withDihedralFactors_moore (hG : IsMooreGroup G) (n : ℕ) :
    IsMooreGroup (WithDihedralFactors G n) := by
  induction n with
  | zero => exact hG
  | succ n ih =>
    exact productMoore_of_groupHypotheses (WithDihedralFactors G n) infiniteDihedralGroup
      ⟨⟨inferInstance, ih⟩, ⟨inferInstance, infiniteDihedral_isMoore⟩⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] in
-- keep: Preserve withDihedralFactors_realizationProduct as an independent law or endpoint of the draft's concrete WithDihedralFactors model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- If [G is continuously group-isomorphic to a finite product of realization
factors](hyp:hG), [adding any finite number n of infinite dihedral factors again gives
a group continuously group-isomorphic to a finite product of realization factors](goal). -/
lemma withDihedralFactors_realizationProduct (hG : IsFiniteRealizationProduct G) (n : ℕ) :
    IsFiniteRealizationProduct (WithDihedralFactors G n) := by
  induction n with
  | zero => exact hG
  | succ n ih => exact ih.prod infiniteDihedral_isFiniteRealizationProduct

/-- If [every irreducible unitary representation of G is finite-dimensional](hyp:hG),
[the group algebra of its product with n infinite dihedral factors is separable
and of Type I](goal). -/
lemma withDihedralFactorsRankDomain (hG : IsMooreGroup G) (n : ℕ) :
    Assumptions.pin_26 (GroupAlgebra (WithDihedralFactors G n)) :=
  groupPin26_of_moore (WithDihedralFactors G n) inferInstance (withDihedralFactors_moore G hG n)

/-- If [every irreducible unitary representation of G is finite-dimensional](hyp:hG)
and [its group algebra is separable and of Type I](hyp:hA), [adding n infinite
dihedral factors leaves its Fell rank unchanged](goal). -/
lemma withDihedralFactors_fellRank (hG : IsMooreGroup G)
    (hA : Assumptions.pin_26 (GroupAlgebra G)) (n : ℕ) :
    groupFellRank (WithDihedralFactors G n) (withDihedralFactorsRankDomain G hG n) =
      groupFellRank G hA := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hGL : Assumptions.product_f_groups (WithDihedralFactors G n) infiniteDihedralGroup :=
      ⟨⟨inferInstance, withDihedralFactors_moore G hG n⟩,
        ⟨inferInstance, infiniteDihedral_isMoore⟩⟩
    exact ((fellRank_product (WithDihedralFactors G n) infiniteDihedralGroup hGL).2
      dihedral_fellRank).trans ih

/-- If [every irreducible unitary representation of G is finite-dimensional](hyp:hG),
[k is positive](hyp:hk), and [the Pedersen rank of G is omega times m plus k](hyp:hP),
[adding n infinite dihedral factors gives Pedersen rank omega times (m + n) plus k](goal). -/
lemma withDihedralFactors_pedersenRank (hG : IsMooreGroup G)
    (m k : ℕ) (hk : 0 < k)
    (hP : groupPedersenRank G = omega0 * (m : Ordinal.{1}) + (k : Ordinal.{1}))
    (n : ℕ) : groupPedersenRank (WithDihedralFactors G n) =
      omega0 * ((m + n : ℕ) : Ordinal.{1}) + (k : Ordinal.{1}) := by
  induction n with
  | zero =>
    have hz : groupPedersenRank (WithDihedralFactors G 0) = groupPedersenRank G := rfl
    exact hz.trans (by simpa only [Nat.add_zero] using hP)
  | succ n ih =>
    have hGL : Assumptions.product_p_groups (WithDihedralFactors G n) infiniteDihedralGroup :=
      ⟨⟨inferInstance, withDihedralFactors_moore G hG n⟩,
        ⟨inferInstance, infiniteDihedral_isMoore⟩⟩
    have he : groupPedersenRank (WithDihedralFactors G (n + 1)) =
        groupPedersenRank (WithDihedralFactors G n × infiniteDihedralGroup) := rfl
    apply he.trans
    simpa only [Nat.mul_one, Nat.add_succ, Nat.add_zero] using
      groupPedersenRank_product_finite_tails (WithDihedralFactors G n) infiniteDihedralGroup
        hGL (m + n) 1 k 1 hk Nat.one_pos ih
        (by simpa only [Nat.cast_one, mul_one] using dihedral_pedersenRank)

end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
/-- For [a group G with a topology](hyp:G), [a group H with a topology](hyp:H), and
[a number n of existing H coordinates](hyp:n), [a continuous group isomorphism identifies
the product of G, n copies of H, and one further H with G times n + 1 copies of H](goal),
placing the extra H coordinate first. -/
noncomputable def realizationProductPiFinSuccEquiv (G H : Type) [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] (n : ℕ) :
    ((G × (Fin n → H)) × H) ≃ₜ* (G × (Fin (n + 1) → H)) where
  toFun z := (z.1.1, Fin.cons z.2 z.1.2)
  invFun z := ((z.1, Fin.tail z.2), z.2 0)
  left_inv _ := rfl
  right_inv z := by
    apply Prod.ext
    · rfl
    · funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
  map_mul' z t := by
    apply Prod.ext
    · rfl
    · funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
  continuous_toFun := by
    change Continuous (fun z : (G × (Fin n → H)) × H ↦
      (z.1.1, (Fin.cons z.2 z.1.2 : Fin (n + 1) → H)))
    exact continuous_fst.fst.prodMk (continuous_pi fun i ↦
      Fin.cases continuous_snd (fun j ↦ (continuous_apply j).comp continuous_fst.snd) i)
  continuous_invFun := by
    exact (continuous_fst.prodMk (continuous_pi fun i ↦
      (continuous_apply i.succ).comp continuous_snd)).prodMk
      ((continuous_apply 0).comp continuous_snd)

/-- For [a group G with a topology](hyp:G) and [a group H with a topology](hyp:H),
[the continuous group isomorphism from G to G times the product of zero copies of H](goal)
adjoins the unique empty tuple. -/
noncomputable def realizationEmptyPiEquiv (G H : Type) [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] : G ≃ₜ* (G × (Fin 0 → H)) where
  toFun g := (g, fun i ↦ Fin.elim0 i)
  invFun z := z.1
  left_inv _ := rfl
  right_inv z := by
    apply Prod.ext
    · rfl
    · funext i
      exact Fin.elim0 i
  map_mul' z t := by
    apply Prod.ext
    · rfl
    · funext i
      exact Fin.elim0 i
  continuous_toFun := continuous_id.prodMk (continuous_pi fun i ↦ Fin.elim0 i)
  continuous_invFun := continuous_fst

-- keep: Preserve withDihedralFactorsEquiv as an independent law or endpoint of the draft's concrete WithDihedralFactors model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- For [a group G with a topology](hyp:G) and [a number n of dihedral factors](hyp:n),
[a continuous group isomorphism identifies the recursively formed product with G times
the product of n copies of the infinite dihedral group](goal). -/
noncomputable def withDihedralFactorsEquiv (G : Type) [Group G] [TopologicalSpace G]
    (n : ℕ) : WithDihedralFactors G n ≃ₜ* (G × (Fin n → infiniteDihedralGroup)) := by
  induction n with
  | zero =>
    exact realizationEmptyPiEquiv G infiniteDihedralGroup
  | succ n ih =>
    exact (realizationProductCongr ih (ContinuousMulEquiv.refl infiniteDihedralGroup)).trans
      (realizationProductPiFinSuccEquiv G infiniteDihedralGroup n)

end Papers.PedersenFellMooreRanks
