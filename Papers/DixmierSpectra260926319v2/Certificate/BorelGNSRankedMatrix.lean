module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSHilbertBasis
public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSNonzeroRows

/-!
# Matrix coefficients after least-index reindexing

The normalized basis vectors can be referred to by their consecutive
ranks on the measurable domains where those ranks exist. The matrix
coefficients stay Borel when raw indices are replaced by these choices.
-/

@[expose] public section

open InnerProductSpace

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A]

local notation "Pure" => {f : WeakDual ℂ A // IsPureState f}

/-- The scalar sequence detecting the nonzero residuals for each pure state. -/
noncomputable def pureStateGNSGramDiagonal (a : ℕ → A) (f : Pure) (n : ℕ) : ℂ :=
  gramSchmidtRowNormSq (pureStateGNSGram a f) n

/-- The scalar residual tests are measurable. -/
theorem measurable_pureStateGNSGramDiagonal [MeasurableSpace Pure] [BorelSpace Pure]
    (a : ℕ → A) (n : ℕ) : Measurable (fun f : Pure => pureStateGNSGramDiagonal a f n) :=
  measurable_gramSchmidtRowNormSq (fun i j => (continuous_pureStateGNSGram a i j).measurable) n

/-- The raw Hilbert-basis index chosen at an available rank. -/
noncomputable def pureStateGNSRankIndex (a : ℕ → A) (k : ℕ)
    (f : nonzeroGramRowRankDomain (pureStateGNSGramDiagonal a) k) :
    PureStateGNSResidualIndex a f.val :=
  ⟨nonzeroGramRowIndex (pureStateGNSGramDiagonal a) k f,
    (nonzeroGramRowIndex_spec (pureStateGNSGramDiagonal a) k f).1⟩

/-- Nonzero residual indices are in bijection with the ranks they realize. -/
noncomputable def pureStateGNSRankEquiv (a : ℕ → A) (f : Pure) :
    PureStateGNSResidualIndex a f ≃ {k : ℕ // f ∈
      nonzeroGramRowRankDomain (pureStateGNSGramDiagonal a) k} where
  toFun i := ⟨nonzeroGramRowRank (pureStateGNSGramDiagonal a) f i.val,
    ⟨i.val, i.property, rfl⟩⟩
  invFun k := pureStateGNSRankIndex a k.val ⟨f, k.property⟩
  left_inv i := by
    apply Subtype.ext
    exact (nonzeroGramRowIndex_eq_iff _ _ _ _).mpr ⟨i.property, rfl⟩
  right_inv k := by
    apply Subtype.ext
    exact (nonzeroGramRowIndex_spec (pureStateGNSGramDiagonal a) k.val
      ⟨f, k.property⟩).2

/-- A finite rank stratum has the prescribed finite index type. -/
noncomputable def pureStateGNSFiniteRankEquiv (a : ℕ → A) (f : Pure) {d : ℕ}
    (h : f ∈ nonzeroGramRowFiniteDomain (pureStateGNSGramDiagonal a) d) :
    PureStateGNSResidualIndex a f ≃ Fin d := by
  have hRank (k : ℕ) : f ∈ nonzeroGramRowRankDomain (pureStateGNSGramDiagonal a) k ↔ k < d :=
    h k
  exact (pureStateGNSRankEquiv a f).trans
    { toFun := fun k => ⟨k.val, (hRank k.val).mp k.property⟩
      invFun := fun k => ⟨k.val, (hRank k.val).mpr k.isLt⟩
      left_inv := fun k => Subtype.ext rfl
      right_inv := fun k => Fin.ext rfl }

/-- The infinite rank stratum has all natural numbers as indices. -/
noncomputable def pureStateGNSInfiniteRankEquiv (a : ℕ → A) (f : Pure)
    (h : f ∈ nonzeroGramRowInfiniteDomain (pureStateGNSGramDiagonal a)) :
    PureStateGNSResidualIndex a f ≃ ℕ := by
  have hRank : ∀ k, f ∈ nonzeroGramRowRankDomain (pureStateGNSGramDiagonal a) k :=
    Set.mem_iInter.mp h
  exact (pureStateGNSRankEquiv a f).trans
    { toFun := Subtype.val
      invFun := fun k => ⟨k, hRank k⟩
      left_inv := fun k => Subtype.ext rfl
      right_inv := fun _ => rfl }

/-- The states for which both indicated ranks are present. -/
def pureStateGNSTwoRankDomain (a : ℕ → A) (m n : ℕ) : Set Pure :=
  nonzeroGramRowRankDomain (pureStateGNSGramDiagonal a) m ∩
    nonzeroGramRowRankDomain (pureStateGNSGramDiagonal a) n

/-- The matrix coefficient at the two consecutive basis positions. -/
noncomputable def pureStateGNSRankedMatrixEntry (a : ℕ → A) (b : A) (m n : ℕ)
    (f : pureStateGNSTwoRankDomain a m n) : ℂ :=
  pureStateGNSResidualMatrixEntry a b f.val
    (pureStateGNSRankIndex a m ⟨f.val, f.property.1⟩).val
    (pureStateGNSRankIndex a n ⟨f.val, f.property.2⟩).val

theorem measurable_rankedCoefficient {X : Type*} [MeasurableSpace X]
    (q : X → ℕ → ℂ) (entry : X → ℕ → ℕ → ℂ)
    (hq : ∀ k, Measurable (fun x => q x k))
    (hEntry : ∀ i j, Measurable (fun x => entry x i j)) (m n : ℕ) :
    Measurable (fun x : (nonzeroGramRowRankDomain q m ∩ nonzeroGramRowRankDomain q n : Set X) =>
      entry x.val (nonzeroGramRowIndex q m ⟨x.val, x.property.1⟩)
        (nonzeroGramRowIndex q n ⟨x.val, x.property.2⟩)) := by
  let D := (nonzeroGramRowRankDomain q m ∩ nonzeroGramRowRankDomain q n : Set X)
  let toM (x : D) : nonzeroGramRowRankDomain q m := ⟨x.val, x.property.1⟩
  let toN (x : D) : nonzeroGramRowRankDomain q n := ⟨x.val, x.property.2⟩
  have hVal : Measurable (fun x : D => x.val) := measurable_subtype_coe
  have hToM : Measurable toM := hVal.subtype_mk
  have hToN : Measurable toN := hVal.subtype_mk
  have hM : Measurable (fun x : D => nonzeroGramRowIndex q m (toM x)) :=
    (measurable_nonzeroGramRowIndex hq m).comp hToM
  have hN : Measurable (fun x : D => nonzeroGramRowIndex q n (toN x)) :=
    (measurable_nonzeroGramRowIndex hq n).comp hToN
  let raw (p : X × (ℕ × ℕ)) := entry p.1 p.2.1 p.2.2
  have hRaw : Measurable raw :=
    measurable_from_prod_countable_left (fun ij : ℕ × ℕ => hEntry ij.1 ij.2)
  exact hRaw.comp (hVal.prodMk (hM.prodMk hN))

/-- The least-index reindexed coefficients are Borel on their exact domains. -/
theorem measurable_pureStateGNSRankedMatrixEntry [MeasurableSpace Pure] [BorelSpace Pure]
    (a : ℕ → A) (b : A) (m n : ℕ) :
    Measurable (pureStateGNSRankedMatrixEntry a b m n) := by
  change Measurable (fun f : pureStateGNSTwoRankDomain a m n =>
    pureStateGNSResidualMatrixEntry a b f.val
      (nonzeroGramRowIndex (pureStateGNSGramDiagonal a) m ⟨f.val, f.property.1⟩)
      (nonzeroGramRowIndex (pureStateGNSGramDiagonal a) n ⟨f.val, f.property.2⟩))
  exact measurable_rankedCoefficient (pureStateGNSGramDiagonal a)
    (pureStateGNSResidualMatrixEntry a b) (measurable_pureStateGNSGramDiagonal a)
    (measurable_pureStateGNSResidualMatrixEntry a b) m n

/-- The Borel coefficient represents the actual operator in the selected basis. -/
theorem pureStateGNSRankedMatrixEntry_eq_inner (a : ℕ → A) (b : A) (m n : ℕ)
    (f : pureStateGNSTwoRankDomain a m n) (d : PureStateGNSData f.val)
    (ha : DenseRange a) :
    pureStateGNSRankedMatrixEntry a b m n f =
      inner ℂ
        (pureStateGNSResidualHilbertBasis d a ha (pureStateGNSRankIndex a m ⟨f.val, f.property.1⟩))
        (d.rep.val.hom b
          (pureStateGNSResidualHilbertBasis d a ha (pureStateGNSRankIndex a n ⟨f.val, f.property.2⟩))) := by
  simp only [pureStateGNSResidualHilbertBasis_apply]
  exact pureStateGNSResidualMatrixEntry_eq_inner d a b _ _

end Papers.DixmierSpectra260926319v2.Certificate
