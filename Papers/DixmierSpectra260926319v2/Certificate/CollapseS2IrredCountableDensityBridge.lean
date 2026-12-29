module
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrreducibleRepresentationGDelta
public import Toolkit.Foundations.Operator.IrreducibleDensity
public import Toolkit.Foundations.Operator.KaplanskyDensity
public import Toolkit.Foundations.Operator.StarHomLift

/-!
PF-047: strong density and the countable finite-vector test, for arXiv:2609.26319v2, §2.2.

The local theorem proves that the supplied countable finite-vector test is equivalent to strong
density of the image of the source algebra's closed unit ball, on arbitrary finite vector sets.
It uses only the explicit density fields in CountableIrredTestFamilies and contractivity.

The published theorems that the criterion needs are proved in the toolkit and stated here in the
form in which they are used: Murphy §4.1, Theorem 4.1.12 (irreducibility and strong density), §4.3,
Theorem 4.3.3(3) (Kaplansky's density theorem) and §3.1, Theorem 3.1.6 (closed ranges).
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredCountableDensityBridge

open scoped CStarAlgebra
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2FixedDimensionRepresentationSpace
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrreducibleRepresentationGDelta

universe u v w

variable {D : Type u} {H : Type v}
  [CStarAlgebra D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The represented image is strongly dense in all bounded operators, using finite-vector
neighborhoods for the strong operator topology. -/
def StrongOperatorDenseImage (π : RepOn D H) : Prop :=
  ∀ T : H →L[ℂ] H, ∀ F : Finset H, ∀ ε : ℝ, 0 < ε →
    ∃ a : D, ∀ ξ ∈ F, dist (π a ξ) (T ξ) < ε

/-- The image of the source algebra's closed unit ball is strongly dense in the operator unit
ball, using finite-vector neighborhoods. -/
def StrongDenseContractiveImage (π : RepOn D H) : Prop :=
  ∀ T : OperatorUnitBall H, ∀ F : Finset H, ∀ ε : ℝ, 0 < ε →
    ∃ a : AlgebraUnitBall D, ∀ ξ ∈ F, dist (π a.1 ξ) (T.1 ξ) < ε

/-- Membership in the strong-operator closure of a set, written using finite-vector
neighborhoods. -/
def StrongClosureTest (S : Set (H →L[ℂ] H)) (T : H →L[ℂ] H) : Prop :=
  ∀ F : Finset H, ∀ ε : ℝ, 0 < ε →
    ∃ S₀ : H →L[ℂ] H, S₀ ∈ S ∧ ∀ ξ ∈ F, dist (S₀ ξ) (T ξ) < ε

/-! ### Published results in the form used here -/

/-- G. J. Murphy, *C\*-Algebras and Operator Theory* (1990), §4.1, Theorem 4.1.12, printed
pp. 120-121. For a unital representation on a nonzero Hilbert space, irreducibility is equivalent to
strong density of the image in all bounded operators. The finite-vector formulation is the
neighborhood definition of strong-operator density. The proof uses the toolkit's density theorem;
conversely, in a closed invariant subspace that contains a vector ξ ≠ 0 the images of ξ under the
representation approximate every vector. -/
theorem murphy_4_1_12_irreducible_iff_strongOperatorDense
    [Nontrivial H] (π : RepOn D H) :
    IsIrreducibleRep π ↔ StrongOperatorDenseImage π := by
  constructor
  · intro hπ T F ε hε
    have h1 : Toolkit.Foundations.Operator.IsIrreducibleAction π.toNonUnitalStarAlgHom := by
      refine ⟨⟨1, ?_⟩, fun K hK hinv ↦ hπ K hK fun a ξ hξ ↦ hinv a ξ hξ⟩
      change π 1 ≠ 0
      rw [map_one]
      exact one_ne_zero
    obtain ⟨a, ha⟩ := h1.exists_norm_sub_lt T (fun ξ : F ↦ (ξ : H)) hε
    exact ⟨a, fun ξ hξ ↦ by rw [dist_eq_norm]; exact ha ⟨ξ, hξ⟩⟩
  · intro hπ K hK hinv
    refine or_iff_not_imp_left.mpr fun hne ↦ ?_
    obtain ⟨ξ, hξK, hξ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [eq_top_iff]
    intro η _
    refine hK.closure_subset (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨a, ha⟩ := hπ (InnerProductSpace.rankOne ℂ ((inner ℂ ξ ξ : ℂ)⁻¹ • η) ξ) {ξ} ε hε
    refine ⟨π a ξ, hinv a ξ hξK, ?_⟩
    have h1 := ha ξ (Finset.mem_singleton_self ξ)
    rwa [InnerProductSpace.rankOne_apply, smul_smul,
      mul_inv_cancel₀ (inner_self_ne_zero.mpr hξ0), one_smul, dist_comm] at h1

omit [CompleteSpace H] in
/-- The two formulations of strong approximation agree. -/
theorem strongClosureTest_iff (S : Set (H →L[ℂ] H)) (T : H →L[ℂ] H) :
    StrongClosureTest S T ↔ Toolkit.Foundations.Operator.IsStrongLimit S T := by
  simp only [StrongClosureTest, Toolkit.Foundations.Operator.IsStrongLimit, dist_eq_norm]

/-- G. J. Murphy, *C\*-Algebras and Operator Theory* (1990), §4.3, Theorem 4.3.3(3), printed
pp. 131-132. If S is a norm-closed C*-subalgebra of B(H), every contraction in its strong-operator
closure is a strong-operator limit on finite vector sets of contractions from S. This is
Kaplansky's density theorem, proved in the toolkit. -/
theorem murphy_4_3_3_3_kaplansky_unitBall_strongDense
    (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (hSclosed : IsClosed (S : Set (H →L[ℂ] H)))
    (T : OperatorUnitBall H)
    (hT : StrongClosureTest (S : Set (H →L[ℂ] H)) T.1) :
    ∀ F : Finset H, ∀ ε : ℝ, 0 < ε →
      ∃ s : S, ‖(s : H →L[ℂ] H)‖ ≤ 1 ∧
        ∀ ξ ∈ F, dist ((s : H →L[ℂ] H) ξ) (T.1 ξ) < ε := by
  intro F ε hε
  obtain ⟨s, hs, hs1, hsF⟩ := Toolkit.Foundations.Operator.exists_norm_le_one_approx hSclosed T.2
    ((strongClosureTest_iff _ _).mp hT) F hε
  exact ⟨⟨s, hs⟩, hs1, fun ξ hξ ↦ by rw [dist_eq_norm]; exact hsF ξ hξ⟩

/-- G. J. Murphy, *C\*-Algebras and Operator Theory* (1990), §3.1, Theorem 3.1.6, printed p. 81.
The range of a *-homomorphism between C*-algebras is closed. The toolkit proves this without
quotient algebras. -/
theorem murphy_3_1_6_starHom_range_closed
    {E : Type w} [CStarAlgebra E] (φ : D →⋆ₐ[ℂ] E) :
    IsClosed (Set.range φ) :=
  Toolkit.Foundations.Operator.isClosed_range_starHom φ.toNonUnitalStarAlgHom

private theorem rep_apply_dist_le (π : RepOn D H) (a b : D) (ξ : H) :
    dist (π a ξ) (π b ξ) ≤ ‖a - b‖ * ‖ξ‖ := by
  rw [dist_eq_norm]
  calc
    ‖π a ξ - π b ξ‖ = ‖(π a - π b) ξ‖ := by rw [sub_apply]
    _ = ‖π (a - b) ξ‖ := by rw [← map_sub]
    _ ≤ ‖π (a - b)‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖a - b‖ * ‖ξ‖ := by
      exact mul_le_mul_of_nonneg_right
        (NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom (a - b))
        (norm_nonneg _)

private theorem rep_contraction_lipschitz (π : RepOn D H) (a : D)
    (ha : ‖a‖ ≤ 1) (ξ η : H) : dist (π a ξ) (π a η) ≤ dist ξ η := by
  have hnorm : ‖π a‖ ≤ 1 :=
    (NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom a).trans ha
  rw [dist_eq_norm, dist_eq_norm]
  calc
    ‖π a ξ - π a η‖ = ‖π a (ξ - η)‖ := by
      rw [map_sub]
    _ ≤ ‖π a‖ * ‖ξ - η‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖ξ - η‖ :=
      mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ = ‖ξ - η‖ := one_mul _

omit [CompleteSpace H] in
private theorem operatorBall_lipschitz (T : OperatorUnitBall H) (ξ η : H) :
    dist (T.1 ξ) (T.1 η) ≤ dist ξ η := by
  rw [dist_eq_norm, dist_eq_norm]
  calc
    ‖T.1 ξ - T.1 η‖ = ‖T.1 (ξ - η)‖ := by
      rw [map_sub]
    _ ≤ ‖T.1‖ * ‖ξ - η‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖ξ - η‖ :=
      mul_le_mul_of_nonneg_right T.2 (norm_nonneg _)
    _ = ‖ξ - η‖ := one_mul _

variable {A O V : Type*}
  (tests : CountableIrredTestFamilies D H A O V)
  (π : RepOn D H)

/-- Source-free bridge: the paper's countable approximation test is equivalent to strong density
of the represented source unit ball in the operator unit ball on arbitrary finite vector sets.
The proof is local and uses only explicit density fields and contractivity. -/
theorem countableApproximationCondition_iff_strongDenseContractiveImage :
    countableApproximationCondition tests π ↔ StrongDenseContractiveImage π := by
  classical
  constructor
  · intro htest T F ε hε
    let δ : ℝ := ε / 8
    have hδ : 0 < δ := by dsimp [δ]; positivity
    let vfun : {ξ : H // ξ ∈ F} → V := fun ξ =>
      Classical.choose (tests.vector_dense.exists_dist_lt ξ.1 hδ)
    have hvfun (ξ : {ξ : H // ξ ∈ F}) :
        dist (tests.vector (vfun ξ)) ξ.1 < δ := by
      simpa only [dist_comm] using
        Classical.choose_spec (tests.vector_dense.exists_dist_lt ξ.1 hδ)
    let FV : Finset V := F.attach.image vfun
    let FH : Finset H := FV.image tests.vector
    obtain ⟨o, ho⟩ := tests.operatorBall_strongDense T FH δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    have hn' : ((n : ℝ) + 1)⁻¹ < δ := by simpa [one_div] using hn
    obtain ⟨a, ha⟩ := htest o FV n
    refine ⟨tests.algebra a, ?_⟩
    intro ξ hξ
    let ξ' : {ξ : H // ξ ∈ F} := ⟨ξ, hξ⟩
    let v : V := vfun ξ'
    have hv : dist (tests.vector v) ξ < δ := hvfun ξ'
    have hvF : v ∈ FV := by
      change vfun ξ' ∈ F.attach.image vfun
      exact Finset.mem_image.mpr ⟨ξ', Finset.mem_attach F ξ', rfl⟩
    have hvH : tests.vector v ∈ FH := by
      change tests.vector v ∈ FV.image tests.vector
      exact Finset.mem_image.mpr ⟨v, hvF, rfl⟩
    have htestAt := ha ⟨v, hvF⟩
    have hopAt := ho (tests.vector v) hvH
    have htri4 :
        dist (π (tests.algebra a).1 ξ) (T.1 ξ) ≤
          dist (π (tests.algebra a).1 ξ) (π (tests.algebra a).1 (tests.vector v)) +
          dist (π (tests.algebra a).1 (tests.vector v)) ((tests.operator o).1 (tests.vector v)) +
          dist ((tests.operator o).1 (tests.vector v)) (T.1 ξ) := by
      exact dist_triangle4
        (π (tests.algebra a).1 ξ)
        (π (tests.algebra a).1 (tests.vector v))
        ((tests.operator o).1 (tests.vector v))
        (T.1 ξ)
    have hlast :
        dist ((tests.operator o).1 (tests.vector v)) (T.1 ξ) ≤
          dist ((tests.operator o).1 (tests.vector v)) (T.1 (tests.vector v)) +
          dist (T.1 (tests.vector v)) (T.1 ξ) := dist_triangle _ _ _
    have hbound1 :
        dist (π (tests.algebra a).1 ξ) (π (tests.algebra a).1 (tests.vector v)) ≤ δ :=
      (rep_contraction_lipschitz π (tests.algebra a).1 (tests.algebra a).2 _ _).trans
        (le_of_lt (by simpa only [dist_comm] using hv))
    have hbound2 :
        dist (π (tests.algebra a).1 (tests.vector v))
            ((tests.operator o).1 (tests.vector v)) < δ :=
      lt_trans htestAt hn'
    have hbound3 :
        dist ((tests.operator o).1 (tests.vector v)) (T.1 (tests.vector v)) < δ := hopAt
    have hbound4 :
        dist (T.1 (tests.vector v)) (T.1 ξ) ≤ δ :=
      (operatorBall_lipschitz T _ _).trans (le_of_lt hv)
    calc
      dist (π (tests.algebra a).1 ξ) (T.1 ξ)
          ≤ dist (π (tests.algebra a).1 ξ) (π (tests.algebra a).1 (tests.vector v)) +
              dist (π (tests.algebra a).1 (tests.vector v))
                  ((tests.operator o).1 (tests.vector v)) +
              dist ((tests.operator o).1 (tests.vector v)) (T.1 ξ) :=
            htri4
      _ ≤ δ + δ + (δ + δ) := by
            have htail := add_le_add_left hlast
              (dist (π (tests.algebra a).1 ξ) (π (tests.algebra a).1 (tests.vector v)) +
                dist (π (tests.algebra a).1 (tests.vector v)) ((tests.operator o).1 (tests.vector v)))
            nlinarith
      _ < ε := by dsimp [δ]; nlinarith
  · intro hDense o F n
    let S : OperatorUnitBall H := tests.operator o
    let ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε : 0 < ε := by dsimp [ε]; positivity
    by_cases hF : F.Nonempty
    · let M : ℝ := F.sup' hF (fun v => ‖tests.vector v‖)
      have hM : 0 ≤ M := by
        obtain ⟨v, hv⟩ := hF
        have hvM : ‖tests.vector v‖ ≤ M := by
          dsimp [M]
          exact Finset.le_sup' (f := fun v => ‖tests.vector v‖) hv
        exact (norm_nonneg _).trans hvM
      let δ : ℝ := ε / (2 * (M + 1))
      have hδ : 0 < δ := by dsimp [δ]; positivity
      obtain ⟨b, hb⟩ := hDense S (F.image tests.vector) δ hδ
      obtain ⟨a, ha⟩ := tests.algebraBall_dense b δ hδ
      refine ⟨a, ?_⟩
      intro ξ
      have hvM : ‖tests.vector ξ.1‖ ≤ M := by
        dsimp [M]
        exact Finset.le_sup' (f := fun v => ‖tests.vector v‖) ξ.2
      have hfirst :
          dist (π (tests.algebra a).1 (tests.vector ξ.1))
              (π b.1 (tests.vector ξ.1)) ≤ δ * M := by
        exact (rep_apply_dist_le π (tests.algebra a).1 b.1 (tests.vector ξ.1)).trans <| by
          apply le_trans (mul_le_mul_of_nonneg_right ha.le (norm_nonneg _))
          exact mul_le_mul_of_nonneg_left hvM hδ.le
      have hsecond := hb (tests.vector ξ.1)
        (Finset.mem_image.mpr ⟨ξ.1, ξ.2, rfl⟩)
      calc
        dist (π (tests.algebra a).1 (tests.vector ξ.1)) (S.1 (tests.vector ξ.1))
            ≤ dist (π (tests.algebra a).1 (tests.vector ξ.1))
                (π b.1 (tests.vector ξ.1)) +
              dist (π b.1 (tests.vector ξ.1)) (S.1 (tests.vector ξ.1)) :=
                dist_triangle _ _ _
        _ ≤ δ * M + dist (π b.1 (tests.vector ξ.1)) (S.1 (tests.vector ξ.1)) :=
              by nlinarith [hfirst]
        _ < δ * M + δ := by nlinarith [hsecond]
        _ < ε := by
              have hδeq : δ * (M + 1) = ε / 2 := by
                dsimp [δ]
                have hden : 2 * (M + 1) ≠ 0 := by positivity
                field_simp [hden]
              calc
                δ * M + δ = δ * (M + 1) := by ring
                _ = ε / 2 := hδeq
                _ < ε := by linarith
    · obtain ⟨b, _⟩ := hDense S (∅ : Finset H) 1 zero_lt_one
      obtain ⟨a, _⟩ := tests.algebraBall_dense b 1 zero_lt_one
      refine ⟨a, ?_⟩
      intro ξ
      exact (hF ⟨ξ.1, ξ.2⟩).elim

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredCountableDensityBridge

end

