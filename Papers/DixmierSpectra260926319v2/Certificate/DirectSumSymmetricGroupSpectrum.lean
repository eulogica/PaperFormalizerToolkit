module

public import Papers.DixmierSpectra260926319v2.Certificate.AmenableGroupSpectra
public import Papers.DixmierSpectra260926319v2.Certificate.CARProductStates
public import Papers.DixmierSpectra260926319v2.Certificate.CARStructuralProperties
public import Papers.DixmierSpectra260926319v2.Certificate.DirectSumSymmetricGroupDual

/-!
# The dual of the direct sum of countably many copies of Sym(3)

The irreducible representation of Sym(3) in dimension two gives a unitary representation of the
group G₀, the direct sum of countably many copies of Sym(3), in the CAR algebra: the n-th
coordinate acts on the n-th tensor factor. Its values span dense subsets of the matrix stages.
Hence the CAR algebra is a quotient of C*(G₀), and G₀ has irreducible representations of infinite
dimension. Since G₀ is amenable, its dual is isomorphic to the spectrum of the CAR algebra.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory TopologicalSpace Set
open Toolkit.Tricks.Analysis.Normed DiscreteFullGroupCStar
open scoped Matrix.Norms.L2Operator

attribute [local instance] weakDualBorel borelSpace_weakDualBorel polishSpace_pureStateWeakStar

noncomputable section

/-! ### The representation of Sym(3) in dimension two -/

/-- [The square root of 1/2](goal). -/
def symHalf : ℝ := √(1 / 2)

/-- [The square root of 1/6](goal). -/
def symSixth : ℝ := √(1 / 6)

/-- [An orthonormal basis of the vectors of ℝ³ whose coordinates have the sum zero](goal). -/
def symBasis (i : Fin 3) (a : Fin 2) : ℝ :=
  (!![symHalf, symSixth; -symHalf, symSixth; 0, -2 * symSixth] : Matrix (Fin 3) (Fin 2) ℝ) i a

theorem symBasis_orthonormal (a b : Fin 2) :
    ∑ i, symBasis i a * symBasis i b = if a = b then 1 else 0 := by
  have h2 : symHalf * symHalf = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have h6 : symSixth * symSixth = 1 / 6 := Real.mul_self_sqrt (by norm_num)
  fin_cases a <;> fin_cases b <;> simp [symBasis, Fin.sum_univ_three] <;> nlinarith [h2, h6]

theorem symBasis_complete (i j : Fin 3) :
    ∑ a, symBasis i a * symBasis j a = (if i = j then 1 else 0) - 1 / 3 := by
  have h2 : symHalf * symHalf = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have h6 : symSixth * symSixth = 1 / 6 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> simp [symBasis] <;> nlinarith [h2, h6]

theorem symBasis_sum (a : Fin 2) : ∑ i, symBasis i a = 0 := by
  fin_cases a
  · simp [symBasis, Fin.sum_univ_three]
  · simp [symBasis, Fin.sum_univ_three]
    ring

/-- [The matrix of a permutation of the coordinates](goal) in this basis. -/
def symMatrix (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦ ((∑ i, symBasis (σ i) a * symBasis i b : ℝ) : ℂ)

theorem symMatrix_one : symMatrix 1 = 1 := by
  ext a b
  change ((∑ i, symBasis i a * symBasis i b : ℝ) : ℂ) = _
  rw [symBasis_orthonormal, Matrix.one_apply]
  split_ifs <;> simp

theorem symMatrix_mul (σ τ : Equiv.Perm (Fin 3)) :
    symMatrix (σ * τ) = symMatrix σ * symMatrix τ := by
  ext a b
  rw [Matrix.mul_apply]
  change ((∑ j, symBasis (σ (τ j)) a * symBasis j b : ℝ) : ℂ) =
    ∑ c, ((∑ i, symBasis (σ i) a * symBasis i c : ℝ) : ℂ) *
      ((∑ j, symBasis (τ j) c * symBasis j b : ℝ) : ℂ)
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1
  symm
  calc ∑ c, (∑ i, symBasis (σ i) a * symBasis i c) * ∑ j, symBasis (τ j) c * symBasis j b
      = ∑ j, ∑ i, symBasis (σ i) a * (∑ c, symBasis i c * symBasis (τ j) c) * symBasis j b := by
        simp only [Fin.sum_univ_three, Fin.sum_univ_two]
        ring
    _ = ∑ j, (symBasis (σ (τ j)) a - 1 / 3 * ∑ i, symBasis (σ i) a) * symBasis j b := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_mul]
        congr 1
        simp only [symBasis_complete, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ = _ := by
        rw [Equiv.sum_comp σ fun i ↦ symBasis i a, symBasis_sum]
        simp

theorem star_symMatrix (σ : Equiv.Perm (Fin 3)) : star (symMatrix σ) = symMatrix σ⁻¹ := by
  ext a b
  change star ((∑ i, symBasis (σ i) b * symBasis i a : ℝ) : ℂ) =
    ((∑ i, symBasis (σ⁻¹ i) a * symBasis i b : ℝ) : ℂ)
  rw [← Equiv.sum_comp σ fun i ↦ symBasis (σ⁻¹ i) a * symBasis i b]
  refine (Complex.conj_ofReal _).trans (congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [show σ⁻¹ (σ i) = i from σ.symm_apply_apply i, mul_comm]

/-- [The linear span of the matrices of the permutations](goal). -/
def symSpan : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) := Submodule.span ℂ (Set.range symMatrix)

theorem symSpan_mul {x y : Matrix (Fin 2) (Fin 2) ℂ} (hx : x ∈ symSpan) (hy : y ∈ symSpan) :
    x * y ∈ symSpan := by
  have h1 := Submodule.mul_mem_mul hx hy
  rw [symSpan, Submodule.span_mul_span] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨_, ⟨σ, rfl⟩, _, ⟨τ, rfl⟩, rfl⟩
  exact ⟨σ * τ, symMatrix_mul σ τ⟩

/-- **Irreducibility**: [the matrices of the permutations span all matrices of order two](goal). -/
theorem symSpan_eq_top : symSpan = ⊤ := by
  have h2 : symHalf * symHalf = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have h6 : symSixth * symSixth = 1 / 6 := Real.mul_self_sqrt (by norm_num)
  have hmem (σ : Equiv.Perm (Fin 3)) : symMatrix σ ∈ symSpan := Submodule.subset_span ⟨σ, rfl⟩
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ symSpan := symMatrix_one ▸ hmem 1
  let s := symMatrix (Equiv.swap 0 1)
  let t := symMatrix (Equiv.swap 1 2)
  have hs' (a b : Fin 2) : ∑ i, symBasis (Equiv.swap 0 1 i) a * symBasis i b =
      if a = b then (if a = 0 then -1 else 1) else 0 := by
    fin_cases a <;> fin_cases b <;>
      simp [symBasis, Fin.sum_univ_three, Equiv.swap_apply_def] <;> nlinarith [h2, h6]
  have hs (a b : Fin 2) : s a b = if a = b then (if a = 0 then -1 else 1) else 0 := by
    change ((∑ i, symBasis (Equiv.swap 0 1 i) a * symBasis i b : ℝ) : ℂ) = _
    rw [hs']
    split_ifs <;> simp
  have ht : t 0 1 = ((3 * (symHalf * symSixth) : ℝ) : ℂ) ∧
      t 1 0 = ((3 * (symHalf * symSixth) : ℝ) : ℂ) := by
    constructor
    · change ((∑ i, symBasis (Equiv.swap 1 2 i) 0 * symBasis i 1 : ℝ) : ℂ) = _
      congr 1
      simp [symBasis, Fin.sum_univ_three, Equiv.swap_apply_def]
      ring
    · change ((∑ i, symBasis (Equiv.swap 1 2 i) 1 * symBasis i 0 : ℝ) : ℂ) = _
      congr 1
      simp [symBasis, Fin.sum_univ_three, Equiv.swap_apply_def]
      ring
  have h0 : ((3 * (symHalf * symSixth) : ℝ) : ℂ) ≠ 0 := by
    have h3 : symHalf ≠ 0 := fun h ↦ by norm_num [h] at h2
    have h4 : symSixth ≠ 0 := fun h ↦ by norm_num [h] at h6
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  let e := (1 / 2 : ℂ) • (1 - s)
  let f := (1 / 2 : ℂ) • (1 + s)
  have he : e ∈ symSpan := symSpan.smul_mem _ (symSpan.sub_mem h1 (hmem _))
  have hf : f ∈ symSpan := symSpan.smul_mem _ (symSpan.add_mem h1 (hmem _))
  refine (Submodule.eq_top_iff').mpr fun M ↦ ?_
  have hM : M = M 0 0 • e + M 1 1 • f + (M 0 1 / t 0 1) • (e * t * f) +
      (M 1 0 / t 1 0) • (f * t * e) := by
    have he' (a b : Fin 2) : e a b = if a = 0 ∧ b = 0 then 1 else 0 := by
      change (1 / 2 : ℂ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) a b - s a b) = _
      rw [hs]
      fin_cases a <;> fin_cases b <;> norm_num
    have hf' (a b : Fin 2) : f a b = if a = 1 ∧ b = 1 then 1 else 0 := by
      change (1 / 2 : ℂ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) a b + s a b) = _
      rw [hs]
      fin_cases a <;> fin_cases b <;> norm_num
    have h3 : t 0 1 ≠ 0 := ht.1 ▸ h0
    have h4 : t 1 0 ≠ 0 := ht.2 ▸ h0
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, he', hf',
      smul_eq_mul]
    fin_cases a <;> fin_cases b <;> simp [h3, h4]
  rw [hM]
  exact symSpan.add_mem (symSpan.add_mem (symSpan.add_mem (symSpan.smul_mem _ he)
    (symSpan.smul_mem _ hf)) (symSpan.smul_mem _ (symSpan_mul (symSpan_mul he (hmem _)) hf)))
    (symSpan.smul_mem _ (symSpan_mul (symSpan_mul hf (hmem _)) he))

/-! ### The representation in the matrix stages -/

/-- [The tensor product of the matrices of the first n terms of a sequence of
permutations](goal). -/
def stageRep (f : ℕ → Equiv.Perm (Fin 3)) : ∀ n, CARMatrix n
  | 0 => 1
  | n + 1 => stageKronecker n (stageRep f n) (symMatrix (f n))

theorem stageRep_mul (f g : ℕ → Equiv.Perm (Fin 3)) :
    ∀ n, stageRep (f * g) n = stageRep f n * stageRep g n
  | 0 => (mul_one _).symm
  | n + 1 => by
    rw [stageRep, stageRep, stageRep, stageKronecker_mul, stageRep_mul f g n, Pi.mul_apply,
      symMatrix_mul]

theorem star_stageRep (f : ℕ → Equiv.Perm (Fin 3)) : ∀ n, star (stageRep f n) = stageRep f⁻¹ n
  | 0 => star_one _
  | n + 1 => by
    rw [stageRep, stageRep, star_stageKronecker, star_stageRep f n, star_symMatrix, Pi.inv_apply]

theorem stageKronecker_one_one (n : ℕ) : stageKronecker n 1 1 = 1 := by
  rw [← carMatrixStep_eq, map_one]

theorem stageRep_one : ∀ n, stageRep 1 n = 1
  | 0 => rfl
  | n + 1 => by rw [stageRep, stageRep_one n, Pi.one_apply, symMatrix_one, stageKronecker_one_one]

theorem stageRep_congr {f g : ℕ → Equiv.Perm (Fin 3)} :
    ∀ {n : ℕ}, (∀ m < n, f m = g m) → stageRep f n = stageRep g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [stageRep, stageRep, stageRep_congr fun m hm ↦ h m (hm.trans n.lt_succ_self),
      h n n.lt_succ_self]

/-- [The matrices of a sequence that is trivial from n on](hyp:hf) [are compatible with the maps of
the stages](goal). -/
theorem carInclusion_stageRep {f : ℕ → Equiv.Perm (Fin 3)} {n : ℕ} (hf : ∀ m, n ≤ m → f m = 1)
    {m : ℕ} (h : n ≤ m) : carInclusion m (stageRep f m) = carInclusion n (stageRep f n) := by
  have h1 : carStageMap n m h (stageRep f n) = stageRep f m := by
    induction m, h using Nat.le_induction with
    | base => rw [carStageMap_self]; rfl
    | succ m h ih =>
      rw [carStageMap_succ h, StarAlgHom.comp_apply, ih, carMatrixStep_eq, stageRep, hf m h,
        symMatrix_one]
  rw [← h1]
  exact congrFun (congrArg DFunLike.coe (carInclusion_comp h)) (stageRep f n)

/-- [The Kronecker product as a bilinear map](goal). -/
def stageKroneckerLinear (n : ℕ) :
    CARMatrix n →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CARMatrix (n + 1) :=
  LinearMap.mk₂ ℂ (stageKronecker n)
    (fun T T' P ↦ by simp only [stageKronecker, Matrix.add_kronecker]; rfl)
    (fun c T P ↦ by simp only [stageKronecker, Matrix.smul_kronecker]; rfl)
    (fun T P P' ↦ by simp only [stageKronecker, Matrix.kronecker_add]; rfl)
    (fun c T P ↦ by simp only [stageKronecker, Matrix.kronecker_smul]; rfl)

/-- [The matrices of the sequences of permutations span the matrix stage](goal). -/
theorem span_stageRep : ∀ n, Submodule.span ℂ (Set.range fun f ↦ stageRep f n) = ⊤
  | 0 => by
    refine (Submodule.eq_top_iff').mpr fun M ↦ ?_
    have h1 : M = M 0 0 • stageRep 1 0 := by
      ext i j
      have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      have hj : j = 0 := Subsingleton.elim (α := Fin 1) j 0
      rw [hi, hj, Matrix.smul_apply, stageRep_one, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  | n + 1 => by
    let W := Submodule.span ℂ (Set.range fun f ↦ stageRep f (n + 1))
    have h1 (T : CARMatrix n) (P : Matrix (Fin 2) (Fin 2) ℂ) : stageKronecker n T P ∈ W := by
      have h2 : ∀ x ∈ Submodule.map₂ (stageKroneckerLinear n)
          (Submodule.span ℂ (Set.range fun f ↦ stageRep f n)) symSpan, x ∈ W := by
        rw [symSpan, Submodule.map₂_span_span]
        refine fun x hx ↦ Submodule.span_mono ?_ hx
        rintro _ ⟨_, ⟨f, rfl⟩, _, ⟨σ, rfl⟩, rfl⟩
        refine ⟨Function.update f n σ, ?_⟩
        change stageKronecker n _ _ = stageKronecker n _ _
        rw [Function.update_self, stageRep_congr fun m hm ↦ Function.update_of_ne hm.ne σ f]
      refine h2 _ (Submodule.apply_mem_map₂ (stageKroneckerLinear n) ?_ ?_)
      · rw [span_stageRep n]
        exact Submodule.mem_top
      · rw [symSpan_eq_top]
        exact Submodule.mem_top
    refine (Submodule.eq_top_iff').mpr fun M ↦ ?_
    have h2 : M = ∑ a, ∑ b, stageKronecker n
        (Matrix.of fun i j ↦ M (carStepIndex n (i, a)) (carStepIndex n (j, b)))
        (Matrix.single a b 1) := by
      ext i j
      obtain ⟨⟨i, a⟩, rfl⟩ := (carStepIndex n).surjective i
      obtain ⟨⟨j, b⟩, rfl⟩ := (carStepIndex n).surjective j
      simp only [Matrix.sum_apply, stageKronecker_apply, Matrix.of_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single a (fun c _ hc ↦ Finset.sum_eq_zero fun d _ ↦ by
        rw [if_neg fun h ↦ hc h.1, mul_zero]) fun h ↦ (h (Finset.mem_univ _)).elim,
        Finset.sum_eq_single b (fun d _ hd ↦ by rw [if_neg fun h ↦ hd h.2, mul_zero])
        fun h ↦ (h (Finset.mem_univ _)).elim, if_pos ⟨rfl, rfl⟩, mul_one]
    rw [h2]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ h1 _ _

/-! ### The quotient of C*(G₀) -/

/-- [The element of the CAR algebra](goal) that belongs to an element of G₀. -/
def carRepValue (f : directSumSymThree) : CARAlgebra :=
  carInclusion (directSumSymThree_exists_stage f).choose
    (stageRep f.val (directSumSymThree_exists_stage f).choose)

theorem carRepValue_eq {f : directSumSymThree} {n : ℕ} (hf : f ∈ directSumSymThreeStage n) :
    carRepValue f = carInclusion n (stageRep f.val n) := by
  have h1 := (directSumSymThree_exists_stage f).choose_spec
  rcases le_total n (directSumSymThree_exists_stage f).choose with h | h
  · exact carInclusion_stageRep hf h
  · exact (carInclusion_stageRep h1 h).symm

theorem carRepValue_mul (f g : directSumSymThree) :
    carRepValue (f * g) = carRepValue f * carRepValue g := by
  obtain ⟨n, hn⟩ := directSumSymThree_exists_stage f
  obtain ⟨k, hk⟩ := directSumSymThree_exists_stage g
  have hf := directSumSymThreeStage_mono (le_max_left n k) hn
  have hg := directSumSymThreeStage_mono (le_max_right n k) hk
  rw [carRepValue_eq hf, carRepValue_eq hg, carRepValue_eq (mul_mem hf hg), ← map_mul,
    ← stageRep_mul]
  rfl

theorem carRepValue_one : carRepValue 1 = 1 := by
  rw [carRepValue_eq (one_mem (directSumSymThreeStage 0))]
  exact map_one _

theorem star_carRepValue (f : directSumSymThree) : star (carRepValue f) = carRepValue f⁻¹ := by
  obtain ⟨n, hn⟩ := directSumSymThree_exists_stage f
  rw [carRepValue_eq hn, carRepValue_eq (inv_mem hn), ← map_star, star_stageRep]
  rfl

/-- **The representation of G₀ in the CAR algebra**: [the tensor product of the irreducible
representations of Sym(3) in dimension two](goal). -/
def carRep : directSumSymThree →* unitary CARAlgebra where
  toFun f := ⟨carRepValue f, by
    rw [Unitary.mem_iff, star_carRepValue, ← carRepValue_mul, ← carRepValue_mul, inv_mul_cancel,
      mul_inv_cancel, carRepValue_one]
    exact ⟨rfl, rfl⟩⟩
  map_one' := Subtype.ext carRepValue_one
  map_mul' f g := Subtype.ext (carRepValue_mul f g)

/-- [The CAR algebra is a quotient of the full C*-algebra of G₀](goal). -/
theorem exists_surjective_directSumSymThree_car :
    ∃ q : MaximalGroupCStar directSumSymThree →⋆ₐ[ℂ] CARAlgebra, Function.Surjective q := by
  have : Nontrivial CARAlgebra := carAlgebra_simple.1
  let q := maximalGroupCStarLift directSumSymThree carRep
  refine ⟨q, ?_⟩
  have h1 (n : ℕ) (M : CARMatrix n) : carInclusion n M ∈ (LinearMap.range q.toLinearMap) := by
    have h2 : Submodule.span ℂ (Set.range fun f ↦ stageRep f n) ≤
        (LinearMap.range q.toLinearMap).comap (carInclusion n).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨f, rfl⟩
      let g : directSumSymThree := ⟨fun m ↦ if m < n then f m else 1,
        n, fun m hm ↦ if_neg (not_lt.mpr hm)⟩
      have hg : g ∈ directSumSymThreeStage n := fun m hm ↦ if_neg (not_lt.mpr hm)
      refine ⟨maximalGroupCStarGenerator directSumSymThree g, ?_⟩
      change (carRepValue g : CARAlgebra) = carInclusion n (stageRep f n)
      rw [carRepValue_eq hg]
      exact congrArg _ (stageRep_congr fun m hm ↦ if_pos hm)
    exact h2 (span_stageRep n ▸ Submodule.mem_top)
  have hClosed : IsClosed (range q) :=
    CollapseS2IrredCountableDensityBridge.murphy_3_1_6_starHom_range_closed q
  have hDense : Dense (range q) := dense_iUnion_carInclusion.mono
    (iUnion_subset fun n ↦ by rintro _ ⟨M, rfl⟩; exact h1 n M)
  exact range_eq_univ.mp (hClosed.closure_eq.symm.trans hDense.closure_eq)

/-- [The full C*-algebra of G₀ is not of type I](goal). -/
theorem directSumSymThree_not_isTypeI : ¬ IsTypeI (MaximalGroupCStar directSumSymThree) := by
  obtain ⟨q, hq⟩ := exists_surjective_directSumSymThree_car
  exact fun h ↦ not_borelReduces_car_eq
    ((spectrumBorelEmbeds_of_surjective hq).borelReduces.trans (borelReduces_eq_of_isTypeI h))

/-- **The spectrum of G₀**: [the spectrum of the full C*-algebra of the direct sum of countably many
copies of Sym(3) is isomorphic to that of the CAR algebra, with Borel lifts](goal). -/
theorem directSumSymThree_spectrumBorelEquiv_car :
    SpectrumBorelEquiv (MaximalGroupCStar directSumSymThree) CARAlgebra :=
  spectrumBorelEquiv_car_of_amenable directSumSymThree_amenable directSumSymThree_not_isTypeI

/-- **Representations of infinite dimension**: [the equivalence of the pure states of the CAR
algebra reduces to the unitary equivalence of the irreducible unitary representations of G₀ of
infinite dimension](goal). In particular, there are such representations, and their equivalence is
not smooth. -/
theorem car_borelReduces_directSumSymThree_infinite :
    BorelReduces (pureStateGNSEquivalent (A := CARAlgebra))
      (UnitaryDualEquivalentInfinite directSumSymThree) := by
  obtain ⟨q, hq⟩ := exists_surjective_directSumSymThree_car
  obtain ⟨d, hd⟩ := exists_dense_seq CARAlgebra
  let e := unitaryDualCodeEquiv directSumSymThree
  let j := e.symm ∘ gnsCodePullback q hq ∘ pureStateGNSCodeMap d hd
  have hj : Measurable j := e.symm.measurable.comp ((gnsCodePullback_measurable q hq).comp
    (measurable_pureStateGNSCodeMap d hd))
  have hdim (p) : (j p).1 = none := gnsIrreducibleCode_dimension_of_simple carAlgebra_simple
    carAlgebra_not_finiteDimensional (pureStateGNSCodeMap d hd p)
  refine ⟨fun p ↦ ⟨j p, hdim p⟩, hj.subtype_mk, fun p r ↦ ?_⟩
  change _ ↔ UnitaryDualEquivalent (j p) (j r)
  rw [unitaryDualCodeEquiv_equivalent_iff, pureStateGNSEquivalent_iff_codeUnitaryEquivalent d hd,
    ← gnsCodeUnitaryEquivalent_pullback_iff q hq]
  change _ ↔ GNSCodeUnitaryEquivalent (e (e.symm _)) (e (e.symm _))
  rw [e.apply_symm_apply, e.apply_symm_apply]
  rfl

/-- [The unitary equivalence of the irreducible representations of infinite dimension](goal) of [a
countable amenable group](hyp:hG) reduces to the equivalence of the pure states of the CAR
algebra. -/
theorem unitaryDual_infinite_borelReduces_car {G : Type} [Group G] [Countable G]
    (hG : DiscreteGroupAmenable G) :
    BorelReduces (UnitaryDualEquivalentInfinite G) (pureStateGNSEquivalent (A := CARAlgebra)) := by
  let _ := CStarAlgebra.spectralOrder (MaximalGroupCStar G)
  have := CStarAlgebra.spectralOrderedRing (MaximalGroupCStar G)
  obtain ⟨f, hf, hfQ⟩ := (unitaryDualEquivalent_borelReduces_pureState G).trans
    (borelReduces_car_of_nuclear hG.unitalApproximationProperty.contractive)
  exact ⟨fun ρ ↦ f ρ.val, hf.comp measurable_subtype_coe, fun ρ σ ↦ hfQ ρ.val σ.val⟩

end

end Papers.DixmierSpectra260926319v2.Certificate
