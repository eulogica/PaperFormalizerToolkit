module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Permutations of the coordinates of a product probability space

Let ν be a probability measure on A and let e be a permutation of an index set ι. If for every
finite subset F of ι some power of e moves F off itself, then the permutation of the coordinates
given by e is an ergodic measure-preserving map of the product space. In particular, the shift by an
element g of infinite order of a group G is ergodic on the product of copies of A indexed by G. If A
has two points of equal mass, then almost no point is fixed by this shift.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.UnitaryCocycles

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal symmDiff

universe u v

/-- For [a measure-preserving map T of a probability space](hyp:hT) and [an algebra of sets that
generates the σ-algebra](hyp:h𝒜,hgen), if [every set in the algebra is independent of some iterated
preimage of itself](hyp:h), then [T is ergodic](goal). -/
theorem ergodic_of_exists_iterate_inter {X : Type u} [m : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ) {𝒜 : Set (Set X)}
    (h𝒜 : IsSetAlgebra 𝒜) (hgen : m = MeasurableSpace.generateFrom 𝒜)
    (h : ∀ A ∈ 𝒜, ∃ n : ℕ, μ.real (T^[n] ⁻¹' A ∩ A) = μ.real A * μ.real A) : Ergodic T μ := by
  refine ⟨hT, ⟨fun s hs hTs ↦ ?_⟩⟩
  have hd := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ h𝒜 hgen
  have hn (n : ℕ) : T^[n] ⁻¹' s = s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hTs]
  -- the measure of s is equal to its square
  have h1 : μ.real s = μ.real s * μ.real s := by
    refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
    obtain ⟨t, ht, hst⟩ := hd.approx s hs (measure_ne_top μ s) (ε / 4) (by positivity)
    have htm := hd.measurable t ht
    obtain ⟨n, hn1⟩ := h t ht
    have h2 : μ.real (s ∆ t) ≤ ε / 4 := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hst.le
    have h3 : |μ.real s - μ.real t| ≤ ε / 4 :=
      (abs_measureReal_sub_le_measureReal_symmDiff hs.nullMeasurableSet
        htm.nullMeasurableSet).trans h2
    have h4 : μ.real (s ∆ (T^[n] ⁻¹' t ∩ t)) ≤ ε / 4 + ε / 4 := by
      have h5 : s ∆ (T^[n] ⁻¹' t ∩ t) ⊆ T^[n] ⁻¹' (s ∆ t) ∪ s ∆ t := by
        rw [Set.preimage_symmDiff, hn]
        intro x hx
        simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at hx ⊢
        tauto
      refine (measureReal_mono h5).trans ((measureReal_union_le _ _).trans (add_le_add ?_ h2))
      rw [measureReal_def, (hT.iterate n).measure_preimage (hs.symmDiff htm).nullMeasurableSet]
      exact h2
    have h5 : |μ.real s - μ.real t * μ.real t| ≤ ε / 4 + ε / 4 := by
      rw [← hn1]
      exact (abs_measureReal_sub_le_measureReal_symmDiff hs.nullMeasurableSet
        ((htm.preimage (hT.iterate n).measurable).inter htm).nullMeasurableSet).trans h4
    have h6 : |μ.real t * μ.real t - μ.real s * μ.real s| ≤ ε / 4 + ε / 4 := by
      have h7 : μ.real t * μ.real t - μ.real s * μ.real s =
          (μ.real t + μ.real s) * -(μ.real s - μ.real t) := by ring
      rw [h7, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      calc (μ.real t + μ.real s) * |μ.real s - μ.real t| ≤ (1 + 1) * (ε / 4) := by
            gcongr
            · exact measureReal_le_one
            · exact measureReal_le_one
        _ = ε / 4 + ε / 4 := by ring
    calc |μ.real s - μ.real s * μ.real s| ≤ |μ.real s - μ.real t * μ.real t| +
          |μ.real t * μ.real t - μ.real s * μ.real s| := abs_sub_le _ _ _
      _ ≤ ε := by linarith
  have h2 : μ.real s = 0 ∨ μ.real s = 1 := by
    have h3 : μ.real s * (μ.real s - 1) = 0 := by rw [mul_sub, mul_one, ← h1, sub_self]
    exact (mul_eq_zero.mp h3).imp id sub_eq_zero.mp
  rw [eventuallyConst_set]
  rcases h2 with h2 | h2
  · exact .inr (measure_eq_zero_iff_ae_notMem.mp ((measureReal_eq_zero_iff).mp h2))
  · left
    refine (mem_ae_iff_prob_eq_one hs).mpr ?_
    rw [← ENNReal.toReal_eq_one_iff]
    exact h2

variable {ι : Type u} {A : Type v} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]

/-- [The permutation of the coordinates preserves the product measure](goal). -/
theorem measurePreserving_permute (e : ι ≃ ι) :
    MeasurePreserving (fun (p : ι → A) i ↦ p (e i)) (Measure.infinitePi fun _ : ι ↦ ν)
      (Measure.infinitePi fun _ : ι ↦ ν) := by
  refine ⟨by fun_prop, ?_⟩
  refine Eq.trans ?_ (Measure.infinitePi_map_piCongrLeft (X := fun _ : ι ↦ A) (fun _ ↦ ν) e.symm)
  congr 1
  ext p i
  exact (Equiv.piCongrLeft_apply_eq_cast (P := fun _ : ι ↦ A) (e := e.symm) p i).symm

omit [MeasurableSpace A] in
/-- [The iterates of a permutation of the coordinates](goal). -/
theorem iterate_permute (e : Equiv.Perm ι) (n : ℕ) :
    (fun (p : ι → A) i ↦ p (e i))^[n] = fun p i ↦ p ((e ^ n) i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ', ih]
    ext p i
    simp only [Function.comp_apply, pow_succ, Equiv.Perm.mul_apply]

/-- If [some power of a permutation of the index set moves each finite set off itself](hyp:h), then
[the permutation of the coordinates is ergodic](goal) for the product measure. -/
theorem ergodic_permute [DecidableEq ι] (e : Equiv.Perm ι)
    (h : ∀ F : Finset ι, ∃ n : ℕ, Disjoint (F.image (e ^ n)) F) :
    Ergodic (fun (p : ι → A) i ↦ p (e i)) (Measure.infinitePi fun _ : ι ↦ ν) := by
  refine ergodic_of_exists_iterate_inter (measurePreserving_permute ν e)
    isSetAlgebra_measurableCylinders generateFrom_measurableCylinders.symm
      fun s hs ↦ ?_
  obtain ⟨F, S, hS, rfl⟩ := (mem_measurableCylinders s).mp hs
  obtain ⟨n, hn⟩ := h F
  refine ⟨n, ?_⟩
  have h1 : IndepFun (fun (p : ι → A) (i : (F.image (e ^ n) : Finset ι)) ↦ p i)
      (fun (p : ι → A) (i : F) ↦ p i) (Measure.infinitePi fun _ : ι ↦ ν) :=
    iIndepFun.indepFun_finset _ _ hn
      (iIndepFun_infinitePi (P := fun _ : ι ↦ ν) (X := fun _ : ι ↦ (id : A → A))
        fun _ ↦ measurable_id) fun i ↦ measurable_pi_apply i
  let φ : ((F.image (e ^ n) : Finset ι) → A) → (F → A) := fun q i ↦
    q ⟨(e ^ n) i, Finset.mem_image_of_mem _ i.property⟩
  have hφ : Measurable φ := by fun_prop
  have h2 : (fun (p : ι → A) i ↦ p (e i))^[n] ⁻¹' cylinder F S =
      (fun (p : ι → A) (i : (F.image (e ^ n) : Finset ι)) ↦ p i) ⁻¹' (φ ⁻¹' S) := by
    rw [iterate_permute]
    rfl
  have h3 := h1.measure_inter_preimage_eq_mul _ _ (hφ hS) hS
  rw [← h2] at h3
  have h4 := ((measurePreserving_permute ν e).iterate n).measure_preimage
    (MeasurableSet.cylinder F hS).nullMeasurableSet
  rw [h4] at h3
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
  exact congrArg _ h3

/-- [If a permutation has infinite orbits](hyp:h), then [some power of it moves each finite set off
itself](goal). -/
theorem exists_disjoint_image_pow [DecidableEq ι] (e : Equiv.Perm ι)
    (h : ∀ i, Function.Injective fun n : ℕ ↦ (e ^ n) i) (F : Finset ι) :
    ∃ n : ℕ, Disjoint (F.image (e ^ n)) F := by
  have h1 : {n : ℕ | ∃ i ∈ F, (e ^ n) i ∈ F}.Finite := by
    have h2 : {n : ℕ | ∃ i ∈ F, (e ^ n) i ∈ F} = ⋃ i ∈ F, (fun n : ℕ ↦ (e ^ n) i) ⁻¹' F := by
      ext n
      simp
    rw [h2]
    exact F.finite_toSet.biUnion fun i _ ↦ F.finite_toSet.preimage (h i).injOn
  obtain ⟨n, hn⟩ := h1.exists_notMem
  refine ⟨n, Finset.disjoint_left.mpr fun j hj hj' ↦ hn ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  exact ⟨i, hi, hj'⟩

/-- If [a permutation e has infinite orbits](hyp:h), then [almost no point of the product space is
fixed by the permutation of the coordinates](goal), for [a set of measure strictly between 0 and
1](hyp:hB,h0,h1). -/
theorem ae_permute_ne [Nonempty ι] (e : Equiv.Perm ι)
    (h : ∀ i, Function.Injective fun n : ℕ ↦ (e ^ n) i) {B : Set A} (hB : MeasurableSet B)
    (h0 : ν B ≠ 0) (h1 : ν Bᶜ ≠ 0) [MeasurableEq A] [Countable ι] :
    ∀ᵐ p ∂(Measure.infinitePi fun _ : ι ↦ ν), (fun i ↦ p (e i)) ≠ p := by
  classical
  let P := Measure.infinitePi fun _ : ι ↦ ν
  let T : (ι → A) → ι → A := fun p i ↦ p (e i)
  have hE : Ergodic T P := ergodic_permute ν e (exists_disjoint_image_pow e h)
  let i₀ : ι := Classical.arbitrary ι
  let Z : Set (ι → A) := {p | T p = p}
  have hZ : MeasurableSet Z := by
    have h2 : Z = ⋂ i, {p : ι → A | p (e i) = p i} := by
      ext p
      simp only [Z, T, Set.mem_ofPred_eq, Set.mem_iInter, funext_iff]
    rw [h2]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_eq_fun (measurable_pi_apply (e i)) (measurable_pi_apply i)
  -- the fixed points with first coordinate in a set C form an invariant set
  have h2 (C : Set A) (hC : MeasurableSet C) (hC0 : ν Cᶜ ≠ 0) :
      P (Z ∩ (fun p ↦ p i₀) ⁻¹' C) = 0 := by
    have hm : MeasurableSet (Z ∩ (fun p : ι → A ↦ p i₀) ⁻¹' C) :=
      hZ.inter (measurable_pi_apply i₀ hC)
    have h3 : T ⁻¹' (Z ∩ (fun p ↦ p i₀) ⁻¹' C) = Z ∩ (fun p ↦ p i₀) ⁻¹' C := by
      ext p
      constructor
      · rintro ⟨h4, h5⟩
        have h6 : T p = p := by
          funext i
          have h7 := congrFun h4 (e.symm i)
          change p (e (e (e.symm i))) = p (e (e.symm i)) at h7
          rwa [e.apply_symm_apply] at h7
        refine ⟨h6, ?_⟩
        rw [Set.mem_preimage] at h5 ⊢
        rwa [h6] at h5
      · rintro ⟨h4, h5⟩
        have h6 : T p = p := h4
        rw [Set.mem_preimage, h6]
        exact ⟨h4, h5⟩
    rcases hE.measure_self_or_compl_eq_zero hm h3 with h4 | h4
    · exact h4
    · refine absurd ?_ hC0
      have h5 : ν Cᶜ = P ((fun p ↦ p i₀) ⁻¹' Cᶜ) :=
        ((measurePreserving_eval_infinitePi (fun _ : ι ↦ ν) i₀).measure_preimage
          hC.compl.nullMeasurableSet).symm
      rw [h5]
      exact measure_mono_null (fun p hp (hp' : p ∈ Z ∩ (fun p ↦ p i₀) ⁻¹' C) ↦ hp hp'.2) h4
  rw [ae_iff]
  simp only [not_not]
  refine measure_mono_null (fun p hp ↦ ?_)
    (measure_union_null (h2 B hB h1) (h2 Bᶜ hB.compl (by rwa [compl_compl])))
  by_cases h3 : p i₀ ∈ B
  · exact .inl ⟨hp, h3⟩
  · exact .inr ⟨hp, h3⟩

end Toolkit.Foundations.Operator.UnitaryCocycles
