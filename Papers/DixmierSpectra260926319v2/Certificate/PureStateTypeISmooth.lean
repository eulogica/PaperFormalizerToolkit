module

public import Mathlib.Data.Rat.Denumerable
public import Papers.DixmierSpectra260926319v2.Certificate.PureStateGNSUnitization
public import Papers.DixmierSpectra260926319v2.Certificate.StrictBorelComparison
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.RepresentationNorm

/-!
# Pure states of a separable algebra of type I

In an algebra of type I, irreducible representations with the same kernel are equivalent. The
kernel is determined by the norms of the images of a dense sequence, and the pure states for which
such a norm is at most a given number form a closed set. The equivalence of pure states is
therefore classified by countably many Borel sets.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open TopologicalSpace
open Toolkit.Tricks.Analysis.Normed

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A]

local notation "Pure" => {f : WeakDual ℂ A // IsPureState f}

/-- The norm of an operator of the GNS representation is at most q if the inequality holds on
the orbit of a dense sequence, which is a condition on the values of the state. -/
theorem norm_pureStateGNS_le_iff {b : ℕ → A} (hb : DenseRange b) (f : Pure) (a : A) {q : ℝ}
    (hq : 0 ≤ q) : ‖(pureStateGNS f).rep.val.hom a‖ ≤ q ↔
      ∀ m, (f.val (star (a * b m) * (a * b m))).re ≤ q ^ 2 * (f.val (star (b m) * b m)).re := by
  let d := pureStateGNS f
  let π := d.rep.val
  have hval (x : A) : (f.val (star x * x)).re = ‖π.hom x d.vector‖ ^ 2 := by
    rw [← d.eval, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
    change (inner ℂ d.vector ((π.hom x).adjoint (π.hom x d.vector)) : ℂ).re = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hmul (m : ℕ) : π.hom (a * b m) d.vector = π.hom a (π.hom (b m) d.vector) := by
    rw [map_mul]
    rfl
  have key (m : ℕ) : (f.val (star (a * b m) * (a * b m))).re ≤
      q ^ 2 * (f.val (star (b m) * b m)).re ↔
        ‖π.hom a (π.hom (b m) d.vector)‖ ≤ q * ‖π.hom (b m) d.vector‖ := by
    rw [hval, hval, hmul, ← mul_pow, sq_le_sq₀ (norm_nonneg _) (by positivity)]
  simp_rw [key]
  constructor
  · intro h m
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound _ hq fun w => ?_
    have hclosed : IsClosed {w : π.H | ‖π.hom a w‖ ≤ q * ‖w‖} :=
      isClosed_le (π.hom a).continuous.norm (continuous_const.mul continuous_norm)
    have hdense : Dense (Set.range fun m => π.hom (b m) d.vector) := by
      -- The orbit of the cyclic vector is a subspace.
      let L : A →ₗ[ℂ] π.H :=
        { toFun := fun x => π.hom x d.vector
          map_add' := fun x y => by rw [map_add]; rfl
          map_smul' := fun r x => by rw [map_smul]; rfl }
      have h1 : DenseRange L := by
        have h2 := d.cyclic
        rw [show (Set.range fun x : A => d.rep.val.hom x d.vector) =
          (LinearMap.range L : Set π.H) from rfl, Submodule.span_eq] at h2
        exact h2
      have h2 : Continuous L :=
        (ContinuousLinearMap.apply ℂ π.H d.vector).continuous.comp π.continuous_hom
      exact h1.comp hb h2
    exact hclosed.closure_subset_iff.mpr (by rintro _ ⟨m, rfl⟩; exact h m) (hdense w)

/-- Equivalent pure states give operators of the same norm. -/
theorem norm_pureStateGNS_eq_of_equivalent {f g : Pure} (h : pureStateGNSEquivalent f g) (a : A) :
    ‖(pureStateGNS f).rep.val.hom a‖ = ‖(pureStateGNS g).rep.val.hom a‖ := by
  rw [HilbertRepresentation.norm_hom_eq_infDist_kernel,
    HilbertRepresentation.norm_hom_eq_infDist_kernel, UnitaryEquivalent.kernel_eq h]

/-- In an algebra of type I, pure states which give the same norms on a dense sequence are
equivalent. -/
theorem pureStateGNSEquivalent_of_norm_eq (hA : IsTypeI A) {b : ℕ → A} (hb : DenseRange b)
    {f g : Pure} (h : ∀ n, ‖(pureStateGNS f).rep.val.hom (b n)‖ =
      ‖(pureStateGNS g).rep.val.hom (b n)‖) : pureStateGNSEquivalent f g := by
  refine unitaryEquivalent_of_kernel_eq hA _ _ ?_
  have h1 : (fun a => ‖(pureStateGNS f).rep.val.hom a‖) =
      fun a => ‖(pureStateGNS g).rep.val.hom a‖ :=
    hb.equalizer (pureStateGNS f).rep.val.continuous_hom.norm
      (pureStateGNS g).rep.val.continuous_hom.norm (funext h)
  ext a
  rw [HilbertRepresentation.mem_kernel_iff, HilbertRepresentation.mem_kernel_iff,
    ← norm_eq_zero, ← norm_eq_zero (a := (pureStateGNS g).rep.val.hom a)]
  exact (congrFun h1 a).congr_left

/-- **Smoothness for type I**: the equivalence of the pure states of a separable C*-algebra of
type I is Borel reducible to equality on the Cantor space. -/
theorem borelReduces_eq_of_isTypeI [SeparableSpace A] [MeasurableSpace (WeakDual ℂ A)]
    [BorelSpace (WeakDual ℂ A)] (hA : IsTypeI A) :
    BorelReduces (pureStateGNSEquivalent (A := A)) (fun x y : ℕ → Bool => x = y) := by
  classical
  obtain ⟨b, hb⟩ := exists_dense_seq A
  let P : ℕ × ℚ → Pure → Prop := fun p f =>
    ‖(pureStateGNS f).rep.val.hom (b p.1)‖ ≤ |(p.2 : ℝ)|
  let e : ℕ × ℚ ≃ ℕ := Denumerable.eqv (ℕ × ℚ)
  have hP (p : ℕ × ℚ) : MeasurableSet {f | P p f} := by
    have h1 : {f : Pure | P p f} = ⋂ m, {f : Pure |
        (f.val (star (b p.1 * b m) * (b p.1 * b m))).re ≤
          |(p.2 : ℝ)| ^ 2 * (f.val (star (b m) * b m)).re} := by
      ext f
      rw [Set.mem_iInter]
      exact norm_pureStateGNS_le_iff hb f (b p.1) (abs_nonneg _)
    rw [h1]
    have heval (x : A) : Continuous fun f : Pure => (f.val x).re :=
      Complex.continuous_re.comp ((WeakDual.eval_continuous x).comp continuous_subtype_val)
    exact (isClosed_iInter fun m => isClosed_le (heval _)
      (continuous_const.mul (heval _))).measurableSet
  refine ⟨fun f n => decide (P (e.symm n) f), ?_, fun f g => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine measurable_pi_lambda _ fun n => measurable_to_bool ?_
    have h1 : (fun f : Pure => decide (P (e.symm n) f)) ⁻¹' {true} = {f | P (e.symm n) f} := by
      ext f
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq]
      exact Iff.rfl
    rw [h1]
    exact hP _
  · funext n
    simp only [P]
    rw [norm_pureStateGNS_eq_of_equivalent h]
  · refine pureStateGNSEquivalent_of_norm_eq hA hb fun n => ?_
    have h1 (q : ℚ) : P (n, q) f ↔ P (n, q) g := by
      have h2 := congrFun h (e (n, q))
      simp only [Equiv.symm_apply_apply] at h2
      exact decide_eq_decide.mp h2
    have h2 {f g : Pure} (h1 : ∀ q : ℚ, P (n, q) f → P (n, q) g) :
        ‖(pureStateGNS g).rep.val.hom (b n)‖ ≤ ‖(pureStateGNS f).rep.val.hom (b n)‖ := by
      by_contra! h3
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h3
      have hq0 : (0 : ℝ) ≤ q := (norm_nonneg _).trans hq1.le
      have h4 : ‖(pureStateGNS g).rep.val.hom (b n)‖ ≤ |(q : ℝ)| :=
        h1 q (hq1.le.trans (le_abs_self _))
      rw [abs_of_nonneg hq0] at h4
      exact absurd (hq2.trans_le h4) (lt_irrefl _)
    exact le_antisymm (h2 fun q => (h1 q).mpr) (h2 fun q => (h1 q).mp)

end Papers.DixmierSpectra260926319v2.Certificate
