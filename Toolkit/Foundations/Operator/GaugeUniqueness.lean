module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Toolkit.Foundations.Operator.CreationSystem

/-!
# Gauge-invariant uniqueness for creation systems

Let (M, S) be a creation system which generates the unital C*-algebra B, and let F be a
*-homomorphism from B to a C*-algebra. Suppose that some projection P in the target commutes with
F(M), is annihilated by the operators F(S(u))*, and separates M, in the sense that F(m) P = 0 only
for m = 0. Then F is injective on the closure of every step of the core, and so on the core. If the
circle acts on B by *-homomorphisms which fix M and multiply S(u) by the element of the circle, and
if these maps preserve the kernel of F, then F is injective.

This is a form of the gauge-invariant uniqueness theorem for Toeplitz algebras of C*-correspondences
(T. Katsura, *On C*-algebras associated with C*-correspondences*, J. Funct. Anal. 217 (2004),
Theorem 6.2), with a short proof. On the core, the proof is by induction: if F(x) = 0 and x is in
the closure of the step n + 1, then the component of x in M vanishes, so x is a limit of elements of
S(L) B S(L)*, and all S(u)* x S(v) vanish by the induction hypothesis. -/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open Set Filter MeasureTheory
open scoped CStarAlgebra Topology

variable {B L Q : Type*} [CStarAlgebra B] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [CStarAlgebra Q] {M : StarSubalgebra ℂ B} {S : L →ₗ[ℂ] B}

/-- Vacuum projection for a *-homomorphism F: a projection commuting with F(M), annihilated by the
operators F(S(u))*, which separates the elements of M. -/
structure IsVacuumProjection (M : StarSubalgebra ℂ B) (S : L →ₗ[ℂ] B) (F : B →⋆ₐ[ℂ] Q) (P : Q) :
    Prop where
  isStarProjection : IsStarProjection P
  commute (m : B) (hm : m ∈ M) : Commute (F m) P
  creation (u : L) : F (star (S u)) * P = 0
  separates (m : B) (hm : m ∈ M) : F m * P = 0 → m = 0

namespace CreationSystem

variable {F : B →⋆ₐ[ℂ] Q} {P : Q}

/-- For [a vacuum projection P](hyp:hP), [the *-homomorphism m ↦ F(m) P on the coefficients](goal).
-/
def vacuumCompression (hP : IsVacuumProjection M S F P) : M →⋆ₙₐ[ℂ] Q where
  toFun m := F m * P
  map_smul' c m := by simp
  map_zero' := by simp
  map_add' a b := by simp [add_mul]
  map_mul' a b := by
    change F (a * b) * P = F a * P * (F b * P)
    rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc P, ← (hP.commute b b.2).eq, mul_assoc,
      hP.isStarProjection.isIdempotentElem.eq]
  map_star' a := by
    change F (star (a : B)) * P = star (F a * P)
    rw [star_mul, hP.isStarProjection.isSelfAdjoint.star_eq, ← map_star,
      (hP.commute _ (star_mem a.2)).eq]

/-- [The compression to the vacuum is injective on the coefficients](goal). -/
lemma vacuumCompression_injective (hP : IsVacuumProjection M S F P) :
    Function.Injective (vacuumCompression hP) :=
  (injective_iff_map_eq_zero _).mpr fun a ha ↦ Subtype.ext (hP.separates a a.2 ha)

/-- [The compression to the vacuum is isometric on the coefficients](goal). -/
lemma norm_coeff_mul_vacuum (hP : IsVacuumProjection M S F P) (hM : IsClosed (M : Set B)) {m : B}
    (hm : m ∈ M) : ‖F m * P‖ = ‖m‖ := by
  have : IsClosed (M : Set B) := hM
  exact (NonUnitalStarAlgHom.isometry _ (vacuumCompression_injective hP)).norm_map_of_map_zero
    (map_zero (vacuumCompression hP)) ⟨m, hm⟩

lemma map_sandwich_mul_vacuum (hP : IsVacuumProjection M S F P) {N : Submodule ℂ B} {s : B}
    (hs : s ∈ sandwich S N) : F s * P = 0 := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, v, y, -, rfl⟩ := hx
    rw [map_mul, mul_assoc, hP.creation, mul_zero]
  | zero => rw [map_zero, zero_mul]
  | add x y _ _ hx hy => rw [map_add, add_mul, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, smul_mul_assoc, hx, smul_zero]

/-- An element x with [S(u)* x S(v) = 0 for all u, v](hyp:h0) [in the closed span of the products
S(u) y S(v)*](hyp:hx) is [zero](goal). -/
lemma eq_zero_of_mem_closure_sandwich {x : B}
    (hx : x ∈ closure (sandwich S (⊤ : Submodule ℂ B) : Set B))
    (h0 : ∀ u v, star (S u) * x * S v = 0) : x = 0 := by
  have h1 (s s' : B) (hs : s ∈ sandwich S (⊤ : Submodule ℂ B))
      (hs' : s' ∈ sandwich S (⊤ : Submodule ℂ B)) : star s * x * star s' = 0 := by
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨u, v, y, -, rfl⟩ := hs
      induction hs' using Submodule.span_induction with
      | mem s' hs' =>
        obtain ⟨u', v', y', -, rfl⟩ := hs'
        have h2 : star (S u * y * star (S v)) * x * star (S u' * y' * star (S v')) =
            S v * star y * (star (S u) * x * S v') * star y' * star (S u') := by
          simp only [star_mul, star_star, mul_assoc]
        rw [h2, h0, mul_zero, zero_mul, zero_mul]
      | zero => rw [star_zero, mul_zero]
      | add a b _ _ ha hb => rw [star_add, mul_add, ha, hb, add_zero]
      | smul c a _ ha => rw [star_smul, mul_smul_comm, ha, smul_zero]
    | zero => rw [star_zero, zero_mul, zero_mul]
    | add a b _ _ ha hb => rw [star_add, add_mul, add_mul, ha, hb, add_zero]
    | smul c a _ ha => rw [star_smul, smul_mul_assoc, smul_mul_assoc, ha, smul_zero]
  have h2 (s' : B) (hs' : s' ∈ sandwich S (⊤ : Submodule ℂ B)) : star x * x * star s' = 0 :=
    closure_minimal (s := (sandwich S (⊤ : Submodule ℂ B) : Set B))
      (t := {s | star s * x * star s' = 0}) (fun s hs ↦ h1 s s' hs hs')
      (isClosed_eq (by fun_prop) continuous_const) hx
  have h3 : star x * x * star x = 0 :=
    closure_minimal (s := (sandwich S (⊤ : Submodule ℂ B) : Set B))
      (t := {s' | star x * x * star s' = 0}) (fun s' hs' ↦ h2 s' hs')
      (isClosed_eq (by fun_prop) continuous_const) hx
  have h4 : star x * x = 0 := by
    refine (CStarRing.star_mul_self_eq_zero_iff (star x * x)).mp ?_
    rw [star_mul, star_star, ← mul_assoc, h3, zero_mul]
  exact (CStarRing.star_mul_self_eq_zero_iff x).mp h4

/-- **Injectivity on the steps of the core**: [a *-homomorphism with a vacuum projection](hyp:hP)
[takes no element of the closure of a step of the core to zero, except zero](goal). -/
lemma eq_zero_of_mem_closure_core (h : IsCreationSystem M S) (hP : IsVacuumProjection M S F P)
    (hM : IsClosed (M : Set B)) (n : ℕ) {x : B} (hx : x ∈ closure (core M S n : Set B))
    (hF : F x = 0) : x = 0 := by
  have hF1 (y : B) : ‖F y‖ ≤ ‖y‖ := NonUnitalStarAlgHom.norm_apply_le F y
  induction n generalizing x with
  | zero =>
    have hx' : x ∈ M := (hM.closure_eq ▸ hx : x ∈ (M : Set B))
    exact hP.separates x hx' (by rw [hF, zero_mul])
  | succ n ih =>
    have hP1 : ‖P‖ ≤ 1 := hP.isStarProjection.norm_le
    -- The component of `x` in the coefficients is zero.
    have h1 : x ∈ closure (sandwich S (core M S n) : Set B) := by
      refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
      obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
      obtain ⟨m, hm, s, hs, rfl⟩ := Submodule.mem_sup.mp hy
      refine ⟨s, hs, ?_⟩
      rw [dist_eq_norm] at hxy ⊢
      have h2 : ‖m‖ ≤ ‖x - (m + s)‖ := by
        rw [← norm_coeff_mul_vacuum hP hM hm]
        have h3 : F m * P = -(F (x - (m + s)) * P) := by
          rw [map_sub, map_add, hF, zero_sub, neg_mul, neg_neg, add_mul,
            map_sandwich_mul_vacuum hP hs, add_zero]
        rw [h3, norm_neg]
        calc ‖F (x - (m + s)) * P‖ ≤ ‖F (x - (m + s))‖ * ‖P‖ := norm_mul_le _ _
          _ ≤ ‖x - (m + s)‖ * 1 := by gcongr; exact hF1 _
          _ = _ := mul_one _
      calc ‖x - s‖ = ‖(x - (m + s)) + m‖ := by congr 1; abel
        _ ≤ ‖x - (m + s)‖ + ‖m‖ := norm_add_le _ _
        _ < ε := by linarith
    refine eq_zero_of_mem_closure_sandwich (S := S)
      (closure_mono (sandwich_mono le_top) h1) fun u v ↦ ?_
    refine ih ?_ (by rw [map_mul, map_mul, hF, mul_zero, zero_mul])
    refine map_mem_closure (f := fun y ↦ star (S u) * y * S v) (by fun_prop) h1 fun s hs ↦ ?_
    refine mul_mul_mem_of_mem_span ?_ hs
    rintro _ ⟨u', v', y, hy, rfl⟩
    have h2 : star (S u) * (S u' * y * star (S v')) * S v =
        (star (S u) * S u') * y * (star (S v') * S v) := by noncomm_ring
    rw [h2, h.star_mul, h.star_mul, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hy)

/-- [A *-homomorphism with a vacuum projection is isometric on the core](goal). -/
lemma norm_map_of_mem_closure_iUnion_core (h : IsCreationSystem M S)
    (hP : IsVacuumProjection M S F P) (hM : IsClosed (M : Set B)) {x : B}
    (hx : x ∈ closure (⋃ n, (core M S n : Set B))) : ‖F x‖ = ‖x‖ := by
  have hFc : Continuous F := map_continuous F
  refine closure_minimal (s := ⋃ n, (core M S n : Set B)) (t := {x | ‖F x‖ = ‖x‖}) ?_
    (isClosed_eq hFc.norm continuous_norm) hx
  refine iUnion_subset fun n x hx ↦ ?_
  let C : StarSubalgebra ℂ B := (coreAlgebra h n).topologicalClosure
  have : IsClosed (C : Set B) := StarSubalgebra.isClosed_topologicalClosure _
  let G : C →⋆ₐ[ℂ] Q := F.comp C.subtype
  have hG : Function.Injective G := by
    refine (injective_iff_map_eq_zero G).mpr fun a ha ↦ Subtype.ext ?_
    exact eq_zero_of_mem_closure_core h hP hM n a.2 ha
  exact (NonUnitalStarAlgHom.isometry G hG).norm_map_of_map_zero (map_zero G)
    ⟨x, StarSubalgebra.le_topologicalClosure _ hx⟩

end CreationSystem

/-! ### Averaging over the circle -/

/-- If [a continuous function](hyp:hg) [with values in the positive elements of a
C*-algebra](hyp:h0) [has integral zero over an interval starting at 0](hyp:hT,h), then [it vanishes
at 0](goal). -/
lemma eq_zero_of_intervalIntegral_eq_zero [PartialOrder B] [StarOrderedRing B] {g : ℝ → B}
    (hg : Continuous g) (h0 : ∀ t, 0 ≤ g t) {T : ℝ} (hT : 0 < T) (h : ∫ t in (0 : ℝ)..T, g t = 0) :
    g 0 = 0 := by
  have hi (a b : ℝ) : IntervalIntegrable g volume a b := hg.intervalIntegrable a b
  have h1 (s : ℝ) (hs : 0 < s) (hs' : s < T) : ∫ t in (0 : ℝ)..s, g t = 0 := by
    have h2 : 0 ≤ ∫ t in (0 : ℝ)..s, g t := by
      rw [intervalIntegral.integral_of_le hs.le]
      exact integral_nonneg h0
    have h3 : 0 ≤ ∫ t in s..T, g t := by
      rw [intervalIntegral.integral_of_le hs'.le]
      exact integral_nonneg h0
    have h4 := intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s T)
    rw [h] at h4
    exact le_antisymm (by rw [eq_neg_of_add_eq_zero_left h4]; exact neg_nonpos.mpr h3) h2
  have h5 (s : ℝ) (hs : s ∈ Ioo 0 T) : g s = 0 := by
    have h6 : HasDerivAt (fun s ↦ ∫ t in (0 : ℝ)..s, g t) (g s) s :=
      hg.integral_hasStrictDerivAt 0 s |>.hasDerivAt
    have h7 : (fun s ↦ ∫ t in (0 : ℝ)..s, g t) =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr using h1 r hr.1 hr.2
    exact h6.unique ((hasDerivAt_const s (0 : B)).congr_of_eventuallyEq h7)
  have h8 : (0 : ℝ) ∈ closure (Ioo 0 T) := by
    rw [closure_Ioo hT.ne]
    exact left_mem_Icc.mpr hT.le
  exact closure_minimal (t := {s | g s = 0}) h5 (isClosed_eq hg continuous_const) h8

/-- The integral of exp(i(n-k)t) over a period. -/
lemma integral_circle_pow (n k : ℕ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
        ((Circle.exp t : ℂ) ^ n * (starRingEnd ℂ) (Circle.exp t : ℂ) ^ k) =
      if n = k then (2 * Real.pi : ℂ) else 0 := by
  have h1 (t : ℝ) : ((Circle.exp t : ℂ) ^ n * (starRingEnd ℂ) (Circle.exp t : ℂ) ^ k) =
      Complex.exp ((((n : ℂ) - k) * Complex.I) * t) := by
    rw [Circle.coe_exp, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  simp_rw [h1]
  split_ifs with hnk
  · subst hnk
    simp
  · have hc : ((n : ℂ) - k) * Complex.I ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hnk)) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have h2 : Complex.exp (((n : ℂ) - k) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨(n : ℤ) - k, by push_cast; ring⟩
    rw [h2]
    simp

namespace CreationSystem

variable {F : B →⋆ₐ[ℂ] Q} {P : Q}

lemma gauge_col {γ : Circle → B →⋆ₐ[ℂ] B} (hγM : ∀ z, ∀ m ∈ M, γ z m = m)
    (hγS : ∀ z u, γ z (S u) = (z : ℂ) • S u) (z : Circle) {n : ℕ} {r : B} (hr : r ∈ col M S n) :
    γ z r = (z : ℂ) ^ n • r := by
  induction n generalizing r with
  | zero => rw [hγM z r hr, pow_zero, one_smul]
  | succ n ih =>
    induction hr using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, r, hr, rfl⟩ := hx
      rw [map_mul, hγS, ih hr, smul_mul_smul_comm, pow_succ']
    | zero => rw [map_zero, smul_zero]
    | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
    | smul c x _ hx => rw [map_smul, hx, smul_comm]

/-- **Gauge-invariant uniqueness**: let [(M, S) be a creation system](hyp:h) [generating the
C*-algebra B](hyp:hd), with [M closed](hyp:hM), and let F be a *-homomorphism on B with [a vacuum
projection](hyp:hP). If [the maps γ(z), for z in the circle, are *-homomorphisms which fix M and
multiply the creation operators by z](hyp:hγM,hγS), and [preserve the kernel of F](hyp:hγF), then [F
is injective](goal). -/
theorem injective_of_gauge (h : IsCreationSystem M S) (hP : IsVacuumProjection M S F P)
    (hM : IsClosed (M : Set B))
    (hd : Dense (StarAlgebra.adjoin ℂ ((M : Set B) ∪ Set.range S) : Set B))
    {γ : Circle → B →⋆ₐ[ℂ] B} (hγM : ∀ z, ∀ m ∈ M, γ z m = m)
    (hγS : ∀ z u, γ z (S u) = (z : ℂ) • S u) (hγF : ∀ z x, F x = 0 → F (γ z x) = 0) :
    Function.Injective F := by
  let _ := CStarAlgebra.spectralOrder B
  have _ := CStarAlgebra.spectralOrderedRing B
  have hγ1 (z : Circle) (y : B) : ‖γ z y‖ ≤ ‖y‖ := NonUnitalStarAlgHom.norm_apply_le (γ z) y
  have hd' : Dense (words M S : Set B) := hd.mono fun x hx ↦ adjoin_le_words h hx
  -- The action on the products of columns.
  have hword (z : Circle) {n k : ℕ} {r s : B} (hr : r ∈ col M S n) (hs : s ∈ col M S k) :
      γ z (r * star s) = ((z : ℂ) ^ n * (starRingEnd ℂ) (z : ℂ) ^ k) • (r * star s) := by
    rw [map_mul, map_star, gauge_col hγM hγS z hr, gauge_col hγM hγS z hs, star_smul,
      smul_mul_smul_comm, star_pow]
    rfl
  -- The action is continuous.
  have hcont (y : B) : Continuous fun z ↦ γ z y := by
    refine closure_minimal (s := (words M S : Set B)) (t := {y | Continuous fun z ↦ γ z y})
      (fun y hy ↦ ?_) ?_ (hd' y)
    · change Continuous fun z ↦ γ z y
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨n, k, r, hr, s, hs, rfl⟩ := hx
        simp_rw [hword _ hr hs]
        fun_prop
      | zero => simp only [map_zero]; exact continuous_const
      | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
      | smul c x _ hx => simp only [map_smul]; exact hx.const_smul c
    · refine isClosed_of_closure_subset fun y hy ↦ ?_
      refine continuous_of_uniform_approx_of_continuous fun U hU ↦ ?_
      obtain ⟨ε, hε, hU⟩ := Metric.mem_uniformity_dist.mp hU
      obtain ⟨y', hy', hyy'⟩ := Metric.mem_closure_iff.mp hy ε hε
      refine ⟨fun z ↦ γ z y', hy', fun z ↦ hU ?_⟩
      rw [dist_eq_norm, ← map_sub]
      exact (hγ1 z _).trans_lt (by rwa [← dist_eq_norm])
  have hcont' (y : B) : Continuous fun t : ℝ ↦ γ (Circle.exp t) y :=
    (hcont y).comp Circle.exp.continuous
  -- The average lies in the core.
  let E : B → B := fun y ↦ ∫ t in (0 : ℝ)..(2 * Real.pi), γ (Circle.exp t) y
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hEadd (x y : B) : E (x + y) = E x + E y := by
    simp only [E, map_add]
    exact intervalIntegral.integral_add ((hcont' x).intervalIntegrable _ _)
      ((hcont' y).intervalIntegrable _ _)
  have hEsmul (c : ℂ) (x : B) : E (c • x) = c • E x := by
    simp only [E, map_smul]
    exact intervalIntegral.integral_smul c _
  have hEsub (x y : B) : ‖E x - E y‖ ≤ ‖x - y‖ * (2 * Real.pi) := by
    have h1 : E x - E y = ∫ t in (0 : ℝ)..(2 * Real.pi), γ (Circle.exp t) (x - y) := by
      simp only [E, map_sub]
      exact (intervalIntegral.integral_sub ((hcont' x).intervalIntegrable _ _)
        ((hcont' y).intervalIntegrable _ _)).symm
    rw [h1]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ hγ1 _ _).trans_eq ?_
    rw [sub_zero, abs_of_pos hπ]
  have hEcont : Continuous E := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ hEsub y x) ?_
    have h1 : Tendsto (fun y : B ↦ ‖y - x‖ * (2 * Real.pi)) (𝓝 x) (𝓝 (‖x - x‖ * (2 * Real.pi))) :=
      (by fun_prop : Continuous fun y : B ↦ ‖y - x‖ * (2 * Real.pi)).tendsto x
    simpa using h1
  let U : Submodule ℂ B := ⨆ n, core M S n
  have hU : (U : Set B) = ⋃ n, (core M S n : Set B) :=
    Submodule.coe_iSup_of_directed _ core_mono.directed_le
  have hEcore (y : B) : E y ∈ closure (⋃ n, (core M S n : Set B)) := by
    rw [← hU]
    refine map_mem_closure hEcont (hd' y) fun y hy ↦ ?_
    change E y ∈ U
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, k, r, hr, s, hs, rfl⟩ := hx
      have h1 : E (r * star s) = (if n = k then (2 * Real.pi : ℂ) else 0) • (r * star s) := by
        simp only [E, hword _ hr hs]
        rw [intervalIntegral.integral_smul_const, integral_circle_pow]
      rw [h1]
      split_ifs with hnk
      · subst hnk
        exact U.smul_mem _ (Submodule.mem_iSup_of_mem n (col_mul_star_mem_core hr hs))
      · rw [zero_smul]
        exact U.zero_mem
    | zero =>
      have h1 := hEsmul 0 0
      rw [zero_smul, zero_smul] at h1
      rw [h1]
      exact U.zero_mem
    | add x y _ _ hx hy => rw [hEadd]; exact U.add_mem hx hy
    | smul c x _ hx => rw [hEsmul]; exact U.smul_mem c hx
  -- The kernel of `F` is zero.
  refine (injective_iff_map_eq_zero F).mpr fun x hx ↦ ?_
  have hy : F (star x * x) = 0 := by rw [map_mul, hx, mul_zero]
  have h1 : F (E (star x * x)) = 0 := by
    have h2 : F (E (star x * x)) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), F (γ (Circle.exp t) (star x * x)) := by
      let F' : B →L[ℂ] Q := ⟨F.toAlgHom.toLinearMap, map_continuous F⟩
      exact (F'.intervalIntegral_comp_comm ((hcont' _).intervalIntegrable _ _)).symm
    rw [h2]
    simp only [hγF _ _ hy, intervalIntegral.integral_zero]
  have h3 : E (star x * x) = 0 := by
    rw [← norm_eq_zero, ← norm_map_of_mem_closure_iUnion_core h hP hM (hEcore _), h1, norm_zero]
  have h4 := eq_zero_of_intervalIntegral_eq_zero (hcont' (star x * x))
    (fun t ↦ by rw [map_mul, map_star]; exact star_mul_self_nonneg _) hπ h3
  have h5 : γ 1 (star x * x) = star x * x := by
    refine closure_minimal (s := (words M S : Set B)) (t := {y | γ 1 y = y}) (fun y hy ↦ ?_)
      (isClosed_eq (map_continuous (γ 1)) continuous_id) (hd' _)
    change γ 1 y = y
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, k, r, hr, s, hs, rfl⟩ := hx
      rw [hword _ hr hs]
      simp
    | zero => rw [map_zero]
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul c x _ hx => rw [map_smul, hx]
  rw [Circle.exp_zero, h5] at h4
  exact (CStarRing.star_mul_self_eq_zero_iff x).mp h4

end CreationSystem

end Toolkit.Foundations.Operator
