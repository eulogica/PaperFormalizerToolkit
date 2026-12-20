module
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyLinearAlgebra
public import Mathlib.Analysis.SpecificLimits.Basic
/-! # First-family coordinate geometry

A nonzero lambda restriction on the current kernel supplies a zero coordinate whose perturbation
cuts the kernel by one hyperplane. Rank-nullity gives the exact successor codimension. Continuous
coordinate perturbations yield actual convergent successor-rank sequences. Persistence of nonzero
coordinates proves the local lower-semicontinuity of codimension. No dual-space rank is assumed.
-/
@[expose] public section
namespace Papers.PedersenFellMooreRanks
open Set

/-- In a finite-dimensional vector space over a field, if [the linear functional l is
nonzero at some vector of the subspace K](hyp:hl), then [intersecting K with the kernel
of l increases the dimension of the quotient by exactly one](goal). -/
lemma finrank_quotient_inf_ker_eq_add_one
    {R V : Type*} [Field R] [AddCommGroup V] [Module R V] [FiniteDimensional R V]
    (K : Submodule R V) (l : V →ₗ[R] R)
    (hl : ∃ ξ ∈ K, l ξ ≠ 0) :
    Module.finrank R (V ⧸ (K ⊓ l.ker)) = Module.finrank R (V ⧸ K) + 1 := by
  classical
  let L : K →ₗ[R] R := l.domRestrict K
  let e : ↥(K ⊓ l.ker) ≃ₗ[R] ↥L.ker := {
    toFun ξ := ⟨⟨ξ.1, ξ.2.1⟩, ξ.2.2⟩
    invFun ξ := ⟨ξ.1.1, ξ.1.2, ξ.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hpos : 0 < Module.finrank R L.range := by
    obtain ⟨ξ, hξK, hξ⟩ := hl
    apply (Module.finrank_pos_iff_exists_ne_zero).2
    refine ⟨⟨l ξ, ⟨⟨ξ, hξK⟩, rfl⟩⟩, ?_⟩
    intro hz
    exact hξ (congrArg Subtype.val hz)
  have hup : Module.finrank R L.range ≤ 1 := by
    simpa using Submodule.finrank_le L.range
  have hr : Module.finrank R L.range = 1 := by omega
  have hnull := LinearMap.finrank_range_add_finrank_ker L
  have hqK := K.finrank_quotient_add_finrank
  have hqI := (K ⊓ l.ker).finrank_quotient_add_finrank
  have he := e.finrank_eq
  omega




/-- For [a coordinate count k](hyp:k), [a nonzero complex vector x with k coordinates](hyp:x),
[a coordinate j](hyp:j) [at which x is zero](hyp:hj), and [a complex value ε](hyp:ε),
the [coordinate perturbation](goal) replaces coordinate j of x by ε and retains all
other coordinates, producing a vector that is still nonzero. -/
noncomputable def perturbCoordinateNonzero (k : ℕ)
    (x : {x : Fin k → ℂ // x ≠ 0}) (j : Fin k) (hj : x.1 j = 0) (ε : ℂ) :
    {y : Fin k → ℂ // y ≠ 0} :=
  ⟨Function.update x.1 j ε, by
    intro hy
    apply x.2
    funext i
    by_cases hij : i = j
    · simpa only [hij, Pi.zero_apply] using hj
    · have hval := congrFun hy i
      simpa only [Function.update_of_ne hij, Pi.zero_apply] using hval⟩

variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "P" => firstFamilyPrime m k h p hp hpk r hr
local notation "N" => FirstFamilyVectorGroup m k h p hp hpk r hr
local notation "stK" => firstFamilyStabilizerKernel m k h p hp hpk r hr
local notation "rc" => firstFamilyCodimension m k h p hp hpk r hr
local notation "lam" => firstFamilyLambda m k h p hp hpk r hr

/-- For [nonzero complex vectors x and y with k coordinates](hyp:x,y),
if [every nonzero coordinate of x is also nonzero in y](hyp:hxy),
then [the stabilizer kernel of y is contained in that of x](goal). -/
lemma firstFamilyStabilizerKernel_support_mono
    (x y : {x : Fin k → ℂ // x ≠ 0})
    (hxy : ∀ i, x.1 i ≠ 0 → y.1 i ≠ 0) : stK y ≤ stK x := by
  intro n hn
  simp only [firstFamilyStabilizerKernel, Submodule.mem_iInf, LinearMap.mem_ker] at hn ⊢
  exact fun i hi ↦ hn i (hxy i hi)

/-- For [nonzero complex vectors x and y with k coordinates](hyp:x,y),
if [every nonzero coordinate of x stays nonzero in y](hyp:hxy),
then [the first-family codimension of x is at most that of y](goal). -/
lemma firstFamilyCodimension_support_mono
    (x y : {x : Fin k → ℂ // x ≠ 0})
    (hxy : ∀ i, x.1 i ≠ 0 → y.1 i ≠ 0) : rc x ≤ rc y := by
  have hdim := Submodule.finrank_mono
    (firstFamilyStabilizerKernel_support_mono m k h p hp hpk r hr x y hxy)
  have hx := (stK x).finrank_quotient_add_finrank
  have hy := (stK y).finrank_quotient_add_finrank
  change Module.finrank (ZMod P) (N ⧸ stK x) ≤ Module.finrank (ZMod P) (N ⧸ stK y)
  omega

/-- For [a nonzero complex vector x with k coordinates](hyp:x), [a coordinate j](hyp:j),
and [a complex replacement value ε](hyp:ε), if [coordinate j of x is zero](hyp:hj)
and [ε is nonzero](hyp:hε),
then [replacing that coordinate by ε changes the stabilizer kernel to the intersection
of its original value with the kernel of the j-th lambda functional](goal). -/
lemma firstFamilyStabilizerKernel_perturb
    (x : {x : Fin k → ℂ // x ≠ 0}) (j : Fin k) (hj : x.1 j = 0)
    (ε : ℂ) (hε : ε ≠ 0) :
    stK (perturbCoordinateNonzero k x j hj ε) = stK x ⊓ (lam (j.1 : ℤ)).ker := by
  ext n
  simp only [firstFamilyStabilizerKernel, Submodule.mem_iInf, Submodule.mem_inf,
    LinearMap.mem_ker]
  constructor
  · intro hn
    constructor
    · intro i hi
      apply hn i
      change Function.update x.1 j ε i ≠ 0
      have hij : i ≠ j := by intro he; subst i; exact hi hj
      simpa only [Function.update_of_ne hij] using hi
    · apply hn j
      change Function.update x.1 j ε j ≠ 0
      simpa only [Function.update_self] using hε
  · rintro ⟨hn, hjn⟩ i hi
    by_cases hij : i = j
    · simpa only [hij, Pi.zero_apply] using hjn
    · apply hn i
      change Function.update x.1 j ε i ≠ 0 at hi
      simpa only [Function.update_of_ne hij] using hi

/-- For [a nonzero complex vector x with k coordinates](hyp:x),
if [the codimension of x is less than m](hyp:hx), then
[some zero coordinate of x has the property that replacing it by any nonzero complex
number increases the codimension by exactly one](goal). -/
lemma firstFamily_exists_coordinate_rank_increase
    (x : {x : Fin k → ℂ // x ≠ 0}) (hx : rc x < m) :
    ∃ (j : Fin k) (hj : x.1 j = 0), ∀ ε : ℂ, ε ≠ 0 →
      rc (perturbCoordinateNonzero k x j hj ε) = rc x + 1 := by
  have hKne : stK x ≠ ⊥ := by
    intro he
    have hd : rc x = m := by
      change Module.finrank (ZMod P) (N ⧸ stK x) = m
      rw [he, Submodule.finrank_quotient]
      simp [FirstFamilyVectorGroup]
    omega
  obtain ⟨n, hn, hnne⟩ := (stK x).ne_bot_iff.mp hKne
  have hsome : ∃ j : Fin k, lam (j.1 : ℤ) n ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hnne (firstFamilyLambda_common_kernel m k h p hp hpk r hr n hh)
  obtain ⟨j, hjn⟩ := hsome
  have hj : x.1 j = 0 := by
    by_contra hj
    have hn' := hn
    simp only [firstFamilyStabilizerKernel, Submodule.mem_iInf, LinearMap.mem_ker] at hn'
    exact hjn (hn' j hj)
  refine ⟨j, hj, fun ε hε ↦ ?_⟩
  change Module.finrank (ZMod P) (N ⧸ stK (perturbCoordinateNonzero k x j hj ε)) = _
  rw [firstFamilyStabilizerKernel_perturb m k h p hp hpk r hr x j hj ε hε]
  exact finrank_quotient_inf_ker_eq_add_one (stK x) (lam (j.1 : ℤ)) ⟨n, hn, hjn⟩


open Filter
open scoped Topology

/-- For [a coordinate count k](hyp:k), [a nonzero complex vector x with k coordinates](hyp:x),
and [a coordinate j](hyp:j), if [coordinate j of x is zero](hyp:hj), then [replacing that
coordinate by ε depends continuously on the complex number ε, as a map into the space
of nonzero complex vectors with k coordinates](goal). -/
lemma perturbCoordinateNonzero_continuous (k : ℕ)
    (x : {x : Fin k → ℂ // x ≠ 0}) (j : Fin k) (hj : x.1 j = 0) :
    Continuous (fun ε : ℂ ↦ perturbCoordinateNonzero k x j hj ε) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  by_cases hij : i = j
  · subst i
    change Continuous (fun ε : ℂ ↦ Function.update x.1 j ε j)
    have heq : (fun ε : ℂ ↦ Function.update x.1 j ε j) = id := by
      funext ε
      exact Function.update_self j ε x.1
    rw [heq]
    exact continuous_id
  · simpa only [perturbCoordinateNonzero, Function.update_of_ne hij] using
      (continuous_const : Continuous (fun _ : ℂ ↦ x.1 i))

/-- For [a coordinate count k](hyp:k), [a nonzero complex vector x with k coordinates](hyp:x),
and [a coordinate j](hyp:j), if [coordinate j of x is zero](hyp:hj), then
[the coordinate perturbation with
replacement value zero returns x itself](goal). -/
lemma perturbCoordinateNonzero_zero (k : ℕ)
    (x : {x : Fin k → ℂ // x ≠ 0}) (j : Fin k) (hj : x.1 j = 0) :
    perturbCoordinateNonzero k x j hj 0 = x := by
  apply Subtype.ext
  funext i
  by_cases hij : i = j
  · subst i
    simpa only [perturbCoordinateNonzero, Function.update_self] using hj.symm
  · simp only [perturbCoordinateNonzero, Function.update_of_ne hij]

/-- For [a nonzero complex vector x with k coordinates](hyp:x),
if [the codimension of x is less than m](hyp:hx), then
[there is a sequence of nonzero complex vectors converging to x whose codimensions
all exceed that of x by exactly one](goal). -/
lemma firstFamily_exists_rank_succ_sequence
    (x : {x : Fin k → ℂ // x ≠ 0}) (hx : rc x < m) :
    ∃ z : ℕ → {x : Fin k → ℂ // x ≠ 0},
      Tendsto z atTop (𝓝 x) ∧ ∀ n, rc (z n) = rc x + 1 := by
  obtain ⟨j, hj, hc⟩ := firstFamily_exists_coordinate_rank_increase m k h p hp hpk r hr x hx
  let z : ℕ → {x : Fin k → ℂ // x ≠ 0} :=
    fun n ↦ perturbCoordinateNonzero k x j hj (1/((n : ℂ)+1))
  refine ⟨z, ?_, ?_⟩
  · have hz := ((perturbCoordinateNonzero_continuous k x j hj).tendsto (0 : ℂ)).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
    simpa only [Function.comp_def, z, perturbCoordinateNonzero_zero] using hz
  · intro n
    apply hc
    apply one_div_ne_zero
    exact_mod_cast (Nat.succ_ne_zero n)

-- keep: Preserve the verified public firstFamilyCodimension_eventually_ge interface in FirstFamilyGeometry from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- For [a nonzero complex vector x with k coordinates](hyp:x),
[there is a neighbourhood of x on which the first-family codimension is at least
its value at x](goal). -/
lemma firstFamilyCodimension_eventually_ge
    (x : {x : Fin k → ℂ // x ≠ 0}) :
    ∀ᶠ y in 𝓝 x, rc x ≤ rc y := by
  have hs : ∀ᶠ y : {x : Fin k → ℂ // x ≠ 0} in 𝓝 x,
      ∀ i, x.1 i ≠ 0 → y.1 i ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : x.1 i = 0
    · exact Filter.Eventually.of_forall (fun _ h ↦ (h hi).elim)
    · have hc : Continuous (fun y : {x : Fin k → ℂ // x ≠ 0} ↦ y.1 i) :=
        (continuous_apply i).comp continuous_subtype_val
      have hevent : ∀ᶠ y : {x : Fin k → ℂ // x ≠ 0} in 𝓝 x, y.1 i ≠ 0 :=
        (isOpen_ne_fun hc continuous_const).mem_nhds hi
      exact hevent.mono (fun y hy _ ↦ hy)
  exact hs.mono (fun y hy ↦ firstFamilyCodimension_support_mono m k h p hp hpk r hr x y hy)

end Papers.PedersenFellMooreRanks



