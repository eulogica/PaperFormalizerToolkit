module
public import Papers.PedersenFellMooreRanks.Helpers.RealizationRepresentations
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyGeometry
public import Mathlib.Data.Finset.Basic
public import Mathlib.Tactic

/-! # First-family pieces and strict coordinate mergers

Paper-owned checked proof helpers. No literature axiom is introduced.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks
/-- If [the cycle length is positive](hyp:hk), [a set of cycle positions is nonempty](hyp:hne)
and [does not contain every position](hyp:hproper), then [some position in the set has its
cyclic successor outside the set](goal). -/
lemma exists_cyclic_piece_boundary (k : ℕ) (hk : 0 < k) (C : Finset (Fin k))
    (hne : C.Nonempty) (hproper : C ≠ Finset.univ) :
    ∃ j ∈ C, (⟨(j.val+1)%k, Nat.mod_lt _ hk⟩ : Fin k) ∉ C := by
  classical
  by_contra h
  push Not at h
  obtain ⟨j₀, hj₀⟩ := hne
  have hseq : ∀ n : ℕ, (⟨(j₀.val+n)%k, Nat.mod_lt _ hk⟩ : Fin k) ∈ C := by
    intro n
    induction n with
    | zero => simpa only [Nat.add_zero, Nat.mod_eq_of_lt j₀.isLt] using hj₀
    | succ n ih =>
      have hm := h _ ih
      convert hm using 1
      apply Fin.ext
      change (j₀.val+(n+1))%k = ((j₀.val+n)%k+1)%k
      rw [Nat.mod_add_mod, Nat.add_assoc]
  apply hproper
  apply Finset.eq_univ_of_forall
  intro i
  have hj : j₀.val ≤ k+i.val := by omega
  have heq : j₀.val + (k+i.val-j₀.val) = k+i.val := by omega
  have hm := hseq (k+i.val-j₀.val)
  simpa only [heq, Nat.add_mod, Nat.mod_self, Nat.mod_eq_of_lt i.isLt, Nat.zero_add] using hm
end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
open Set
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "P" => firstFamilyPrime m k h p hp hpk r hr
local notation "N" => FirstFamilyVectorGroup m k h p hp hpk r hr
local notation "stK" => firstFamilyStabilizerKernel m k h p hp hpk r hr
local notation "rc" => firstFamilyCodimension m k h p hp hpk r hr
local notation "v" => firstFamilyV m k h p hp hpk r hr
local notation "lam" => firstFamilyLambda m k h p hp hpk r hr
local notation "next" => cycleIndex k (Nat.lt_trans (And.left h) (And.right h))

/-- With positive dimension smaller than the cycle length, a prime modulus
congruent to one modulo the cycle length, and a root of that exact order,
[the functional at the cyclic successor of a position equals the functional at its integer
index plus one](goal). -/
lemma firstFamilyV_cycleIndex (j : Fin k) : v (next j).val = v ((j.val : ℤ)+1) := by
  by_cases hwrap : j.val+1 = k
  · have hp0 := firstFamilyV_periodic m k h p hp hpk r hr (0 : ℤ)
    have hval : (next j).val = 0 := by simp [cycleIndex, hwrap]
    rw [hval]
    have hcast : (j.val : ℤ)+1 = (0 : ℤ)+k := by omega
    rw [hcast]
    exact hp0.symm
  · have hlt : j.val+1 < k := by omega
    change v (((j.val+1)%k : ℕ) : ℤ) = _
    rw [Nat.mod_eq_of_lt hlt]
    push_cast
    rfl

/-- With positive dimension smaller than the cycle length, a prime modulus
congruent to one modulo the cycle length, and a root of that exact order,
[the difference functional at a position, evaluated on a vector, is the value of the position's
functional minus the value of its cyclic successor's functional](goal). -/
lemma firstFamilyLambda_cycleIndex (j : Fin k) (n : N) :
    lam (j.val : ℤ) n = v j.val n - v (next j).val n := by
  rw [firstFamilyV_cycleIndex]
  rfl

/-- For [dimension m](hyp:m), [cycle length k](hyp:k) with [zero less than m less than k](hyp:h),
[modulus p](hyp:p) that is [prime](hyp:hp) and [congruent to one modulo k](hyp:hpk),
[a nonzero residue r](hyp:r) of [exact order k](hyp:hr), [a vector subspace K](hyp:K), and
[a cycle position j](hyp:j), the [kernel piece of j](goal) is the set of positions whose
functionals agree with the functional at j on every vector in K. -/
noncomputable def firstFamilyKernelPiece (K : Submodule (ZMod P) N) (j : Fin k) :
    Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i ↦ ∀ n ∈ K, v i.val n = v j.val n

/-- With positive dimension smaller than the cycle length, a prime modulus
congruent to one modulo the cycle length, and a root of that exact order,
[every position belongs to its own kernel piece for any vector subspace](goal). -/
lemma firstFamilyKernelPiece_self (K : Submodule (ZMod P) N) (j : Fin k) :
    j ∈ firstFamilyKernelPiece m k h p hp hpk r hr K j := by
  classical
  simp [firstFamilyKernelPiece]

/-- With positive dimension smaller than the cycle length, a prime modulus
congruent to one modulo the cycle length, and a root of that exact order,
if [K is a nonzero subspace](hyp:hK), then [no kernel piece for K contains every position](goal). -/
lemma firstFamilyKernelPiece_ne_univ (K : Submodule (ZMod P) N) (hK : K ≠ ⊥) (j : Fin k) :
    firstFamilyKernelPiece m k h p hp hpk r hr K j ≠ Finset.univ := by
  classical
  intro hall
  apply hK
  apply le_antisymm
  · intro n hn
    change n = 0
    apply firstFamilyLambda_common_kernel m k h p hp hpk r hr
    intro i
    rw [firstFamilyLambda_cycleIndex]
    have hv (a : Fin k) : v a.val n = v j.val n := by
      have hm : a ∈ firstFamilyKernelPiece m k h p hp hpk r hr K j := by rw [hall]; simp
      have hvall : ∀ n ∈ K, v a.val n = v j.val n := by
        simpa only [firstFamilyKernelPiece, Finset.mem_filter, Finset.mem_univ, true_and] using hm
      exact hvall n hn
    exact sub_eq_zero.mpr ((hv i).trans (hv (next i)).symm)
  · exact bot_le

/-- With positive dimension smaller than the cycle length, a prime modulus
congruent to one modulo the cycle length, and a root of that exact order,
if [K is a nonzero subspace](hyp:hK), then [the kernel piece of any chosen position contains
a position whose cyclic successor lies outside that piece](goal). -/
lemma firstFamilyKernelPiece_boundary (K : Submodule (ZMod P) N) (hK : K ≠ ⊥) (j₀ : Fin k) :
    ∃ j ∈ firstFamilyKernelPiece m k h p hp hpk r hr K j₀,
      next j ∉ firstFamilyKernelPiece m k h p hp hpk r hr K j₀ :=
  exists_cyclic_piece_boundary k (Nat.lt_trans h.1 h.2) _
    ⟨j₀, firstFamilyKernelPiece_self m k h p hp hpk r hr K j₀⟩
    (firstFamilyKernelPiece_ne_univ m k h p hp hpk r hr K hK j₀)


/-- With positive dimension smaller than the cycle length, a prime modulus
congruent to one modulo the cycle length, and a root of that exact order,
[a position belongs to another position's kernel piece exactly when their functionals agree
on every vector in K](goal). -/
lemma firstFamilyKernelPiece_mem (K : Submodule (ZMod P) N) (i j : Fin k) :
    i ∈ firstFamilyKernelPiece m k h p hp hpk r hr K j ↔ ∀ n ∈ K, v i.val n = v j.val n := by
  classical
  simp only [firstFamilyKernelPiece, Finset.mem_filter, Finset.mem_univ, true_and]

/-- With positive dimension smaller than the cycle length, a prime modulus
congruent to one modulo the cycle length, and a root of that exact order,
if [i belongs to the kernel piece of j for K](hyp:hi), then [the kernel pieces of i and j
for K are equal](goal). -/
lemma firstFamilyKernelPiece_eq_of_mem (K : Submodule (ZMod P) N) (i j : Fin k)
    (hi : i ∈ firstFamilyKernelPiece m k h p hp hpk r hr K j) :
    firstFamilyKernelPiece m k h p hp hpk r hr K i =
      firstFamilyKernelPiece m k h p hp hpk r hr K j := by
  classical
  ext a
  simp only [firstFamilyKernelPiece_mem] at hi ⊢
  constructor
  · intro ha n hn
    exact (ha n hn).trans (hi n hn)
  · intro ha n hn
    exact (ha n hn).trans (hi n hn).symm

/-- With positive dimension smaller than the cycle length, a prime modulus
congruent to one modulo the cycle length, and a root of that exact order,
if [L is a subspace of K](hyp:hLK), then [the kernel piece of j for K is contained in the
kernel piece of j for L](goal). -/
lemma firstFamilyKernelPiece_mono (K L : Submodule (ZMod P) N) (hLK : L ≤ K) (j : Fin k) :
    firstFamilyKernelPiece m k h p hp hpk r hr K j ⊆
      firstFamilyKernelPiece m k h p hp hpk r hr L j := by
  intro i hi
  rw [firstFamilyKernelPiece_mem] at hi ⊢
  exact fun n hn ↦ hi n (hLK hn)

/-- With positive dimension smaller than the cycle length, a prime modulus
congruent to one modulo the cycle length, and a root of that exact order,
[intersecting K with the kernel of the difference functional at j puts the cyclic successor
of j in the kernel piece of j](goal). -/
lemma firstFamilyKernelPiece_next_merged (K : Submodule (ZMod P) N) (j : Fin k) :
    next j ∈ firstFamilyKernelPiece m k h p hp hpk r hr (K ⊓ (lam j.val).ker) j := by
  rw [firstFamilyKernelPiece_mem]
  intro n hn
  have hl : lam j.val n = 0 := hn.2
  rw [firstFamilyLambda_cycleIndex] at hl
  exact (sub_eq_zero.mp hl).symm

/-- With positive dimension smaller than the cycle length, a prime modulus
congruent to one modulo the cycle length, and a root of that exact order,
if [the cyclic successor of j lies outside its kernel piece for K](hyp:hnext), then
[intersecting K with the kernel of the difference functional at j strictly increases the
number of positions in the kernel piece of j](goal). -/
lemma firstFamilyKernelPiece_merge_strict (K : Submodule (ZMod P) N) (j : Fin k)
    (hnext : next j ∉ firstFamilyKernelPiece m k h p hp hpk r hr K j) :
    (firstFamilyKernelPiece m k h p hp hpk r hr K j).card <
      (firstFamilyKernelPiece m k h p hp hpk r hr (K ⊓ (lam j.val).ker) j).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨firstFamilyKernelPiece_mono m k h p hp hpk r hr K _ inf_le_left j, ?_⟩
  intro heq
  have hm := firstFamilyKernelPiece_next_merged m k h p hp hpk r hr K j
  rw [← heq] at hm
  exact hnext hm

/-- With positive dimension smaller than the cycle length, a prime modulus
congruent to one modulo the cycle length, and a root of that exact order,
if [the cyclic successor of j lies outside its kernel piece for K](hyp:hnext), then
[the difference functional at j is nonzero on some vector in K](goal). -/
lemma firstFamilyKernelPiece_boundary_nonzero (K : Submodule (ZMod P) N) (j : Fin k)
    (hnext : next j ∉ firstFamilyKernelPiece m k h p hp hpk r hr K j) :
    ∃ n ∈ K, lam j.val n ≠ 0 := by
  have hnot : ¬∀ n ∈ K, v (next j).val n = v j.val n :=
    fun hall ↦ hnext ((firstFamilyKernelPiece_mem m k h p hp hpk r hr K _ _).mpr hall)
  push Not at hnot
  obtain ⟨n, hn, hne⟩ := hnot
  refine ⟨n, hn, ?_⟩
  rw [firstFamilyLambda_cycleIndex]
  exact sub_ne_zero.mpr hne.symm


/-- Fix [a nonzero complex coordinate vector x](hyp:x). With positive dimension smaller than the cycle length, a prime modulus
congruent to one modulo the cycle length, and a root of that exact order,
[i belongs to the kernel piece of j for the stabilizer kernel of a nonzero vector x exactly
when the functionals at i and j agree on the vector component of every element stabilizing
x](goal). -/
lemma firstFamilyKernelPiece_eq_stabilizerPiece (x : {x : Fin k → ℂ // x ≠ 0})
    (i j : Fin k) :
    i ∈ firstFamilyKernelPiece m k h p hp hpk r hr (stK x) j ↔
      ∀ n : MulAction.stabilizer (FirstFamilyFiniteGroup m k h p hp hpk r hr) x.1,
        v i.val n.1.left.toAdd = v j.val n.1.left.toAdd := by
  rw [firstFamilyKernelPiece_mem]
  constructor
  · intro hall n
    obtain ⟨a, ha, heq⟩ := (firstFamilyStabilizerKernel_eq m k h p hp hpk r hr x n.1).mp n.2
    have hleft : a = n.1.left.toAdd := congrArg (fun g ↦ g.left.toAdd) heq
    exact hleft ▸ hall a ha
  · intro hall n hn
    let g : FirstFamilyFiniteGroup m k h p hp hpk r hr :=
      SemidirectProduct.inl (Multiplicative.ofAdd n)
    have hg : g ∈ MulAction.stabilizer (FirstFamilyFiniteGroup m k h p hp hpk r hr) x.1 :=
      (firstFamilyStabilizerKernel_eq m k h p hp hpk r hr x g).mpr ⟨n, hn, rfl⟩
    exact hall ⟨g, hg⟩

-- keep: Preserve the verified public firstFamilyKernelPiece_asPiece interface in FirstFamilyPieceCombinatorics from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- For [dimension m](hyp:m), [cycle length k](hyp:k) with [zero less than m less than k](hyp:h),
[modulus p](hyp:p) that is [prime](hyp:hp) and [congruent to one modulo k](hyp:hpk),
[a nonzero residue r](hyp:r) of [exact order k](hyp:hr), [a nonzero complex vector x](hyp:x),
and [a cycle position j](hyp:j), the [associated first-family piece](goal) is the kernel piece
of j for the stabilizer kernel of x, regarded as a full equivalence class of restricted
functionals. -/
noncomputable def firstFamilyKernelPiece_asPiece (x : {x : Fin k → ℂ // x ≠ 0}) (j : Fin k) :
    FirstFamilyPiece m k h p hp hpk r hr x :=
  ⟨firstFamilyKernelPiece m k h p hp hpk r hr (stK x) j,
    ⟨⟨j, firstFamilyKernelPiece_self m k h p hp hpk r hr _ j⟩,
      j, firstFamilyKernelPiece_self m k h p hp hpk r hr _ j,
      fun i ↦ firstFamilyKernelPiece_eq_stabilizerPiece m k h p hp hpk r hr x i j⟩⟩

-- keep: Preserve the verified public firstFamily_piece_rank_increase interface in FirstFamilyPieceCombinatorics from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- Fix [a nonzero complex coordinate vector x](hyp:x). With positive dimension smaller than the cycle length, a prime modulus
congruent to one modulo the cycle length, and a root of that exact order,
if [the stabilizer codimension of a nonzero vector x is less than m](hyp:hx), then [the kernel
piece of any chosen position contains a zero coordinate of x such that replacing that
coordinate by any nonzero complex number increases the stabilizer codimension by one and
strictly increases the size of the piece containing the replaced coordinate](goal). -/
lemma firstFamily_piece_rank_increase
    (x : {x : Fin k → ℂ // x ≠ 0}) (hx : rc x < m) (j₀ : Fin k) :
    ∃ (j : Fin k) (hj : x.1 j = 0),
      j ∈ firstFamilyKernelPiece m k h p hp hpk r hr (stK x) j₀ ∧
      ∀ ε : ℂ, ε ≠ 0 →
        rc (perturbCoordinateNonzero k x j hj ε) = rc x + 1 ∧
        (firstFamilyKernelPiece m k h p hp hpk r hr (stK x) j₀).card <
          (firstFamilyKernelPiece m k h p hp hpk r hr
            (stK (perturbCoordinateNonzero k x j hj ε)) j).card := by
  classical
  have hKne : stK x ≠ ⊥ := by
    intro he
    have hd : rc x = m := by
      change Module.finrank (ZMod P) (N ⧸ stK x) = m
      rw [he, Submodule.finrank_quotient]
      simp [FirstFamilyVectorGroup]
    omega
  obtain ⟨j, hjC, hnext⟩ := firstFamilyKernelPiece_boundary m k h p hp hpk r hr _ hKne j₀
  have heq := firstFamilyKernelPiece_eq_of_mem m k h p hp hpk r hr (stK x) j j₀ hjC
  have hnext' : next j ∉ firstFamilyKernelPiece m k h p hp hpk r hr (stK x) j := by
    rw [heq]
    exact hnext
  obtain ⟨n, hn, hln⟩ := firstFamilyKernelPiece_boundary_nonzero m k h p hp hpk r hr _ j hnext'
  have hj : x.1 j = 0 := by
    by_contra hj
    have hm := hn
    simp only [firstFamilyStabilizerKernel, Submodule.mem_iInf, LinearMap.mem_ker] at hm
    exact hln (hm j hj)
  refine ⟨j, hj, hjC, fun ε hε ↦ ⟨?_, ?_⟩⟩
  · change Module.finrank (ZMod P) (N ⧸ stK (perturbCoordinateNonzero k x j hj ε)) = _
    rw [firstFamilyStabilizerKernel_perturb m k h p hp hpk r hr x j hj ε hε]
    exact finrank_quotient_inf_ker_eq_add_one (stK x) (lam j.val) ⟨n, hn, hln⟩
  · rw [firstFamilyStabilizerKernel_perturb m k h p hp hpk r hr x j hj ε hε, ← heq]
    exact firstFamilyKernelPiece_merge_strict m k h p hp hpk r hr (stK x) j hnext'

end Papers.PedersenFellMooreRanks





