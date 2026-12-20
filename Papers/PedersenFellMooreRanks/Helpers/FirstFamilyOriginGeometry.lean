module
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyGeometry

/-! # A codimension-one sequence at the origin

Paper-owned proof helpers for the first-family Pedersen rank. No literature axiom is introduced.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology

/-- In [dimension k](hyp:k), at [coordinate j](hyp:j), with [complex entry ε](hyp:ε) assumed
[nonzero](hyp:hε), the [nonzero single-coordinate vector](goal) has entry ε at j and zero
at every other coordinate. -/
noncomputable def nonzeroSingleCoordinate (k : ℕ) (j : Fin k) (ε : ℂ) (hε : ε ≠ 0) :
    {x : Fin k → ℂ // x ≠ 0} :=
  ⟨Pi.single j ε, by
    intro hz
    have hval := congrFun hz j
    exact hε (by simpa using hval)⟩

variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "P" => firstFamilyPrime m k h p hp hpk r hr
local notation "N" => FirstFamilyVectorGroup m k h p hp hpk r hr
local notation "stK" => firstFamilyStabilizerKernel m k h p hp hpk r hr
local notation "rc" => firstFamilyCodimension m k h p hp hpk r hr
local notation "lam" => firstFamilyLambda m k h p hp hpk r hr

/-- Assume 0 < m < k, p is prime, p is congruent to one modulo k,
and r has multiplicative order k modulo p. If [ε is nonzero](hyp:hε), then [the
stabilizer kernel of the vector with sole nonzero entry ε at coordinate j equals the kernel
of the first-family linear functional indexed by j](goal). -/
lemma firstFamilyStabilizerKernel_single (j : Fin k) (ε : ℂ) (hε : ε ≠ 0) :
    stK (nonzeroSingleCoordinate k j ε hε) = (lam (j.1 : ℤ)).ker := by
  ext n
  simp only [firstFamilyStabilizerKernel, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro hn
    apply hn j
    simpa only [nonzeroSingleCoordinate, Pi.single_eq_same] using hε
  · intro hn i hi
    by_cases hij : i = j
    · simpa only [hij] using hn
    · have hz : (nonzeroSingleCoordinate k j ε hε).1 i = 0 := by
        simp [nonzeroSingleCoordinate, hij]
      exact (hi hz).elim

/-- Assume 0 < m < k, p is prime, p is congruent to one modulo k,
and r has multiplicative order k modulo p. If [ε is nonzero](hyp:hε) and [the
first-family linear functional indexed by j is nonzero at some vector](hyp:hn), then [the
vector with sole nonzero entry ε at j has stabilizer-kernel codimension one](goal). -/
lemma firstFamilyCodimension_single (j : Fin k) (ε : ℂ) (hε : ε ≠ 0)
    (hn : ∃ n : N, lam (j.1 : ℤ) n ≠ 0) :
    rc (nonzeroSingleCoordinate k j ε hε) = 1 := by
  obtain ⟨n, hn⟩ := hn
  have hbase := finrank_quotient_inf_ker_eq_add_one
    (⊤ : Submodule (ZMod P) N) (lam (j.1 : ℤ)) ⟨n, Submodule.mem_top, hn⟩
  have htop : Module.finrank (ZMod P) (N ⧸ (⊤ : Submodule (ZMod P) N)) = 0 :=
    Module.finrank_zero_of_subsingleton
  change Module.finrank (ZMod P) (N ⧸ stK (nonzeroSingleCoordinate k j ε hε)) = 1
  rw [firstFamilyStabilizerKernel_single]
  have heq : (⊤ : Submodule (ZMod P) N) ⊓ (lam (j.1 : ℤ)).ker =
      (lam (j.1 : ℤ)).ker := top_inf_eq _
  have hd := congrArg (fun L : Submodule (ZMod P) N ↦ Module.finrank (ZMod P) (N ⧸ L)) heq
  exact hd.symm.trans (hbase.trans (by rw [htop, zero_add]))

/-- If 0 < m < k, p is prime, p is congruent to one modulo k,
and r has multiplicative order k modulo p, then [there exists a sequence of nonzero
complex vectors converging to zero, each with first-family stabilizer-kernel codimension
one](goal). -/
lemma firstFamily_exists_rank_one_sequence :
    ∃ z : ℕ → {x : Fin k → ℂ // x ≠ 0},
      Tendsto (fun n ↦ (z n).1) atTop (𝓝 (0 : Fin k → ℂ)) ∧
        ∀ n, rc (z n) = 1 := by
  classical
  let e0 : N := Pi.single ⟨0, h.1⟩ 1
  have he0 : e0 ≠ 0 := by
    intro hz
    have hv := congrFun hz ⟨0, h.1⟩
    simp [e0] at hv
  have hs : ∃ j : Fin k, lam (j.1 : ℤ) e0 ≠ 0 := by
    by_contra hh
    push Not at hh
    exact he0 (firstFamilyLambda_common_kernel m k h p hp hpk r hr e0 hh)
  obtain ⟨j, hj⟩ := hs
  have hε (n : ℕ) : (1 / ((n : ℂ)+1)) ≠ 0 := by
    apply one_div_ne_zero
    exact_mod_cast (Nat.succ_ne_zero n)
  let z : ℕ → {x : Fin k → ℂ // x ≠ 0} :=
    fun n ↦ nonzeroSingleCoordinate k j (1/((n : ℂ)+1)) (hε n)
  refine ⟨z, ?_, ?_⟩
  · have hc : Continuous (fun ε : ℂ ↦ (Pi.single j ε : Fin k → ℂ)) := by
      apply continuous_pi
      intro i
      by_cases hi : i = j
      · subst i
        have heq : (fun ε : ℂ ↦ (Pi.single j ε : Fin k → ℂ) j) = id := by
          funext ε
          simp
        rw [heq]
        exact continuous_id
      · simpa only [Pi.single_eq_of_ne hi] using
          (continuous_const : Continuous (fun _ : ℂ ↦ (0 : ℂ)))
    have hz := (hc.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
    simpa only [Function.comp_def, z, nonzeroSingleCoordinate, Pi.single_zero] using hz
  · intro n
    exact firstFamilyCodimension_single m k h p hp hpk r hr j _ _ ⟨e0, hj⟩

end Papers.PedersenFellMooreRanks
