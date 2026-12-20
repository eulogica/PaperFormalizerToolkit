module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.CodeAmalgamation
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.CodeExtension
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Topology.Baire.CompleteMetrizable

/-! Countable finite presentations and the Baire intersection of coded extension tests. -/

@[expose] public section

namespace Papers.NiemiecUniversalGroups260925151v1

open Filter TopologicalSpace
open scoped ENNReal Topology

universe u

/-- The finite data for one test on a fixed finite carrier. -/
-- @node: FiniteCodedTestData
structure FiniteCodedTestData (H G : Type u) [AddCommGroup H] [AddCommGroup G] (N : ℕ) where
  inClass : FiniteAbelianClass H N
  K : AddSubgroup H
  φ : K →+ G
  P : H → formalExpressions G
  valid : ValidCodes P
  ε : ℚ
  positive : 0 < ε
  small : ε < 1

-- @node: finite_addCommGroup_structures
/-- [A finite set H admits only finitely many Abelian group structures](goal). -/
lemma finite_addCommGroup_structures (H : Type u) [Finite H] : Finite (AddCommGroup H) := by
  exact Finite.of_injective (fun s : AddCommGroup H ↦ s.add)
    (fun _ _ h ↦ AddCommGroup.ext h)

-- @node: countable_finiteCodedTestData
/-- For a finite Abelian group H, a countable Abelian group G, and an exponent
parameter N, [the collection of finite coded extension-test data from H into G
with exponent parameter N is countable](goal). -/
lemma countable_finiteCodedTestData (H G : Type u) [AddCommGroup H] [AddCommGroup G]
    [Finite H] [Countable G] (N : ℕ) : Countable (FiniteCodedTestData H G N) := by
  have : Countable (formalExpressions G) := by unfold formalExpressions; infer_instance
  have : Countable (AddSubgroup H) :=
    (show Function.Injective (fun K : AddSubgroup H ↦ (K : Set H)) from
      SetLike.coe_injective).countable
  have (K : AddSubgroup H) : Countable (K →+ G) :=
    (show Function.Injective (fun f : K →+ G ↦ (f : K → G)) from
      DFunLike.coe_injective).countable
  let enc : FiniteCodedTestData H G N →
      Σ K : AddSubgroup H, (K →+ G) × (H → formalExpressions G) × ℚ :=
    fun d ↦ ⟨d.K, d.φ, d.P, d.ε⟩
  apply Function.Injective.countable (f := enc)
  intro d e h
  cases d
  cases e
  cases h
  rfl

-- @node: StandardCodedTestData
/-- For [an Abelian target group G](hyp:G) and [an exponent parameter N](hyp:N),
[standard coded test data](goal) consist of a finite size, an Abelian group structure
on the set of that size, and finite coded extension-test data into G at exponent N. -/
def StandardCodedTestData (G : Type) [AddCommGroup G] (N : ℕ) :=
  Σ n : ℕ, Σ s : AddCommGroup (Fin n), @FiniteCodedTestData (Fin n) G s _ N

-- @node: countable_standardCodedTestData
/-- For a countable Abelian group G and an exponent parameter N,
[the collection of standard coded extension-test data into G at exponent N is countable](goal). -/
lemma countable_standardCodedTestData (G : Type) [AddCommGroup G] [Countable G] (N : ℕ) :
    Countable (StandardCodedTestData G N) := by
  have (n : ℕ) : Finite (AddCommGroup (Fin n)) := finite_addCommGroup_structures (Fin n)
  have (n : ℕ) (s : AddCommGroup (Fin n)) :
      @Countable (@FiniteCodedTestData (Fin n) G s _ N) :=
    @countable_finiteCodedTestData (Fin n) G s _ inferInstance inferInstance N
  unfold StandardCodedTestData
  infer_instance

-- @node: standardCodedTest
/-- For [a diameter parameter r](hyp:r) and [standard finite test data d](hyp:d),
[the associated set of invariant values passing the coded test](goal) is formed by
[using the Abelian group structure recorded in d](step:1),
[extracting its finite coded test data](step:2), and
[applying the coded extension test with its subgroup, homomorphism, codes, and
tolerance](step:3). -/
def standardCodedTest {G : Type} [AddCommGroup G] (r : ℝ≥0∞) {N : ℕ}
    (d : StandardCodedTestData G N) : Set (invariantValues G r) :=
  letI := d.2.1
  let a := d.2.2
  codedExtensionTest r a.K a.φ a.P a.valid (a.ε : ℝ)

-- @node: standardCodedGenericValues
/-- For [a diameter parameter r](hyp:r) and [an exponent parameter N](hyp:N),
[the standard coded generic values on Gamma N](goal) are the invariant values that
pass every standard finite coded extension test. -/
def standardCodedGenericValues (r : ℝ≥0∞) (N : ℕ) :
    Set (invariantValues (gammaFraisse N) r) :=
  ⋂ d : StandardCodedTestData (gammaFraisse N) N, standardCodedTest r d

-- @node: dense_residual_standardCodedGenericValues
/-- Assuming [valued amalgamation](hyp:ha), for [a diameter parameter r](hyp:r)
[equal to one or infinity](hyp:hr) and an exponent parameter N
[equal to zero or at least two](hyp:hN), [the invariant values on Gamma N passing
every standard finite coded test form a dense and residual set](goal). -/
lemma dense_residual_standardCodedGenericValues (ha : valuedAmalgamation.{0})
    (r : ℝ≥0∞) (hr : ValidDiameterParameter r)
    (N : ℕ) (hN : ValidExponentParameter N) :
    Dense (standardCodedGenericValues r N) ∧
      standardCodedGenericValues r N ∈ residual (invariantValues (gammaFraisse N) r) := by
  have : Countable (gammaFraisse N) := gamma_countable N
  have : PolishSpace (invariantValues (gammaFraisse N) r) := invariantValues_polish _ _
  have : Countable (StandardCodedTestData (gammaFraisse N) N) :=
    countable_standardCodedTestData _ N
  have ho (d : StandardCodedTestData (gammaFraisse N) N) :
      IsOpen (standardCodedTest r d) := by
    let _ := d.2.1
    exact isOpen_codedExtensionTest r d.2.2.K d.2.2.φ d.2.2.P d.2.2.valid _
  have hd (d : StandardCodedTestData (gammaFraisse N) N) :
      Dense (standardCodedTest r d) := by
    let _ := d.2.1
    exact dense_codedExtensionTest ha r hr N hN d.2.2.inClass d.2.2.K d.2.2.φ
      d.2.2.P d.2.2.valid _ (by exact_mod_cast d.2.2.positive)
  have hD : Dense (standardCodedGenericValues r N) := dense_iInter_of_isOpen ho hd
  refine ⟨hD, residual_of_dense_Gδ ?_ hD⟩
  exact IsGδ.iInter fun d ↦ (ho d).isGδ

-- @node: validCodes_reindex
/-- If [P assigns the zero code to zero and a syntactically positive code to each
nonzero element](hyp:hP), then [reindexing P along an additive isomorphism from H to J
preserves these zero and positivity requirements](goal). -/
lemma validCodes_reindex {H J G : Type u} [AddCommGroup H] [AddCommGroup J]
    [AddCommGroup G] (e : H ≃+ J) (P : H → formalExpressions G) (hP : ValidCodes P) :
    ValidCodes (fun j ↦ P (e.symm j)) := by
  refine ⟨?_, fun j hj ↦ hP.2 _ ?_⟩
  · simpa only [map_zero] using hP.1
  · intro hz
    exact hj (e.symm.injective (hz.trans (e.symm.map_zero).symm))

-- @node: codedExtensionTest_reindex
/-- For an additive isomorphism from H to J, [a diameter parameter r](hyp:r),
a subgroup K of H, a homomorphism from K into G, and
[a code family P satisfying the zero and positivity requirements](hyp:hP), if
[an invariant value passes the test transported to J, with its subgroup,
homomorphism, codes, and tolerance transported accordingly](hyp:ht), then
[it passes the original coded extension test on H at the same tolerance](goal). -/
lemma codedExtensionTest_reindex {H J G : Type u} [AddCommGroup H] [AddCommGroup J]
    [AddCommGroup G] (e : H ≃+ J) (r : ℝ≥0∞) (K : AddSubgroup H) (φ : K →+ G)
    (P : H → formalExpressions G) (hP : ValidCodes P) (ε : ℝ)
    (lam : invariantValues G r)
    (ht : lam ∈ codedExtensionTest r (K.comap e.symm.toAddMonoidHom)
      (φ.comp (e.symm.toAddMonoidHom.addSubgroupComap K))
      (fun j ↦ P (e.symm j)) (validCodes_reindex e P hP) ε) :
    lam ∈ codedExtensionTest r K φ P hP ε := by
  by_cases hin : lam ∈ codedExtensionParameters r K φ P hP
  · obtain ⟨q, hq, hb, hi⟩ := hin
    let q' : AddGroupNorm J :=
      { toFun := fun j ↦ q (e.symm j)
        map_zero' := by simp only [map_zero]
        add_le' := fun j k ↦ by simpa only [map_add] using map_add_le_add q (e.symm j) (e.symm k)
        neg' := fun j ↦ by simp only [map_neg, map_neg_eq_map]
        eq_zero_of_map_eq_zero' := fun j hj ↦
          e.symm.injective ((eq_zero_of_map_eq_zero q hj).trans (e.symm.map_zero).symm) }
    have hin' : lam ∈ codedExtensionParameters r (K.comap e.symm.toAddMonoidHom)
        (φ.comp (e.symm.toAddMonoidHom.addSubgroupComap K))
        (fun j ↦ P (e.symm j)) (validCodes_reindex e P hP) := by
      refine ⟨q', fun j ↦ hq (e.symm j), fun hr j ↦ hb hr _, ?_⟩
      intro j
      exact hi (e.symm.toAddMonoidHom.addSubgroupComap K j)
    rcases ht with ht | ⟨ψ, hψ, hdist, hclose⟩
    · exact False.elim (ht hin')
    · refine Or.inr ⟨ψ.comp e.toAddMonoidHom, hψ.comp e.injective, ?_, ?_⟩
      · intro h hh
        simpa only [evaluatedCodeFunction, AddMonoidHom.comp_apply,
          AddEquiv.coe_toAddMonoidHom, e.symm_apply_apply]
          using hdist (e h) (fun hz ↦ hh (e.injective (hz.trans e.map_zero.symm)))
      · intro k
        let j : K.comap e.symm.toAddMonoidHom :=
          ⟨e k, by
            change e.symm (e k) ∈ K
            simpa only [e.symm_apply_apply] using k.property⟩
        have hk := hclose j
        change lam.val (ψ (e k) - φ ⟨e.symm (e k), _⟩) < ε at hk
        change lam.val (ψ (e k) - φ k) < ε
        simpa only [e.symm_apply_apply] using hk
  · exact Or.inl hin

-- @node: satisfiesCodedTests_of_standardCodedGenericValues
/-- If [an invariant value on Gamma N passes every standard finite coded test](hyp:hlam),
then [it satisfies all finite coded extension tests, including those on arbitrary
finite Abelian carriers with injective subgroup maps and rational tolerances
strictly between zero and one](goal). -/
lemma satisfiesCodedTests_of_standardCodedGenericValues
    {r : ℝ≥0∞} {N : ℕ} (lam : invariantValues (gammaFraisse N) r)
    (hlam : lam ∈ standardCodedGenericValues r N) : SatisfiesCodedExtensionTests r N lam := by
  classical
  intro H _ hH K φ hφ P hP ε hε hε1
  have : Finite H := hH.finite
  let _ : Fintype H := Fintype.ofFinite H
  let f := (Fintype.equivFin H).symm
  let s : AddCommGroup (Fin (Fintype.card H)) := f.addCommGroup
  let _ := s
  let _ : Add (Fin (Fintype.card H)) := s.toAdd
  let e : H ≃+ Fin (Fintype.card H) := (f.addEquiv).symm
  have hJ : FiniteAbelianClass (Fin (Fintype.card H)) N := by
    refine ⟨inferInstance, fun hN j ↦ ?_⟩
    apply e.symm.injective
    simpa only [map_nsmul, map_zero] using hH.annihilates hN (e.symm j)
  let d : StandardCodedTestData (gammaFraisse N) N :=
    ⟨Fintype.card H, s,
      ⟨hJ, K.comap e.symm.toAddMonoidHom,
        φ.comp (e.symm.toAddMonoidHom.addSubgroupComap K),
        (fun j ↦ P (e.symm j)), validCodes_reindex e P hP, ε, hε, hε1⟩⟩
  have hd : lam ∈ standardCodedTest r d := Set.mem_iInter.mp hlam d
  exact codedExtensionTest_reindex e r K φ P hP ε lam hd

-- @node: dense_residual_satisfiesCodedExtensionTests
/-- Assuming [valued amalgamation](hyp:ha), for [a diameter parameter r](hyp:r)
[equal to one or infinity](hyp:hr) and an exponent parameter N
[equal to zero or at least two](hyp:hN), [the invariant values on Gamma N satisfying
all finite coded extension tests form a dense and residual set](goal). -/
lemma dense_residual_satisfiesCodedExtensionTests (ha : valuedAmalgamation.{0})
    (r : ℝ≥0∞) (hr : ValidDiameterParameter r)
    (N : ℕ) (hN : ValidExponentParameter N) :
    Dense {lam : invariantValues (gammaFraisse N) r | SatisfiesCodedExtensionTests r N lam} ∧
      {lam : invariantValues (gammaFraisse N) r | SatisfiesCodedExtensionTests r N lam} ∈
        residual (invariantValues (gammaFraisse N) r) := by
  obtain ⟨hd, hr⟩ := dense_residual_standardCodedGenericValues ha r hr N hN
  have hsub : standardCodedGenericValues r N ⊆
      {lam | SatisfiesCodedExtensionTests r N lam} :=
    fun lam hlam ↦ satisfiesCodedTests_of_standardCodedGenericValues lam hlam
  exact ⟨hd.mono hsub, Filter.mem_of_superset hr hsub⟩

-- @node: codedTests_imply_niemiecCompletion_base
/-- For [a family U of Abelian groups indexed by diameter and exponent parameters](hyp:U)
with [group norms v](hyp:v), assume [Niemiec's characterization of the family](hyp:hChar)
and [the approximate-extension characterization of
the designated universal groups](hyp:hc). For [a diameter parameter r](hyp:r)
[equal to one or infinity](hyp:hr) and an exponent parameter N
[equal to zero or at least two](hyp:hN), if [an invariant value on Gamma N satisfies
all finite coded extension tests](hyp:ht), then [its metric completion is additively
and isometrically isomorphic to the designated group U at r and N with norm v](goal). -/
lemma codedTests_imply_niemiecCompletion_base
    (U : ℝ≥0∞ → ℕ → Type) [∀ r N, AddCommGroup (U r N)]
    (v : ∀ r N, AddGroupNorm (U r N))
    (hChar : niemiecCharacterization U v)
    (hc : niemiecApproximateCharacterization U v hChar)
    (r : ℝ≥0∞) (hr : ValidDiameterParameter r)
    (N : ℕ) (hN : ValidExponentParameter N)
    (lam : invariantValues (gammaFraisse N) r)
    (ht : SatisfiesCodedExtensionTests r N lam) : lam ∈ NiemiecCompletionValues U v r N := by
  have : Countable (gammaFraisse N) := gamma_countable N
  exact isometricCompletion_of_codedTests U v hChar hc r hr N hN lam (gamma_isAddTorsion N hN)
    (gamma_annihilates N) ht

-- @node: dense_residual_niemiecCompletion_base
/-- For [a family U of Abelian groups indexed by diameter and exponent parameters](hyp:U)
with [group norms v](hyp:v), assume [Niemiec's characterization of the family](hyp:hChar)
and [the approximate-extension characterization of
the designated universal groups](hyp:hc) and [valued amalgamation](hyp:ha).
For [a diameter parameter r](hyp:r) [equal to one or infinity](hyp:hr) and an exponent
parameter N [equal to zero or at least two](hyp:hN), [the invariant values on Gamma N
whose metric completions are additively and isometrically isomorphic to the designated
group U at r and N with norm v form a dense and residual set](goal).

The groups in the designated family and the amalgamation assumption use the base universe. -/
lemma dense_residual_niemiecCompletion_base
    (U : ℝ≥0∞ → ℕ → Type) [∀ r N, AddCommGroup (U r N)]
    (v : ∀ r N, AddGroupNorm (U r N))
    (hChar : niemiecCharacterization U v)
    (hc : niemiecApproximateCharacterization U v hChar) (ha : valuedAmalgamation.{0})
    (r : ℝ≥0∞) (hr : ValidDiameterParameter r)
    (N : ℕ) (hN : ValidExponentParameter N) :
    Dense (NiemiecCompletionValues U v r N) ∧
      NiemiecCompletionValues U v r N ∈ residual (invariantValues (gammaFraisse N) r) := by
  obtain ⟨hd, hres⟩ := dense_residual_satisfiesCodedExtensionTests ha r hr N hN
  have hsub : {lam : invariantValues (gammaFraisse N) r | SatisfiesCodedExtensionTests r N lam}
      ⊆ NiemiecCompletionValues U v r N :=
    fun lam ht ↦ codedTests_imply_niemiecCompletion_base U v hChar hc r hr N hN lam ht
  exact ⟨hd.mono hsub, Filter.mem_of_superset hres hsub⟩

end Papers.NiemiecUniversalGroups260925151v1
