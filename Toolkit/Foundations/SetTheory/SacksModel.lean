module

public import Toolkit.Foundations.SetTheory.SacksNames
public import Toolkit.Foundations.Topology.ReadingGraphs
public import Toolkit.Foundations.Topology.ReadingStage

/-!
# A model of ZFC in which the reading principle holds

This file constructs a countable model M of ZFC with standard natural numbers in which the reading
principle for functions of the reals holds (`exists_sacksModel`). The model consists of names for
the countable-support iteration of Sacks forcing of length the successor of 𝔠, modulo an ultrafilter
that is generic for countably many dense sets.

The principle in M is stated by means of codes: for each D in M which M considers as a total
relation between reals there is a code a in M of a well-order r of ℕ, a continuous injection e, and
a continuous map f, such that for each code c in M of a projection-keeping map q for r there is a
real u in M such that M contains the pair of e(q(u)(⊥)) and f(q(u)) as a member of D. The numbers of
M are the standard ones, so that M and the real world agree on what is a code of a continuous map.
The relation r is a well-order in the real world, hence also in M. The implication from the coded
principle to `SacksReading` is the theorem `sacksReading_of_coded`.

The existence of continuous readings in the iterated Sacks model is related to the Covering Property
Axiom of K. Ciesielski and J. Pawlikowski, *The Covering Property Axiom, CPA*, Cambridge Tracts in
Mathematics 164, 2004. -/

@[expose] public section

open Set Topology Cardinal Toolkit.Foundations.Topology
open Papers.DixmierSpectra260926319v2.ModelTheory

namespace Toolkit.Foundations.SetTheory

/-! ### Reals of a model with standard natural numbers -/

/-- [The natural numbers of the structure M are the standard ones](goal). -/
structure StandardNaturals (M : MembershipModel) where
  /-- The set of the natural numbers of M. -/
  omega : M.Carrier
  /-- The natural number n of M. -/
  numeral : ℕ → M.Carrier
  isEmptySet_zero : M.IsEmptySet (numeral 0)
  isSuccessor_succ : ∀ n, M.IsSuccessor (numeral n) (numeral (n + 1))
  mem_omega_iff : ∀ x, M.mem x omega ↔ ∃ n, x = numeral n

namespace StandardNaturals

variable {M : MembershipModel} (O : StandardNaturals M)

/-- [The element a of M is a set of natural numbers](goal). -/
def IsSubset (a : M.Carrier) : Prop := ∀ x, M.mem x a → M.mem x O.omega

/-- [The element a of M is the set of natural numbers that is given by the real x](goal). -/
def IsReal (a : M.Carrier) (x : ℕ → Bool) : Prop :=
  O.IsSubset a ∧ ∀ n, M.mem (O.numeral n) a ↔ x n = true

/-- [The reals of the model M](goal). -/
def reals : Set (ℕ → Bool) := {x | ∃ a, O.IsReal a x}

/-- [The pair of the reals x and y is a member of D in the model M](goal). -/
def Related (D : M.Carrier) (x y : ℕ → Bool) : Prop :=
  ∃ a b p, O.IsReal a x ∧ O.IsReal b y ∧ M.IsKuratowskiPair a b p ∧ M.mem p D

/-- [The reading principle holds in M](goal): for each D that is a total relation between reals in
M, the coded reading principle holds for the relation D relative to the reals of M. -/
def SatisfiesReading : Prop :=
  ∀ D : M.Carrier,
    (∀ a, O.IsSubset a → ∃ b p, O.IsSubset b ∧ M.IsKuratowskiPair a b p ∧ M.mem p D) →
      CodedReading O.reals (O.Related D)

variable {O}

theorem IsReal.unique (hM : M.SatisfiesZFC) {a b : M.Carrier} {x : ℕ → Bool} (ha : O.IsReal a x)
    (hb : O.IsReal b x) : a = b := by
  refine hM.extensionality _ _ fun z ↦ ?_
  have key {a b : M.Carrier} (ha : O.IsReal a x) (hb : O.IsReal b x) (hz : M.mem z a) :
      M.mem z b := by
    obtain ⟨n, rfl⟩ := (O.mem_omega_iff z).1 (ha.1 z hz)
    exact (hb.2 n).2 ((ha.2 n).1 hz)
  exact ⟨key ha hb, key hb ha⟩

theorem IsSubset.exists_isReal {a : M.Carrier} (ha : O.IsSubset a) : ∃ x, O.IsReal a x := by
  classical
  exact ⟨fun n ↦ decide (M.mem (O.numeral n) a), ha, fun n ↦ by simp⟩

end StandardNaturals

open BooleanValuedTruth (BooleanUltrafilter)
open BooleanUltrafilterLemmas BooleanName ForcingAlgebra SacksCondition

/-! ### Forced relations between names of reals -/

section Forced

variable {κ : Type} [LinearOrder κ]

theorem forces_eqV_trans {p : SacksCondition κ} {a b c : BooleanName (SacksAlgebra κ)}
    (h : Forces p (eqV a b)) (h' : Forces p (eqV b c)) : Forces p (eqV a c) :=
  (forces_inf_iff.2 ⟨h, h'⟩).of_le (eqV_trans a b c)

theorem forces_eqV_symm {p : SacksCondition κ} {a b : BooleanName (SacksAlgebra κ)}
    (h : Forces p (eqV a b)) : Forces p (eqV b a) := by rwa [eqV_comm]

theorem forces_eqV_refl (p : SacksCondition κ) (a : BooleanName (SacksAlgebra κ)) :
    Forces p (eqV a a) := by simp [eqV_refl]

/-- [A name that is equal to the name of h at p](hyp:h) [is equal to the name of h ∘ ψ at
p ∘ ψ](goal). -/
theorem forces_eqV_comp {p : SacksCondition κ} {z : BooleanName (SacksAlgebra κ)}
    {k : CantorPower κ → ℕ → Bool} (hk : Continuous k) (h : Forces p (eqV z (realName p k)))
    (ψ : SacksCondition κ) :
    Forces (p.comp ψ) (eqV z (realName (p.comp ψ) fun x ↦ k (ψ.1 x))) :=
  forces_eqV_trans (h.mono (comp_le p ψ)) (forces_eqV_realName_comp p ψ hk)

theorem inf_memV_kpairN_le (a b a' b' D : BooleanName (SacksAlgebra κ)) :
    eqV a a' ⊓ eqV b b' ⊓ memV (kpairN a b) D ≤ memV (kpairN a' b') D :=
  (inf_le_inf_right _ (kpairN_congr a b a' b')).trans (eqV_inf_memV_le' _ _ _)

/-- [The condition p forces that the pair of the names of h and k is a member of D](goal). -/
def ForcesPair (D : BooleanName (SacksAlgebra κ)) (p : ProjectionKeeping κ)
    (h k : CantorPower κ → ℕ → Bool) : Prop :=
  ∃ hp : p.CountablySupported,
    Forces (of p hp) (memV (kpairN (realName (of p hp) h) (realName (of p hp) k)) D)

theorem ForcesPair.comp {D : BooleanName (SacksAlgebra κ)} (p q : ProjectionKeeping κ)
    (h k : CantorPower κ → ℕ → Bool) (hq : q.CountablySupported) (hh : Continuous h)
    (hk : Continuous k) (hT : ForcesPair D p h k) : ForcesPair D (p.comp q) (h ∘ q) (k ∘ q) := by
  obtain ⟨hp, hT⟩ := hT
  refine ⟨hp.comp hq, ?_⟩
  have h1 := forces_eqV_realName_comp (of p hp) (of q hq) hh
  have h2 := forces_eqV_realName_comp (of p hp) (of q hq) hk
  exact (forces_inf_iff.2 ⟨forces_inf_iff.2 ⟨h1, h2⟩, hT.mono (comp_le _ (of q hq))⟩).of_le
    (inf_memV_kpairN_le _ _ _ _ _)

/-- [The Boolean value that D is a total relation between the reals](goal). -/
noncomputable def totalV (D : BooleanName (SacksAlgebra κ)) : SacksAlgebra κ :=
  ⨅ a, subV a ⇨ ⨆ b, subV b ⊓ memV (kpairN a b) D

/-- If [p forces that D is total](hyp:hp), then [each name h of a real is related to some name k
below p](goal). -/
theorem exists_forcesPair {D : BooleanName (SacksAlgebra κ)} {p : SacksCondition κ}
    (hp : Forces p (totalV D)) {h : CantorPower κ → ℕ → Bool} (hh : Continuous h) :
    ∃ q : ProjectionKeeping κ, q.CountablySupported ∧
      ∃ k, Continuous k ∧ ForcesPair D (p.1.comp q) (h ∘ q) k := by
  have h1 := forces_himp_iff.1 (forces_iInf_iff.1 hp (realName p h)) p le_rfl (by simp)
  obtain ⟨_, ⟨ψ, rfl⟩, b, hb⟩ := forces_iSup_iff.1 h1 p le_rfl
  obtain ⟨hb, hb'⟩ := forces_inf_iff.1 hb
  obtain ⟨ψ', k, hk, hk'⟩ := exists_read hb
  refine ⟨(ψ.comp ψ').1, (ψ.comp ψ').2, k, hk, (p.comp (ψ.comp ψ')).2, ?_⟩
  refine (forces_inf_iff.2 ⟨forces_inf_iff.2 ⟨forces_eqV_realName_comp p (ψ.comp ψ') hh, hk'⟩,
    hb'.mono (comp_le (p.comp ψ) ψ')⟩).of_le (inf_memV_kpairN_le _ _ _ _ _)

/-- The condition p with the name a [is a reading stage for D](goal), see `exists_reading_stage`. -/
structure IsReadingStage (D : BooleanName (SacksAlgebra κ)) (p : SacksCondition κ)
    (r : ℕ → ℕ → Prop) (a : CantorPower κ → ReadPlace → ℕ) : Prop where
  isWellOrder : IsWellOrder ℕ r
  continuous : Continuous a
  rel_eq : ∀ x, readRel (a x) = r
  injective : ∀ x, Function.Injective (readRoot (a x))
  exists_pair : ∀ ψ : ProjectionKeeping κ, ψ.CountablySupported →
    ∀ c : CantorPower κ → MapPlace ⊕ MapPlace → ℕ, Continuous c → (∀ x, c x ∈ testCodes r) →
      ∃ χ : ProjectionKeeping κ, χ.CountablySupported ∧
        ∃ u : CantorPower κ → ℕ → Bool, Continuous u ∧ ForcesPair D ((p.1.comp ψ).comp χ)
          (fun x ↦ readRoot (a (ψ (χ x))) (rootPart (testMap (a (ψ (χ x))) (c (χ x)) (u x))))
          (fun x ↦ readValue (a (ψ (χ x))) (testMap (a (ψ (χ x))) (c (χ x)) (u x)))

/-- [Below a condition that forces that D is total](hyp:hp) [there is a reading stage](goal). -/
theorem exists_isReadingStage [WellFoundedLT κ] (hκ : 𝔠 < #κ) (hI : ∀ a : κ, #(Iic a) ≤ 𝔠)
    {D : BooleanName (SacksAlgebra κ)} {p : SacksCondition κ} (hp : Forces p (totalV D)) :
    ∃ ψ r a, IsReadingStage D (p.comp ψ) r a := by
  obtain ⟨ψ, hψ, r, a, hr, ha, har, hai, h⟩ := exists_reading_stage hκ hI
    (T := ForcesPair D) (p₀ := p.1) ForcesPair.comp fun h hh ↦ exists_forcesPair hp hh
  exact ⟨of ψ hψ, r, a, hr, ha, har, hai, h⟩

/-! ### The names of the codes and of the solutions -/

/-- [The Boolean value that z is the code given by some reading stage for D](goal). -/
noncomputable def stageV (D z : BooleanName (SacksAlgebra κ)) : SacksAlgebra κ :=
  ⨆ t : {t : SacksCondition κ × (ℕ → ℕ → Prop) × (CantorPower κ → ReadPlace → ℕ) //
    IsReadingStage D t.1 t.2.1 t.2.2},
    value t.1.1 ⊓ eqV z (realName t.1.1 fun x ↦ graphReal (t.1.2.2 x))

theorem extensional_stageV (D : BooleanName (SacksAlgebra κ)) : Extensional (stageV D) :=
  .iSup fun _ ↦ (Extensional.const _).inf (.eqV_left _)

/-- [A name of a code that is given by a reading stage for D with the largest possible
value](goal). -/
noncomputable def codeN (D : BooleanName (SacksAlgebra κ)) : BooleanName (SacksAlgebra κ) :=
  (extensional_stageV D).exists_eq_iSup.choose

theorem totalV_le_stageV [WellFoundedLT κ] (hκ : 𝔠 < #κ) (hI : ∀ a : κ, #(Iic a) ≤ 𝔠)
    (D : BooleanName (SacksAlgebra κ)) : totalV D ≤ stageV D (codeN D) := by
  refine le_iff.2 fun p hp ↦ forces_iff_dense.2 fun q hq ↦ ?_
  obtain ⟨ψ, r, a, h⟩ := exists_isReadingStage hκ hI (hp.mono hq)
  refine ⟨q.comp ψ, comp_le _ _, ?_⟩
  rw [codeN, (extensional_stageV D).exists_eq_iSup.choose_spec]
  have h1 : Forces (q.comp ψ) (stageV D (realName (q.comp ψ) fun x ↦ graphReal (a x))) :=
    (forces_inf_iff.2 ⟨forces_value _, forces_eqV_refl _ _⟩).of_le
      (le_iSup (fun t : {t : SacksCondition κ × (ℕ → ℕ → Prop) × (CantorPower κ → ReadPlace → ℕ) //
        IsReadingStage D t.1 t.2.1 t.2.2} ↦ value t.1.1 ⊓ eqV _ (realName t.1.1 fun x ↦
          graphReal (t.1.2.2 x))) ⟨⟨q.comp ψ, r, a⟩, h⟩)
  exact h1.of_le (le_iSup (stageV D) _)

/-- The data of a solution: a condition and names of the codes a and c and of the real u. -/
abbrev SolutionData (κ : Type) [LinearOrder κ] : Type := SacksCondition κ ×
  (CantorPower κ → ReadPlace → ℕ) × (CantorPower κ → MapPlace ⊕ MapPlace → ℕ) ×
    (CantorPower κ → ℕ → Bool)

/-- [The real e(q(u)(⊥)) of a solution](goal). -/
noncomputable def SolutionData.root (t : SolutionData κ) (x : CantorPower κ) : ℕ → Bool :=
  readRoot (t.2.1 x) (rootPart (testMap (t.2.1 x) (t.2.2.1 x) (t.2.2.2 x)))

/-- [The real f(q(u)) of a solution](goal). -/
noncomputable def SolutionData.value (t : SolutionData κ) (x : CantorPower κ) : ℕ → Bool :=
  readValue (t.2.1 x) (testMap (t.2.1 x) (t.2.2.1 x) (t.2.2.2 x))

/-- [The real that consists of the parts u, e(q(u)(⊥)) and f(q(u))](goal). -/
noncomputable def SolutionData.join (t : SolutionData κ) (x : CantorPower κ) : ℕ → Bool := fun n ↦
  match (Nat.unpair n).1 with
  | 0 => t.2.2.2 x (Nat.unpair n).2
  | 1 => t.root x (Nat.unpair n).2
  | _ => t.value x (Nat.unpair n).2

/-- [The data are continuous, the relation of a doesn't depend on the point, and the condition
forces that the pair of e(q(u)(⊥)) and f(q(u)) is a member of D](goal). -/
structure SolutionData.IsSolution (t : SolutionData κ) (D : BooleanName (SacksAlgebra κ)) :
    Prop where
  continuous_code : Continuous t.2.1
  continuous_test : Continuous t.2.2.1
  continuous_real : Continuous t.2.2.2
  continuous_join : Continuous t.join
  forcesPair : ForcesPair D t.1.1 t.root t.value

/-- [The part of the Boolean value `solutionV` that is given by the data t](goal). -/
noncomputable def solutionPart (a c z : BooleanName (SacksAlgebra κ)) (t : SolutionData κ) :
    SacksAlgebra κ :=
  ForcingAlgebra.value t.1 ⊓ eqV a (realName t.1 fun x ↦ graphReal (t.2.1 x)) ⊓
    eqV c (realName t.1 fun x ↦ graphReal (t.2.2.1 x)) ⊓ eqV z (realName t.1 t.join)

/-- [The Boolean value that z is a solution for D and the codes a and c](goal). -/
noncomputable def solutionV (D a c z : BooleanName (SacksAlgebra κ)) : SacksAlgebra κ :=
  ⨆ t : {t : SolutionData κ // t.IsSolution D}, solutionPart a c z t.1

theorem extensional_solutionV (D a c : BooleanName (SacksAlgebra κ)) :
    Extensional (solutionV D a c) := .iSup fun _ ↦ (Extensional.const _).inf (.eqV_left _)

/-- [A name of a solution with the largest possible value](goal). -/
noncomputable def solutionN (D a c : BooleanName (SacksAlgebra κ)) :
    BooleanName (SacksAlgebra κ) := (extensional_solutionV D a c).exists_eq_iSup.choose

/-- The data of a name c that is not a code: a condition, a name of the code a, and a name of c. -/
abbrev FailureData (κ : Type) [LinearOrder κ] : Type := SacksCondition κ ×
  (CantorPower κ → ReadPlace → ℕ) × (CantorPower κ → ℕ → Bool)

/-- [The data are continuous, and c is not a code of a projection-keeping map for the relation of
a](goal). -/
def FailureData.IsFailure (t : FailureData κ) : Prop :=
  Continuous t.2.1 ∧ Continuous t.2.2 ∧
    ∀ x, t.2.2 x ∉ graphReal '' testCodes (readRel (t.2.1 x))

/-- [The part of the Boolean value that c is not a code that is given by the data t](goal). -/
noncomputable def failurePart (a c : BooleanName (SacksAlgebra κ)) (t : FailureData κ) :
    SacksAlgebra κ :=
  ForcingAlgebra.value t.1 ⊓ eqV a (realName t.1 fun x ↦ graphReal (t.2.1 x)) ⊓
    eqV c (realName t.1 t.2.2)

/-- [The Boolean value that c is not a code of a projection-keeping map](goal). -/
noncomputable def failureV (a c : BooleanName (SacksAlgebra κ)) : SacksAlgebra κ :=
  ⨆ t : {t : FailureData κ // t.IsFailure}, failurePart a c t.1

/-- Let [the condition p with the name a₀ be a reading stage for D](hyp:h), and let c be [a name of
a subset of ω](hyp:hc). To the extent that a is equal to a₀, [there is a solution, or c is not a
code](goal). -/
theorem IsReadingStage.le_sup {D : BooleanName (SacksAlgebra κ)} {p : SacksCondition κ}
    {r : ℕ → ℕ → Prop} {a₀ : CantorPower κ → ReadPlace → ℕ} (h : IsReadingStage D p r a₀)
    (a : BooleanName (SacksAlgebra κ)) {c : BooleanName (SacksAlgebra κ)} (hc : subV c = ⊤) :
    value p ⊓ eqV a (realName p fun x ↦ graphReal (a₀ x)) ≤
      solutionV D a c (solutionN D a c) ⊔ failureV a c := by
  have hga : Continuous fun x ↦ graphReal (a₀ x) := continuous_graphReal.comp h.continuous
  refine le_iff.2 fun q hq ↦ forces_iff_dense.2 fun q' hq' ↦ ?_
  obtain ⟨hq, hqa⟩ := forces_inf_iff.1 (Forces.mono hq hq')
  obtain ⟨s, hs, ψ, rfl⟩ := forces_value_iff.1 hq q' le_rfl
  have hsa : Forces (p.comp ψ) (eqV a (realName (p.comp ψ) fun x ↦ graphReal (a₀ (ψ.1 x)))) :=
    forces_eqV_trans (hqa.mono hs) (forces_eqV_realName_comp p ψ hga)
  obtain ⟨ψ₁, k, hk, hck⟩ := exists_read (p := p.comp ψ) (a := c) (by simp [hc])
  obtain ⟨ψ₂, hψ₂, h2⟩ := exists_graphReal_reading hk (isClosed_testCodes r)
  let ψ₂' : SacksCondition κ := of ψ₂ hψ₂
  let Ψ : SacksCondition κ := (ψ.comp ψ₁).comp ψ₂'
  have haΨ : Continuous fun x ↦ a₀ (Ψ.1 x) := h.continuous.comp Ψ.1.continuous
  have hsa' : Forces (p.comp Ψ) (eqV a (realName (p.comp Ψ) fun x ↦ graphReal (a₀ (Ψ.1 x)))) :=
    forces_eqV_comp (p := p.comp ψ) (hga.comp ψ.1.continuous) hsa (ψ₁.comp ψ₂')
  have hck' : Forces (p.comp Ψ) (eqV c (realName (p.comp Ψ) fun x ↦ k (ψ₂ x))) :=
    forces_eqV_comp (p := (p.comp ψ).comp ψ₁) hk hck ψ₂'
  have hΨ : p.comp Ψ ≤ q' :=
    (show p.comp Ψ ≤ p.comp ψ from comp_le (p.comp ψ) (ψ₁.comp ψ₂')).trans hs
  rcases h2 with h2 | ⟨c', hc', hc'r, h2⟩
  · refine ⟨p.comp Ψ, hΨ, Forces.of_le ?_ le_sup_right⟩
    let t : FailureData κ := ⟨p.comp Ψ, fun x ↦ a₀ (Ψ.1 x), fun x ↦ k (ψ₂ x)⟩
    have ht : t.IsFailure := ⟨haΨ, hk.comp ψ₂.continuous, fun x ↦ by
      change k (ψ₂ x) ∉ graphReal '' testCodes (readRel (a₀ (Ψ.1 x)))
      rw [h.rel_eq]
      exact h2 x⟩
    exact (forces_inf_iff.2 ⟨forces_inf_iff.2 ⟨forces_value _, hsa'⟩, hck'⟩).of_le
      (le_iSup (fun t : {t : FailureData κ // t.IsFailure} ↦ failurePart a c t.1) ⟨t, ht⟩)
  · obtain ⟨χ, hχ, u, hu, hT⟩ := h.exists_pair Ψ.1 Ψ.2 c' hc' hc'r
    let χ' : SacksCondition κ := of χ hχ
    refine ⟨(p.comp Ψ).comp χ', (comp_le _ _).trans hΨ, Forces.of_le ?_ le_sup_left⟩
    let t : SolutionData κ :=
      ⟨(p.comp Ψ).comp χ', fun x ↦ a₀ (Ψ.1 (χ x)), fun x ↦ c' (χ x), u⟩
    have ht1 : Continuous t.2.1 := haΨ.comp χ.continuous
    have ht2 : Continuous t.2.2.1 := hc'.comp χ.continuous
    have htest : Continuous fun x ↦ testMap (t.2.1 x) (t.2.2.1 x) (t.2.2.2 x) := by
      have h3 (x : CantorPower κ) : readRel (t.2.1 x) = r := h.rel_eq _
      simp only [testMap, h3]
      exact (continuous_evalCode (Visible r)).comp (f := fun x ↦ (t.2.2.1 x ∘ Sum.inl, t.2.2.2 x))
        ((continuous_pi fun q ↦ (continuous_apply (Sum.inl q)).comp ht2).prodMk hu)
    have hroot : Continuous t.root :=
      continuous_readRoot.comp (ht1.prodMk (continuous_rootPart.comp htest))
    have hvalue : Continuous t.value := continuous_readValue.comp (ht1.prodMk htest)
    have hjoin : Continuous t.join := by
      refine continuous_pi fun n ↦ ?_
      simp only [SolutionData.join]
      split
      · exact (continuous_apply _).comp hu
      · exact (continuous_apply _).comp hroot
      · exact (continuous_apply _).comp hvalue
    have ht : t.IsSolution D := ⟨ht1, ht2, hu, hjoin, hT⟩
    have hsa'' := forces_eqV_comp (continuous_graphReal.comp haΨ) hsa' χ'
    have hck'' : Forces ((p.comp Ψ).comp χ')
        (eqV c (realName ((p.comp Ψ).comp χ') fun x ↦ graphReal (c' (χ x)))) := by
      have h3 := forces_eqV_comp (hk.comp ψ₂.continuous) hck' χ'
      simp only [Function.comp_apply, h2] at h3
      exact h3
    let z : BooleanName (SacksAlgebra κ) := realName ((p.comp Ψ).comp χ') t.join
    have h0 : Forces ((p.comp Ψ).comp χ') (solutionPart a c z t) :=
      forces_inf_iff.2 ⟨forces_inf_iff.2 ⟨forces_inf_iff.2 ⟨forces_value _, hsa''⟩, hck''⟩,
        forces_eqV_refl _ _⟩
    have h1 : Forces ((p.comp Ψ).comp χ') (solutionV D a c z) := h0.of_le
      (le_iSup (fun t : {t : SolutionData κ // t.IsSolution D} ↦ solutionPart a c z t.1) ⟨t, ht⟩)
    rw [solutionN, (extensional_solutionV D a c).exists_eq_iSup.choose_spec]
    exact h1.of_le (le_iSup (solutionV D a c) _)

omit [LinearOrder κ] in
theorem compl_iInf_himp {B : Type*} [CompleteBooleanAlgebra B] {ι : Sort*} (f g : ι → B) :
    (⨅ i, f i ⇨ g i)ᶜ = ⨆ i, f i ⊓ (g i)ᶜ := by
  rw [compl_iInf]
  exact iSup_congr fun i ↦ by rw [himp_eq, compl_sup, compl_compl, inf_comm]

/-- [The Boolean value that a is a real that is not related to any real by D](goal). -/
noncomputable def unrelatedV (D a : BooleanName (SacksAlgebra κ)) : SacksAlgebra κ :=
  subV a ⊓ (⨆ b, subV b ⊓ memV (kpairN a b) D)ᶜ

theorem extensional_unrelatedV (D : BooleanName (SacksAlgebra κ)) : Extensional (unrelatedV D) :=
  extensional_subV.inf (Extensional.iSup fun b ↦
    (Extensional.const _).inf ((Extensional.memV_left D).kpairN_left b)).compl

/-- [A name of a real that is not related to any real by D, with the largest possible
value](goal). -/
noncomputable def unrelatedN (D : BooleanName (SacksAlgebra κ)) : BooleanName (SacksAlgebra κ) :=
  (extensional_unrelatedV D).exists_eq_iSup.choose

theorem unrelatedV_unrelatedN (D : BooleanName (SacksAlgebra κ)) :
    unrelatedV D (unrelatedN D) = (totalV D)ᶜ := by
  rw [unrelatedN, (extensional_unrelatedV D).exists_eq_iSup.choose_spec]
  exact (compl_iInf_himp _ _).symm

/-! ### The countable model -/

/-- [The operations under which the set of the names of the model is closed](goal). -/
noncomputable def modelOp (κ : Type) [LinearOrder κ] :
    ℕ → List (BooleanName (SacksAlgebra κ)) → BooleanName (SacksAlgebra κ)
  | 0, [] => omegaN
  | 1, [D] => codeN D
  | 2, [D, a, c] => solutionN D a c
  | 3, [a, b] => pairN a b
  | 4, [D] => unrelatedN D
  | 5, [a] => realN fun n ↦ memV (natN n) a
  | n + 6, [] => natN n
  | n + 6, [a] => partN n a
  | _, _ => emptyN

/-- [The suprema that the ultrafilter of the model respects](goal). -/
noncomputable def modelSup (κ : Type) [LinearOrder κ] :
    ℕ → List (BooleanName (SacksAlgebra κ)) → Set (SacksAlgebra κ)
  | 0, [D] => range fun t : {t : SacksCondition κ × (ℕ → ℕ → Prop) ×
      (CantorPower κ → ReadPlace → ℕ) // IsReadingStage D t.1 t.2.1 t.2.2} ↦
        value t.1.1 ⊓ eqV (codeN D) (realName t.1.1 fun x ↦ graphReal (t.1.2.2 x))
  | 1, [D, a, c] => range (fun t : {t : SolutionData κ // t.IsSolution D} ↦
      solutionPart a c (solutionN D a c) t.1) ∪
        range fun t : {t : FailureData κ // t.IsFailure} ↦ failurePart a c t.1
  | 2, [a] => range fun n : ℕ ↦ eqV a (natN n)
  | _, _ => ∅

end Forced

/-- [Two names of subsets of ω](hyp:h) that are equal modulo the ultrafilter [to the name of h at
p](hyp:h) [have the value h(g) at the generic point g](goal). -/
theorem realOf_eq_of_mem {κ : Type} [LinearOrder κ] {U : BooleanUltrafilter (SacksAlgebra κ)}
    {p : SacksCondition κ} {g : CantorPower κ}
    (hg : ∀ h : CantorPower κ → ℕ → Bool, Continuous h → realOf U (realName p h) = h g)
    {z : BooleanName (SacksAlgebra κ)} {h : CantorPower κ → ℕ → Bool} (hh : Continuous h)
    (hz : eqV z (realName p h) ∈ U.carrier) : realOf U z = h g :=
  (realOf_congr U hz).trans (hg h hh)

/-- Let κ be a well-order with [more than 𝔠 elements](hyp:hκ), such that [each of them has at most 𝔠
predecessors](hyp:hI). [Then the iterated Sacks forcing of length κ gives a countable model of ZFC
with standard natural numbers in which the reading principle holds](goal). -/
theorem exists_sacksModel_of_index {κ : Type} [LinearOrder κ] [WellFoundedLT κ] (hκ : 𝔠 < #κ)
    (hI : ∀ a : κ, #(Iic a) ≤ 𝔠) : ∃ (M : MembershipModel.{1}) (O : StandardNaturals M),
      Countable M.Carrier ∧ M.SatisfiesZFC ∧ O.SatisfiesReading := by
  let p₀ : SacksCondition κ := of (.id κ) .id
  obtain ⟨N, U, hNc, hNw, hop, -, hsup⟩ := BooleanName.exists_countable_generic (modelOp κ)
    (modelSup κ) (value_ne_bot p₀)
  have hZFC : (nameModel U N).SatisfiesZFC := satisfiesZFC_nameModel U hNw
  -- the closure properties of the set of names
  have hω : omegaN ∈ N := hop 0 [] (by simp)
  have hnat (n : ℕ) : natN n ∈ N := hop (n + 6) [] (by simp)
  have hpair {a b : BooleanName (SacksAlgebra κ)} (ha : a ∈ N) (hb : b ∈ N) : pairN a b ∈ N :=
    hop 3 [a, b] (by simp [ha, hb])
  have hkpair {a b : BooleanName (SacksAlgebra κ)} (ha : a ∈ N) (hb : b ∈ N) : kpairN a b ∈ N :=
    hpair (hpair ha ha) (hpair ha hb)
  have hpart (n : ℕ) {a : BooleanName (SacksAlgebra κ)} (ha : a ∈ N) : partN n a ∈ N :=
    hop (n + 6) [a] (by simp [ha])
  have hreal {a : BooleanName (SacksAlgebra κ)} (ha : a ∈ N) :
      (realN fun n ↦ memV (natN n) a) ∈ N := hop 5 [a] (by simp [ha])
  -- the natural numbers of the model
  let O : StandardNaturals (nameModel U N) :=
    { omega := nameClass U ⟨omegaN, hω⟩
      numeral := fun n ↦ nameClass U ⟨natN n, hnat n⟩
      isEmptySet_zero := fun x ↦ by
        obtain ⟨w, rfl⟩ := nameClass_surjective U x
        rw [mem_nameClass_iff]
        change memV w.1 emptyN ∉ U.carrier
        rw [memV_emptyN]
        exact U.bot_not_mem
      isSuccessor_succ := fun n x ↦ by
        obtain ⟨w, rfl⟩ := nameClass_surjective U x
        rw [mem_nameClass_iff, mem_nameClass_iff, nameClass_eq_iff]
        change memV w.1 (succN (natN n)) ∈ U.carrier ↔ _
        rw [memV_succN, U.sup_mem_iff]
      mem_omega_iff := fun x ↦ by
        obtain ⟨w, rfl⟩ := nameClass_surjective U x
        rw [mem_nameClass_iff]
        simp only [nameClass_eq_iff]
        refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ U.upward ?_ hn⟩
        · obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hsup 2 [w.1] (by simp) (by
            change sSup (range fun n : ℕ ↦ eqV w.1 (natN n)) ∈ U.carrier
            rwa [sSup_range, ← memV_omegaN])
          exact ⟨n, hn⟩
        · rw [memV_omegaN]
          exact le_iSup (fun n : ℕ ↦ eqV w.1 (natN n)) n }
  refine ⟨nameModel U N, O, ?_, hZFC, ?_⟩
  · have : Countable N := hNc
    exact (nameClass_surjective U).countable
  -- the reals of the model
  have hisReal (a : N) (ha : subV a.1 ∈ U.carrier) :
      O.IsReal (nameClass U a) (realOf U a.1) := by
    refine ⟨fun x hx ↦ ?_, fun n ↦ (realOf_eq_true_iff U).symm⟩
    obtain ⟨w, rfl⟩ := nameClass_surjective U x
    exact (himp_mem_iff U).1 (U.upward (iInf_le _ w.1) ha) hx
  have hexReal {a : (nameModel U N).Carrier} {x : ℕ → Bool} (ha : O.IsReal a x) :
      ∃ a' : N, subV a'.1 = ⊤ ∧ nameClass U a' = a ∧ realOf U a'.1 = x := by
    obtain ⟨w, rfl⟩ := nameClass_surjective U a
    have h1 : realOf U (realN fun n ↦ memV (natN n) w.1) = x := funext fun n ↦ by
      rw [Bool.eq_iff_iff, realOf_eq_true_iff, memV_natN_realN]
      exact ha.2 n
    let a' : N := ⟨realN fun n ↦ memV (natN n) w.1, hreal w.2⟩
    have h2 : subV a'.1 = ⊤ := subV_realN fun n ↦ memV (natN n) w.1
    have h3 : O.IsReal (nameClass U a') (realOf U a'.1) := hisReal a' (h2 ▸ U.top_mem)
    have h4 : realOf U a'.1 = x := h1
    exact ⟨a', h2, StandardNaturals.IsReal.unique hZFC (h4 ▸ h3) ha, h4⟩
  have hkpair' (a b : N) : (nameModel U N).IsKuratowskiPair (nameClass U a) (nameClass U b)
      (nameClass U ⟨kpairN a.1 b.1, hkpair a.2 b.2⟩) := by
    have hun (a b : N) : (nameModel U N).IsUnorderedPair (nameClass U a) (nameClass U b)
        (nameClass U ⟨pairN a.1 b.1, hpair a.2 b.2⟩) := fun x ↦ by
      obtain ⟨w, rfl⟩ := nameClass_surjective U x
      rw [mem_nameClass_iff, memV_pairN, U.sup_mem_iff, nameClass_eq_iff, nameClass_eq_iff]
    exact ⟨nameClass U ⟨pairN a.1 a.1, hpair a.2 a.2⟩, nameClass U ⟨pairN a.1 b.1, hpair a.2 b.2⟩,
      fun x ↦ (hun a a x).trans (or_self_iff), hun a b,
      hun ⟨pairN a.1 a.1, hpair a.2 a.2⟩ ⟨pairN a.1 b.1, hpair a.2 b.2⟩⟩
  intro D' hD'
  obtain ⟨⟨D, hD⟩, rfl⟩ := nameClass_surjective U D'
  -- the relation D is total with a value in the ultrafilter
  have htot : totalV D ∈ U.carrier := by
    by_contra hcon
    rw [← U.compl_mem_iff, ← unrelatedV_unrelatedN] at hcon
    obtain ⟨hcon, hcon'⟩ := (inf_mem_iff U).1 hcon
    let a : N := ⟨unrelatedN D, hop 4 [D] (by simp [hD])⟩
    obtain ⟨b, q, hb, hq, hqD⟩ := hD' (nameClass U a) (hisReal a hcon).1
    obtain ⟨y, hy⟩ := hb.exists_isReal
    obtain ⟨b', hb', rfl, -⟩ := hexReal hy
    rw [MembershipRecursion.pair_unique (ModelZF.satisfiesZF_of_satisfiesZFC hZFC) hq
      (hkpair' a b')] at hqD
    refine (U.compl_mem_iff _).1 hcon' (U.upward
      (le_iSup (fun b ↦ subV b ⊓ memV (kpairN (unrelatedN D) b) D) b'.1) ?_)
    exact U.inf_mem (hb' ▸ U.top_mem) hqD
  -- the code of the triple (r, e, f)
  obtain ⟨_, ⟨⟨⟨p₁, r, a₁⟩, hstage⟩, rfl⟩, h1⟩ := hsup 0 [D] (by simp [hD]) (by
    change sSup (range _) ∈ U.carrier
    rw [sSup_range]
    exact U.upward (totalV_le_stageV hκ hI D) htot)
  dsimp only at hstage h1
  obtain ⟨h1p, h1a⟩ := (inf_mem_iff U).1 h1
  obtain ⟨g₁, hg₁⟩ := exists_genericPoint U h1p
  let a : N := ⟨codeN D, hop 1 [D] (by simp [hD])⟩
  have hga : Continuous fun x ↦ graphReal (a₁ x) := continuous_graphReal.comp hstage.continuous
  have ha : realOf U a.1 = graphReal (a₁ g₁) := realOf_eq_of_mem hg₁ hga h1a
  have hsubV {z : BooleanName (SacksAlgebra κ)} {p : SacksCondition κ}
      {h : CantorPower κ → ℕ → Bool} (hz : eqV z (realName p h) ∈ U.carrier) :
      subV z ∈ U.carrier := by
    rw [eqV_comm] at hz
    refine U.upward (extensional_subV _ _) (U.inf_mem hz ?_)
    rw [subV_realName]
    exact U.top_mem
  refine ⟨a₁ g₁, ⟨_, ha ▸ hisReal a (hsubV h1a)⟩, ?_, hstage.injective g₁, ?_⟩
  · rw [hstage.rel_eq]
    exact hstage.isWellOrder
  -- the solution for a code c in the model
  rintro c₀ hc₀ ⟨c', hc'⟩
  obtain ⟨c, hc, -, hcr⟩ := hexReal hc'
  have h2 : sSup (modelSup κ 1 [D, a.1, c.1]) ∈ U.carrier := by
    change sSup (range _ ∪ range _) ∈ U.carrier
    rw [sSup_union, sSup_range, sSup_range]
    exact U.upward (hstage.le_sup a.1 hc) h1
  obtain ⟨_, ⟨⟨t, ht⟩, rfl⟩ | ⟨⟨t, ht⟩, rfl⟩, h3⟩ := hsup 1 [D, a.1, c.1] (by simp [hD]) h2
  · dsimp only [solutionPart] at h3
    obtain ⟨h3, h3z⟩ := (inf_mem_iff U).1 h3
    obtain ⟨h3, h3c⟩ := (inf_mem_iff U).1 h3
    obtain ⟨h3p, h3a⟩ := (inf_mem_iff U).1 h3
    obtain ⟨g, hg⟩ := exists_genericPoint U h3p
    have ha' : t.2.1 g = a₁ g₁ := graphReal_injective (Eq.trans
      (realOf_eq_of_mem hg (continuous_graphReal.comp ht.continuous_code) h3a).symm ha)
    have hc'' : t.2.2.1 g = c₀ := graphReal_injective (Eq.trans
      (realOf_eq_of_mem hg (continuous_graphReal.comp ht.continuous_test) h3c).symm hcr)
    let z : N := ⟨solutionN D a.1 c.1, hop 2 [D, a.1, c.1] (by simp [hD])⟩
    have hz : realOf U z.1 = t.join g := realOf_eq_of_mem hg ht.continuous_join h3z
    have hzpart (i : ℕ) : O.IsReal (nameClass U ⟨partN i z.1, hpart i z.2⟩)
        fun n ↦ t.join g (Nat.pair i n) := by
      have h3 : subV (partN i z.1) = ⊤ := subV_realN _
      have h4 := hisReal ⟨partN i z.1, hpart i z.2⟩ (h3 ▸ U.top_mem)
      have h5 : realOf U (partN i z.1) = fun n ↦ t.join g (Nat.pair i n) := funext fun n ↦ by
        rw [realOf_partN, hz]
      exact h5 ▸ h4
    have h0 : (fun n ↦ t.join g (Nat.pair 0 n)) = t.2.2.2 g := funext fun n ↦ by
      simp [SolutionData.join, Nat.unpair_pair]
    have hj1 (x : CantorPower κ) : (fun n ↦ t.join x (Nat.pair 1 n)) = t.root x := funext fun n ↦ by
      simp [SolutionData.join, Nat.unpair_pair]
    have hj2 (x : CantorPower κ) : (fun n ↦ t.join x (Nat.pair 2 n)) = t.value x :=
      funext fun n ↦ by simp [SolutionData.join, Nat.unpair_pair]
    refine ⟨t.2.2.2 g, ⟨_, h0 ▸ hzpart 0⟩, _, _, _, ?_, ?_, hkpair' ⟨_, hpart 1 z.2⟩
      ⟨_, hpart 2 z.2⟩, ?_⟩
    · have h4 := hzpart 1
      rw [hj1, SolutionData.root, ha', hc''] at h4
      exact h4
    · have h4 := hzpart 2
      rw [hj2, SolutionData.value, ha', hc''] at h4
      exact h4
    · rw [mem_nameClass_iff]
      obtain ⟨hp, hT⟩ := ht.forcesPair
      have h5 (i : ℕ) (h : CantorPower κ → ℕ → Bool)
          (hj : ∀ x, (fun n ↦ t.join x (Nat.pair i n)) = h x) :
          eqV (realName t.1 h) (partN i z.1) ∈ U.carrier := by
        have h6 := forces_eqV_partN_realName t.1 i ht.continuous_join
        rw [show (fun (x : CantorPower κ) (n : ℕ) ↦ t.join x (Nat.pair i n)) = h from funext hj]
          at h6
        rw [eqV_comm]
        exact U.upward (eqV_trans _ _ _) (U.inf_mem (U.upward (partN_congr i _ _) h3z)
          (U.upward (value_le_iff.2 h6) h3p))
      exact U.upward (inf_memV_kpairN_le _ _ _ _ _) (U.inf_mem (U.inf_mem (h5 1 _ hj1) (h5 2 _ hj2))
        (U.upward (value_le_iff.2 hT) h3p))
  · dsimp only [failurePart] at h3
    obtain ⟨h3, h3c⟩ := (inf_mem_iff U).1 h3
    obtain ⟨h3p, h3a⟩ := (inf_mem_iff U).1 h3
    obtain ⟨g, hg⟩ := exists_genericPoint U h3p
    obtain ⟨ht1, ht2, ht3⟩ := ht
    have ha' : t.2.1 g = a₁ g₁ := graphReal_injective (Eq.trans
      (realOf_eq_of_mem hg (continuous_graphReal.comp ht1) h3a).symm ha)
    have hc'' : t.2.2 g = graphReal c₀ := (realOf_eq_of_mem hg ht2 h3c).symm.trans hcr
    refine absurd ⟨c₀, ?_, hc''.symm⟩ (ht3 g)
    rw [ha']
    exact hc₀

/-- **A model of the reading principle**: [there is a countable model of ZFC with standard natural
numbers in which the reading principle holds](goal). -/
theorem exists_sacksModel : ∃ (M : MembershipModel.{1}) (O : StandardNaturals M),
    Countable M.Carrier ∧ M.SatisfiesZFC ∧ O.SatisfiesReading :=
  exists_sacksModel_of_index continuum_lt_mk_continuumSucc mk_Iic_continuumSucc_le

end Toolkit.Foundations.SetTheory
