module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Amalgamation
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.CodeExtension

/-! Finite valued amalgams used in the density of coded extension tests. -/

@[expose] public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u
open scoped ENNReal

-- @node: injectivePullbackValue
/-- For [a group norm p on B](hyp:p) and [an additive homomorphism f from A to B](hyp:f)
that [is injective](hyp:hf), the [pullback group norm on A](goal) assigns to each
element the norm of its image under f. -/
def injectivePullbackValue {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (p : AddGroupNorm B) (f : A →+ B) (hf : Function.Injective f) : AddGroupNorm A :=
  { p.toAddGroupSeminorm.comp f with
    eq_zero_of_map_eq_zero' := fun _x hx ↦
      hf ((eq_zero_of_map_eq_zero p hx).trans f.map_zero.symm) }

-- @node: finite_inValuedClass
/-- If [H is a finite Abelian group annihilated by N whenever N is at least two](hyp:hH)
and [its group norm q](hyp:q) [is bounded by one when r equals one](hyp:hb), then
[H with q belongs to the valued class with diameter parameter r and exponent parameter N](goal). -/
lemma finite_inValuedClass {H : Type u} [AddCommGroup H]
    {r : ℝ≥0∞} {N : ℕ} (hH : FiniteAbelianClass H N)
    (q : AddGroupNorm H) (hb : r = 1 → ∀ h, q h ≤ 1) :
    InValuedClass H q r N := by
  have : Finite H := hH.finite
  exact countableTorsion_inValuedClass ⟨q, hb⟩ isAddTorsion_of_finite hH.annihilates

-- @node: finite_isometric_amalgam
/-- Assume [valued amalgamation](hyp:ha), [a diameter parameter r](hyp:r)
[equal to one or infinity](hyp:hr), and an exponent parameter N
[equal to zero or at least two](hyp:hN). For [finite Abelian groups H](hyp:hH) and
[C, each annihilated by N when N is at least two](hyp:hC), with group norms q and p
[bounded by one on H when r is one](hyp:hq) and [on C when r is one](hyp:hp), if
[a homomorphism from a subgroup K of H to C preserves these norms](hyp:hφ), then
[there is a finite Abelian amalgam obeying the same exponent and diameter bounds,
with injective norm-preserving maps from H and C that agree along that homomorphism](goal). -/
lemma finite_isometric_amalgam
    (ha : valuedAmalgamation.{u})
    (r : ℝ≥0∞) (hr : ValidDiameterParameter r)
    (N : ℕ) (hN : ValidExponentParameter N)
    {H C : Type u} [AddCommGroup H] [AddCommGroup C]
    (hH : FiniteAbelianClass H N) (hC : FiniteAbelianClass C N)
    (q : AddGroupNorm H) (p : AddGroupNorm C)
    (hq : r = 1 → ∀ h, q h ≤ 1) (hp : r = 1 → ∀ c, p c ≤ 1)
    (K : AddSubgroup H) (φ : K →+ C) (hφ : ∀ k, p (φ k) = q k) :
    ∃ (D : Type u) (_ : AddCommGroup D) (s : AddGroupNorm D)
      (iH : H →+ D) (iC : C →+ D),
      FiniteAbelianClass D N ∧ (r = 1 → ∀ d, s d ≤ 1) ∧
      Function.Injective iH ∧ Function.Injective iC ∧
      (∀ h, s (iH h) = q h) ∧ (∀ c, s (iC c) = p c) ∧
      ∀ k : K, iH k = iC (φ k) := by
  classical
  have : Finite H := hH.finite
  have : Finite C := hC.finite
  let qK : AddGroupNorm K := injectivePullbackValue q K.subtype K.subtype_injective
  have hK : FiniteAbelianClass K N :=
    ⟨inferInstance, fun hn k ↦ Subtype.ext (hH.annihilates hn k)⟩
  have hqK : r = 1 → ∀ k, qK k ≤ 1 := fun hr k ↦ hq hr k
  let ι : WithValue K qK →+ WithValue H q := K.subtype
  let f : WithValue K qK →+ WithValue C p := φ
  have hi : Isometry ι := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    rw [valueMetric_dist, valueMetric_dist]
    rfl
  have hf : Isometry f := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    rw [valueMetric_dist, valueMetric_dist]
    change p (φ x - φ y) = qK (x - y)
    exact (congrArg p (φ.map_sub (x : K) (y : K))).symm.trans (hφ (x - y))
  obtain ⟨D, instD, s, iH, iC, hc, hfinite, hiH, hiC, heq⟩ :=
    (ha r hr N hN K H C qK q p
      (finite_inValuedClass hK qK hqK)
      (finite_inValuedClass hH q hq)
      (finite_inValuedClass hC p hp) ι f ⟨hi, hf⟩).2.2
      hH.finite hC.finite
  have hb : r = 1 → ∀ d, s d ≤ 1 := by
    unfold InValuedClass at hc
    split_ifs at hc with hn
    · exact hc.zero_class.bounded
    · exact hc.bounded
  have hd : FiniteAbelianClass D N := by
    refine ⟨hfinite, ?_⟩
    intro hn
    rw [InValuedClass, dif_pos hn] at hc
    exact hc.annihilates
  have hnH : ∀ h, s (iH h) = q h := by
    intro h
    have hh := hiH.dist_eq h 0
    simpa only [map_zero, valueMetric_dist, sub_zero] using hh
  have hnC : ∀ c, s (iC c) = p c := by
    intro c
    have hh := hiC.dist_eq c 0
    simpa only [map_zero, valueMetric_dist, sub_zero] using hh
  exact ⟨D, instD, s, iH, iC, hd, hb, hiH.injective, hiC.injective,
    hnH, hnC, fun k ↦ DFunLike.congr_fun heq k⟩

-- @node: gamma_annihilates
/-- If [N is at least two](hyp:hN), then [N times any element x of Gamma N is zero](goal). -/
lemma gamma_annihilates (N : ℕ) (hN : 2 ≤ N) (x : gammaFraisse N) : N • x = 0 := by
  cases N with
  | zero => omega
  | succ N =>
    revert x
    change ∀ x : ℕ →₀ ZMod (N + 1), (N + 1) • x = 0
    intro x
    apply Finsupp.ext
    intro i
    change (N + 1) • x i = 0
    simp [nsmul_eq_mul]

-- @node: gamma_finiteValue_extension
/-- Assume [valued amalgamation](hyp:ha), [a diameter parameter r](hyp:r)
[equal to one or infinity](hyp:hr), and an exponent parameter N
[equal to zero or at least two](hyp:hN). Given [a finite Abelian group H obeying the
N-annihilation bound](hyp:hH), a group norm q [bounded by one when r is one](hyp:hq),
an invariant value on Gamma N, and a homomorphism from a subgroup K of H whose
[image lies in a finite subgroup C of Gamma N](hyp:hφC) and
[whose values agree with q](hyp:hφ), [there is a new invariant value agreeing with
the old one on C and an injective norm-preserving homomorphism from H to Gamma N
extending the homomorphism on K](goal). -/
lemma gamma_finiteValue_extension
    (ha : valuedAmalgamation.{0})
    (r : ℝ≥0∞) (hr : ValidDiameterParameter r)
    (N : ℕ) (hN : ValidExponentParameter N)
    {H : Type} [AddCommGroup H] (hH : FiniteAbelianClass H N)
    (q : AddGroupNorm H) (hq : r = 1 → ∀ h, q h ≤ 1)
    (lam₀ : invariantValues (gammaFraisse N) r)
    (C : AddSubgroup (gammaFraisse N)) [Finite C]
    (K : AddSubgroup H) (φ : K →+ gammaFraisse N)
    (hφC : ∀ k, φ k ∈ C) (hφ : ∀ k, lam₀.val (φ k) = q k) :
    ∃ (lam : invariantValues (gammaFraisse N) r) (ψ : H →+ gammaFraisse N),
      Function.Injective ψ ∧ (∀ c : C, lam.val c = lam₀.val c) ∧
      (∀ h, lam.val (ψ h) = q h) ∧ ∀ k : K, ψ k = φ k := by
  classical
  let p : AddGroupNorm C := injectivePullbackValue lam₀.val C.subtype C.subtype_injective
  let φC : K →+ C :=
    { toFun := fun k ↦ ⟨φ k, hφC k⟩
      map_zero' := Subtype.ext φ.map_zero
      map_add' := fun x y ↦ Subtype.ext (φ.map_add x y) }
  have hC : FiniteAbelianClass C N :=
    ⟨inferInstance, fun hn c ↦ Subtype.ext (gamma_annihilates N hn c)⟩
  obtain ⟨D, instD, s, iH, iC, hD, hb, hiH, hiC, hnH, hnC, hcomm⟩ :=
    finite_isometric_amalgam ha r hr N hN hH hC q p hq
      (fun hr c ↦ lam₀.property hr c) K φC hφ
  have : Finite D := hD.finite
  let eC := AddMonoidHom.ofInjective hiC
  let f : iC.range →+ gammaFraisse N := C.subtype.comp eC.symm.toAddMonoidHom
  have hf : Function.Injective f := C.subtype_injective.comp eC.symm.injective
  obtain ⟨j, hj, hjf⟩ := gamma_relativeExtension N hN D hD iC.range f hf
  have hfix : ∀ c : C, j (iC c) = (c : gammaFraisse N) := by
    intro c
    have hh := hjf (eC c)
    change j (iC c) = (eC.symm (eC c) : gammaFraisse N) at hh
    simpa only [eC.symm_apply_apply] using hh
  let eD := AddMonoidHom.ofInjective hj
  let sD : AddGroupNorm j.range :=
    injectivePullbackValue s eD.symm.toAddMonoidHom eD.symm.injective
  have : Finite j.range := Finite.of_injective eD.symm eD.symm.injective
  have hbD : r = 1 → ∀ d, sD d ≤ 1 := fun hr d ↦ hb hr (eD.symm d)
  obtain ⟨lam, hlam⟩ := finiteSubgroupValue_extension j.range sD r hbD
  have hjnorm : ∀ d, lam.val (j d) = s d := by
    intro d
    have hh := hlam (eD d)
    change lam.val (j d) = s (eD.symm (eD d)) at hh
    simpa only [eD.symm_apply_apply] using hh
  refine ⟨lam, j.comp iH, hj.comp hiH, ?_, ?_, ?_⟩
  · intro c
    exact (congrArg (fun x ↦ lam.val x) (hfix c)).symm.trans
      ((hjnorm (iC c)).trans (hnC c))
  · intro h
    exact (hjnorm (iH h)).trans (hnH h)
  · intro k
    change j (iH k) = φ k
    rw [hcomm, hfix]
    rfl

-- @node: codedExtensionTest_finiteAgreement
/-- Assume [valued amalgamation](hyp:ha), [a diameter parameter r](hyp:r)
[equal to one or infinity](hyp:hr), an exponent parameter N
[equal to zero or at least two](hyp:hN), and [a finite Abelian group H obeying the
N-annihilation bound](hyp:hH). If [P is a valid family of codes](hyp:hP),
[the initial invariant value makes these codes and the subgroup homomorphism a valid
extension problem](hyp:hin), and [the tolerance is positive](hyp:hε), then
[an invariant value exists that agrees with the initial value on any prescribed
finite set F and passes the coded extension test at that tolerance](goal). -/
lemma codedExtensionTest_finiteAgreement
    (ha : valuedAmalgamation.{0})
    (r : ℝ≥0∞) (hr : ValidDiameterParameter r)
    (N : ℕ) (hN : ValidExponentParameter N)
    {H : Type} [AddCommGroup H] (hH : FiniteAbelianClass H N)
    (K : AddSubgroup H) (φ : K →+ gammaFraisse N)
    (P : H → formalExpressions (gammaFraisse N)) (hP : ValidCodes P)
    (lam₀ : invariantValues (gammaFraisse N) r)
    (hin : lam₀ ∈ codedExtensionParameters r K φ P hP)
    (F : Finset (gammaFraisse N)) (ε : ℝ) (hε : 0 < ε) :
    ∃ lam : invariantValues (gammaFraisse N) r,
      (∀ x ∈ F, lam.val x = lam₀.val x) ∧
      lam ∈ codedExtensionTest r K φ P hP ε := by
  classical
  have : Finite H := hH.finite
  let : Fintype H := Fintype.ofFinite H
  let : Fintype K := Fintype.ofFinite K
  let S : Finset (gammaFraisse N) :=
    F ∪ (Finset.univ.biUnion fun h : H ↦ (P h).2.toFinset) ∪ Finset.univ.image φ
  let C := AddSubgroup.closure (S : Set (gammaFraisse N))
  have : Finite C := gamma_locallyFinite N hN S
  have hFC : ∀ x ∈ F, x ∈ C := by
    intro x hx
    apply AddSubgroup.subset_closure
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hPC : ∀ h x, x ∈ (P h).2 → x ∈ C := by
    intro h x hx
    apply AddSubgroup.subset_closure
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨h, Finset.mem_univ h, List.mem_toFinset.mpr hx⟩))
  have hφC : ∀ k, φ k ∈ C := by
    intro k
    apply AddSubgroup.subset_closure
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
  obtain ⟨q, hq, hb, hi⟩ := hin
  obtain ⟨lam, ψ, hψ, hc, hn, hext⟩ :=
    gamma_finiteValue_extension ha r hr N hN hH q hb lam₀ C K φ hφC
      (fun k ↦ (hi k).symm)
  have heval : evaluatedCodeFunction lam.val P hP = q := by
    funext h
    exact (evaluateCode_eq_of_agree lam.val lam₀.val (P h)
      (fun x hx ↦ hc ⟨x, hPC h x hx⟩)).trans (hq h).symm
  refine ⟨lam, fun x hx ↦ hc ⟨x, hFC x hx⟩, Or.inr ⟨ψ, hψ, ?_⟩⟩
  rw [heval]
  exact codedEmbeddingConditions_of_exact K q lam.val φ ψ hψ hn hext ε hε

-- @node: dense_invariantValues_of_finiteAgreement
/-- If [a set S of invariant values can match any invariant value exactly on every
finite set of group elements](hyp:hS), then [S is dense in the pointwise topology](goal). -/
lemma dense_invariantValues_of_finiteAgreement {G : Type u} [AddCommGroup G]
    {r : ℝ≥0∞} (S : Set (invariantValues G r))
    (hS : ∀ (lam₀ : invariantValues G r) (F : Finset G),
      ∃ lam ∈ S, ∀ x ∈ F, lam.val x = lam₀.val x) : Dense S := by
  classical
  intro lam₀
  choose lam hmem hagree using hS lam₀
  have hev : Topology.IsInducing (fun l : invariantValues G r ↦ fun x : G ↦ l.val x) :=
    ⟨rfl⟩
  have hlim : Filter.Tendsto lam Filter.atTop (nhds lam₀) := by
    apply hev.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro x
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop ({x} : Finset G)] with F hF
    exact (hagree F x (hF (Finset.mem_singleton_self x))).symm
  exact mem_closure_of_tendsto hlim (Filter.Eventually.of_forall hmem)

-- @node: dense_codedExtensionTest
/-- Assume [valued amalgamation](hyp:ha), [a diameter parameter r](hyp:r)
[equal to one or infinity](hyp:hr), an exponent parameter N
[equal to zero or at least two](hyp:hN), and [a finite Abelian group H obeying the
N-annihilation bound](hyp:hH). For [valid codes P](hyp:hP) and
[a positive tolerance](hyp:hε), [the coded extension test for H, its subgroup K,
and the homomorphism into Gamma N is dense among invariant values](goal). -/
lemma dense_codedExtensionTest
    (ha : valuedAmalgamation.{0})
    (r : ℝ≥0∞) (hr : ValidDiameterParameter r)
    (N : ℕ) (hN : ValidExponentParameter N)
    {H : Type} [AddCommGroup H] (hH : FiniteAbelianClass H N)
    (K : AddSubgroup H) (φ : K →+ gammaFraisse N)
    (P : H → formalExpressions (gammaFraisse N)) (hP : ValidCodes P)
    (ε : ℝ) (hε : 0 < ε) : Dense (codedExtensionTest r K φ P hP ε) := by
  apply dense_invariantValues_of_finiteAgreement
  intro lam₀ F
  by_cases hin : lam₀ ∈ codedExtensionParameters r K φ P hP
  · obtain ⟨lam, hagree, ht⟩ :=
      codedExtensionTest_finiteAgreement ha r hr N hN hH K φ P hP lam₀ hin F ε hε
    exact ⟨lam, ht, hagree⟩
  · exact ⟨lam₀, Or.inl hin, fun _ _ ↦ rfl⟩

end Papers.NiemiecUniversalGroups260925151v1
