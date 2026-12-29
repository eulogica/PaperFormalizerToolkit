module

public import Papers.NiemiecUniversalGroups260925151v1.T3
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.AmalgamationProof
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.BackAndForth
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.CodeValues
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.CodeExtension
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.CodeAmalgamation
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.CodeBaire
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.UniverseTransport

/-! Existence, uniqueness and characterization of Niemiec's universal valued abelian groups. -/

public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology

variable {r : ℝ≥0∞} {N : ℕ}

/-- [A group that contains a group of the class as a dense subgroup with the same
norm](hyp:hA,hι,hd) [is in the class](goal). -/
lemma InNormedClass.of_denseRange {A X : Type u} [NormedAddCommGroup A] [NormedAddCommGroup X]
    (hA : InNormedClass r N A) (ι : A →+ X) (hι : ∀ x, ‖ι x‖ = ‖x‖) (hd : DenseRange ι) :
    InNormedClass r N X := by
  have hιc : Continuous ι := (AddMonoidHomClass.isometry_of_norm ι hι).continuous
  have := hA.separable
  refine ⟨hd.separableSpace hιc, fun x ↦ ?_, fun hr x ↦ ?_, fun x ↦ ?_⟩
  · refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp hd x (ε / 2) (by positivity)
    obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp (hA.sublinear a) (ε / 2) (by positivity)
    refine ⟨max n₀ 1, fun n hn ↦ ?_⟩
    have hn1 : 0 < (n : ℝ) := by exact_mod_cast (le_max_right n₀ 1).trans hn
    have h1 := hn₀ n ((le_max_left _ _).trans hn)
    rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)] at h1 ⊢
    rw [dist_eq_norm] at ha
    have h2 : ‖n • x‖ ≤ n * ‖x - ι a‖ + ‖n • a‖ := by
      have h3 : n • x = n • (x - ι a) + ι (n • a) := by
        rw [map_nsmul, ← smul_add, sub_add_cancel]
      rw [h3]
      refine (norm_add_le _ _).trans ?_
      rw [hι]
      gcongr
      exact norm_nsmul_le
    rw [div_lt_iff₀ hn1] at h1 ⊢
    nlinarith
  · exact hd.induction_on (p := fun x ↦ ‖x‖ ≤ 1) x (isClosed_le continuous_norm continuous_const)
      fun a ↦ (hι a).trans_le (hA.bounded hr a)
  · refine hd.induction_on (p := fun x ↦ N • x = 0) x
      (isClosed_eq (continuous_id.nsmul N) continuous_const) fun a ↦ ?_
    rw [← map_nsmul, hA.exponent, map_zero]

/-- [Elements of finite order are dense](goal) in a group that contains a group [with this
property](hyp:ht) as [a dense subgroup](hyp:hιc,hd). -/
lemma dense_torsion_of_denseRange {A X : Type u} [NormedAddCommGroup A] [NormedAddCommGroup X]
    (ht : Dense {x : A | IsOfFinAddOrder x}) (ι : A →+ X) (hιc : Continuous ι)
    (hd : DenseRange ι) : Dense {x : X | IsOfFinAddOrder x} := by
  refine (hd.dense_image hιc ht).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ι.isOfFinAddOrder hx

/-- [The class of a normed group does not change](goal) when its norm is regarded as a value. -/
lemma InNormedClass.withValue {A : Type u} [NormedAddCommGroup A] (hA : InNormedClass r N A) :
    InNormedClass r N (WithValue A (normAddGroupNorm A)) :=
  hA.of_denseRange (X := WithValue A (normAddGroupNorm A)) (AddMonoidHom.id A) (fun _ ↦ rfl)
    Function.surjective_id.denseRange

section Homogeneous

variable {Y : Type u} [NormedAddCommGroup Y]

/-- [Isometric homomorphisms between finite subgroups](hyp:hf) of a complete group of [the
class](hyp:hY) with [dense elements of finite order](hyp:ht) and [the finite extension
property](hyp:hE) [extend to isometric automorphisms](goal). -/
lemma HasFiniteExtension.exists_automorphism [CompleteSpace Y] (hY : InNormedClass r N Y)
    (ht : Dense {x : Y | IsOfFinAddOrder x}) (hE : HasFiniteExtension r N Y) (K L : AddSubgroup Y)
    (hK : Finite K) (f : K →+ L) (hf : Isometry f) :
    ∃ F : Y ≃+ Y, Isometry F ∧ ∀ k : K, F k = f k := by
  let θ : K →+ Y × Y := K.subtype.prod (L.subtype.comp f)
  have hΓ : IsoGraph θ.range := by
    rintro _ ⟨k, rfl⟩
    exact ((AddMonoidHomClass.isometry_iff_norm f).mp hf k).symm
  have hfin : Finite θ.range := Finite.of_surjective _ θ.rangeRestrict_surjective
  obtain ⟨e, he, heΓ⟩ := hΓ.exists_equiv_of_finite hY hY ht ht hE hE hfin
  exact ⟨e, he, fun k ↦ heΓ _ ⟨k, rfl⟩⟩

/-- [A group that contains every finite group of the class](hyp:hemb) and in which [isometric
homomorphisms between finite subgroups extend to isometric automorphisms](hyp:hhom) [has the finite
extension property](goal). -/
lemma hasFiniteExtension_of_homogeneous
    (hemb : ∀ (H : Type u) [NormedAddCommGroup H] [Finite H], InNormedClass r N H →
      ∃ f : H →+ Y, ∀ x, ‖f x‖ = ‖x‖)
    (hhom : ∀ K L : AddSubgroup Y, Finite K → Finite L → ∀ f : K →+ L, Isometry f →
      ∃ F : Y ≃+ Y, Isometry F ∧ ∀ k : K, F k = f k) : HasFiniteExtension r N Y := by
  intro H _ _ hH F _ _ f g hfg
  obtain ⟨e₀, hen⟩ := hemb H hH
  let f' : F →+ Y := e₀.comp f
  have hf' (c : F) : ‖f' c‖ = ‖g c‖ := (hen _).trans (hfg c)
  have hker : f'.rangeRestrict.ker ≤ g.rangeRestrict.ker := by
    intro c hc
    rw [AddMonoidHom.ker_rangeRestrict, AddMonoidHom.mem_ker] at hc ⊢
    rw [← norm_eq_zero, ← hf', hc, norm_zero]
  let φ : f'.range →+ g.range := AddMonoidHom.liftOfSurjective f'.rangeRestrict
    f'.rangeRestrict_surjective ⟨g.rangeRestrict, hker⟩
  have hφ (c : F) : φ (f'.rangeRestrict c) = g.rangeRestrict c :=
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨g.rangeRestrict, hker⟩ c
  have hφi : Isometry φ := by
    refine AddMonoidHomClass.isometry_of_norm φ fun k ↦ ?_
    obtain ⟨c, rfl⟩ := f'.rangeRestrict_surjective k
    rw [hφ]
    exact (hf' c).symm
  have hfr : Finite f'.range := Finite.of_surjective _ f'.rangeRestrict_surjective
  have hgr : Finite g.range := Finite.of_surjective _ g.rangeRestrict_surjective
  obtain ⟨E, hE, hEφ⟩ := hhom f'.range g.range hfr hgr φ hφi
  have hEn (x : Y) : ‖E x‖ = ‖x‖ := (AddMonoidHomClass.isometry_iff_norm E).mp hE x
  refine ⟨(E : Y →+ Y).comp e₀, fun x ↦ (hEn _).trans (hen x), fun c ↦ ?_⟩
  have h1 := hEφ (f'.rangeRestrict c)
  rw [hφ] at h1
  exact h1

/-- Two complete groups [of the class](hyp:hY,hZ) with [dense elements of finite
order](hyp:ht,ht') and [the finite extension property](hyp:hE,hE') [are isometrically
isomorphic](goal). -/
lemma HasFiniteExtension.exists_isometry {Z : Type u} [NormedAddCommGroup Z] [CompleteSpace Y]
    [CompleteSpace Z] (hY : InNormedClass r N Y) (hZ : InNormedClass r N Z)
    (ht : Dense {x : Y | IsOfFinAddOrder x}) (ht' : Dense {x : Z | IsOfFinAddOrder x})
    (hE : HasFiniteExtension r N Y) (hE' : HasFiniteExtension r N Z) :
    ∃ e : Y ≃+ Z, Isometry e := by
  have hΓ : IsoGraph (⊥ : AddSubgroup (Y × Z)) := by
    intro z hz
    rw [AddSubgroup.mem_bot.mp hz, Prod.fst_zero, Prod.snd_zero, norm_zero, norm_zero]
  obtain ⟨e, he, -⟩ := hΓ.exists_equiv_of_finite hY hZ ht ht' hE hE' inferInstance
  exact ⟨e, he⟩

/-- For [a set of numbers that is dense and closed under addition](hyp:hdense,hadd) and
[a dense isometric homomorphism](hyp:hι,hd) from [a group with values in this set](hyp:hQ), with
[the approximate extension property](hyp:hext) and [dense elements of finite order](hyp:ht), into
[a complete group of the class](hyp:hY), [the complete group has dense elements of finite order and
the finite extension property](goal). -/
lemma extension_of_dense_approximate {Q : Set ℝ≥0} {G : Type u} [AddCommGroup G]
    {p : AddGroupNorm G} (hN : ValidExponentParameter N) (hdense : Dense Q)
    (hadd : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ Q) (hQ : QValued G p Q)
    (hext : ApproximateExtensionProperty p r N Q) (ht : DenseFiniteOrderElements G p)
    [CompleteSpace Y] (hY : InNormedClass r N Y) (ι : WithValue G p →+ Y)
    (hι : ∀ x, ‖ι x‖ = ‖x‖) (hd : DenseRange ι) :
    Dense {x : Y | IsOfFinAddOrder x} ∧ HasFiniteExtension r N Y :=
  ⟨dense_torsion_of_denseRange ht ι (AddMonoidHomClass.isometry_of_norm ι hι).continuous hd,
    (hasApproximateExtension_of_dense hN hdense hadd hQ hext ht hY ι hι hd).hasFiniteExtension hY⟩

end Homogeneous

/-- [A complete normed group](hyp:hc) which is [in the class](hyp:hX), has [dense elements of
finite order](hyp:ht) and [the finite extension property](hyp:hE) [satisfies the specification of
the universal groups](goal). -/
theorem universalGroupSpecification_of_extension (hN : ValidExponentParameter N) {X : Type u}
    [AddCommGroup X] (p : AddGroupNorm X) (hc : CompleteSpace (WithValue X p))
    (hX : InNormedClass r N (WithValue X p)) (ht : DenseFiniteOrderElements X p)
    (hE : HasFiniteExtension r N (WithValue X p)) : UniversalGroupSpecification X p r N := by
  refine ⟨⟨hc, (inValuedClass_iff p r hN).mpr hX⟩, fun H _ q hH hq ↦ ?_,
    fun K L hK _ f hf ↦ hE.exists_automorphism hX ht K L hK f hf, fun _ ↦ ht⟩
  have : Finite (WithValue H q) := hH
  let e : PUnit.{u + 1} →+ WithValue H q := AddMonoidHom.mk' (fun _ ↦ 0) fun _ _ ↦ (add_zero _).symm
  let e' : PUnit.{u + 1} →+ WithValue X p :=
    AddMonoidHom.mk' (fun _ ↦ 0) fun _ _ ↦ (add_zero _).symm
  obtain ⟨ψ, hψ, -⟩ := hE (WithValue H q) ((inValuedClass_iff q r hN).mp hq) PUnit e e'
    fun _ ↦ (norm_zero (E := WithValue H q)).trans (norm_zero (E := WithValue X p)).symm
  exact ⟨ψ, AddMonoidHomClass.isometry_of_norm ψ hψ⟩

/-- [A group that satisfies the specification of the universal groups](hyp:h) [has dense elements
of finite order](goal). -/
lemma UniversalGroupSpecification.dense_torsion (hN : ValidExponentParameter N) {X : Type u}
    [AddCommGroup X] {p : AddGroupNorm X} (h : UniversalGroupSpecification X p r N) :
    DenseFiniteOrderElements X p := by
  rcases hN with hN' | hN'
  · exact h.2.2.2 hN'
  · have hX := (inValuedClass_iff p r (.inr hN')).mp h.1.2
    have : {x : WithValue X p | IsOfFinAddOrder x} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦
        isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨N, by omega, hX.exponent x⟩
    rw [DenseFiniteOrderElements, this]
    exact dense_univ

/-- [A group that satisfies the specification of the universal groups](hyp:h) [has the finite
extension property](goal). -/
theorem UniversalGroupSpecification.hasFiniteExtension (hN : ValidExponentParameter N)
    {X : Type u} [AddCommGroup X] {p : AddGroupNorm X}
    (h : UniversalGroupSpecification X p r N) : HasFiniteExtension r N (WithValue X p) := by
  refine hasFiniteExtension_of_homogeneous (fun H _ _ hH ↦ ?_) h.2.2.1
  obtain ⟨e₀, he₀⟩ := h.2.1 H (normAddGroupNorm H) inferInstance
    ((inValuedClass_iff _ r hN).mpr hH.withValue)
  exact ⟨e₀, (AddMonoidHomClass.isometry_iff_norm e₀).mp he₀⟩

/-- [Two groups which satisfy the specification of the universal groups](hyp:hX,hY) [are
isometrically isomorphic](goal). -/
theorem UniversalGroupSpecification.isometricAddEquiv (hN : ValidExponentParameter N)
    {X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {p : AddGroupNorm X} {q : AddGroupNorm Y}
    (hX : UniversalGroupSpecification X p r N) (hY : UniversalGroupSpecification Y q r N) :
    Nonempty (IsometricAddEquiv (WithValue X p) (WithValue Y q)) := by
  have := hX.1.1
  have := hY.1.1
  obtain ⟨e, he⟩ := (hX.hasFiniteExtension hN).exists_isometry
    ((inValuedClass_iff p r hN).mp hX.1.2) ((inValuedClass_iff q r hN).mp hY.1.2)
    (hX.dense_torsion hN) (hY.dense_torsion hN) (hY.hasFiniteExtension hN)
  exact ⟨⟨e, he⟩⟩

/-- [The completion of a normed group](goal) with its norm regarded as a value: the canonical
homomorphism from the group. -/
noncomputable def toValueCompletion (A : Type u) [NormedAddCommGroup A] :
    A →+ WithValue (UniformSpace.Completion A) (normAddGroupNorm (UniformSpace.Completion A)) :=
  (UniformSpace.Completion.toCompl : A →+ UniformSpace.Completion A)

/-- [The canonical homomorphism into the completion preserves norms, has a dense range, and the
completion is complete for the norm regarded as a value](goal). -/
lemma toValueCompletion_facts (A : Type u) [NormedAddCommGroup A] :
    (∀ x, ‖toValueCompletion A x‖ = ‖x‖) ∧ DenseRange (toValueCompletion A) ∧
      CompleteSpace (WithValue (UniformSpace.Completion A)
        (normAddGroupNorm (UniformSpace.Completion A))) := by
  let C := UniformSpace.Completion A
  let W := WithValue C (normAddGroupNorm C)
  let e : C ≃ᵢ W := ⟨Equiv.refl C, Isometry.of_dist_eq fun x y ↦
    (valueMetric_dist C (normAddGroupNorm C) x y).trans (dist_eq_norm (x : C) y).symm⟩
  exact ⟨fun x ↦ UniformSpace.Completion.norm_coe x,
    e.surjective.denseRange.comp UniformSpace.Completion.denseRange_coe e.continuous,
    e.symm.completeSpace⟩

/-- [The completion of a group of the class](hyp:hG) which takes its values in [an admissible
set](hyp:hQ,hGQ) and has [the approximate extension property](hyp:hext) and [dense elements of
finite order](hyp:ht) [satisfies the specification of the universal groups](goal). -/
theorem universalGroupSpecification_completion (hN : ValidExponentParameter N) {Q : Set ℝ≥0}
    (hQ : AdmissibleValues Q) {G : Type u} [AddCommGroup G] (p : AddGroupNorm G)
    (hG : InValuedClass G p r N) (hGQ : QValued G p Q)
    (hext : ApproximateExtensionProperty p r N Q) (ht : DenseFiniteOrderElements G p) :
    UniversalGroupSpecification (valuedCompletion G p) (normAddGroupNorm (valuedCompletion G p))
      r N := by
  obtain ⟨hι, hd, hc⟩ := toValueCompletion_facts (WithValue G p)
  have hX := ((inValuedClass_iff p r hN).mp hG).of_denseRange _ hι hd
  obtain ⟨h1, h2⟩ := extension_of_dense_approximate hN hQ.dense hQ.add_mem hGQ hext ht hX _ hι hd
  exact universalGroupSpecification_of_extension hN _ hc hX h1 h2

/-- [A universal group exists for each valid pair of parameters](goal). This is the existence part
of Theorem 1.1 of Niemiec's paper. The group is the completion of a countable group with a generic
value. -/
theorem exists_universalGroup (hr : ValidDiameterParameter r) (hN : ValidExponentParameter N) :
    ∃ (G : Type u) (_ : AddCommGroup G) (p : AddGroupNorm G),
      UniversalGroupSpecification G p r N := by
  have : Countable (gammaFraisse N) := gamma_countable N
  have : Nonempty (invariantValues (gammaFraisse N) r) := invariantValues_nonempty _ _
  obtain ⟨lam, ht⟩ :=
    (dense_residual_satisfiesCodedExtensionTests valuedAmalgamation_holds.{0} r hr N hN).1.nonempty
  let G := ULift.{u} (gammaFraisse N)
  let e : G ≃+ gammaFraisse N := AddEquiv.ulift
  let p := transportedGroupValue e lam.val
  have htor (x : G) : IsOfFinAddOrder x := by
    obtain ⟨n, hn, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (gamma_isAddTorsion N hN (e x))
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, e.injective ?_⟩
    simpa only [map_nsmul, map_zero] using hx
  refine ⟨valuedCompletion G p, inferInstance, normAddGroupNorm _,
    universalGroupSpecification_completion hN (admissibleValues_codeValues lam.val) p
      (inValuedClass_transport e lam.val (countableTorsion_inValuedClass lam
        (gamma_isAddTorsion N hN) (gamma_annihilates N)))
      ⟨fun x ↦ (qValued_codeValues lam.val).range_mem (e x)⟩
      (approximateExtensionProperty_transport e lam.val
        (approximateExtensionProperty_of_codedTests lam ht)) ?_⟩
  have heq : {x : WithValue G p | IsOfFinAddOrder x} = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ htor x
  rw [DenseFiniteOrderElements, heq]
  exact dense_univ

variable (U : ℝ≥0∞ → ℕ → Type u) [∀ r N, AddCommGroup (U r N)] (v : ∀ r N, AddGroupNorm (U r N))

/-- [A family of valued groups which satisfy the specification](hyp:hU) [has Niemiec's
characterization](goal): each member is determined up to isometric isomorphism. -/
theorem niemiecCharacterization_of_specification
    (hU : ∀ r, ValidDiameterParameter r → ∀ N, ValidExponentParameter N →
      UniversalGroupSpecification (U r N) (v r N) r N) : niemiecCharacterization U v :=
  fun r hr N hN ↦ ⟨U r N, inferInstance, v r N, hU r hr N hN,
    ⟨⟨AddEquiv.refl _, isometry_id⟩⟩, fun _ _ _ hq ↦ hq.isometricAddEquiv hN (hU r hr N hN)⟩

/-- [There is a family of valued groups with Niemiec's characterization](goal). This is Theorem 1.1
of Niemiec's paper. -/
theorem exists_niemiecFamily :
    ∃ (U : ℝ≥0∞ → ℕ → Type u) (_ : ∀ r N, AddCommGroup (U r N))
      (v : ∀ r N, AddGroupNorm (U r N)), niemiecCharacterization U v := by
  classical
  have h (r : ℝ≥0∞) (N : ℕ) : ∃ (G : Type u) (_ : AddCommGroup G) (p : AddGroupNorm G),
      ValidDiameterParameter r → ValidExponentParameter N →
        UniversalGroupSpecification G p r N := by
    by_cases hr : ValidDiameterParameter r
    · by_cases hN : ValidExponentParameter N
      · obtain ⟨G, i, p, hG⟩ := exists_universalGroup.{u} hr hN
        exact ⟨G, i, p, fun _ _ ↦ hG⟩
      · exact ⟨PUnit, inferInstance, normAddGroupNorm PUnit, fun _ h ↦ absurd h hN⟩
    · exact ⟨PUnit, inferInstance, normAddGroupNorm PUnit, fun h ↦ absurd h hr⟩
  choose U i v hU using h
  exact ⟨U, i, v, niemiecCharacterization_of_specification U v
    fun r hr N hN ↦ hU r N hr hN⟩

/-- [Niemiec's characterization by approximate extensions holds](goal) for each family of valued
groups with his characterization. This is part (C) of Proposition 3.10 of Niemiec's paper. -/
theorem niemiecApproximateCharacterization_holds (hChar : niemiecCharacterization U v) :
    niemiecApproximateCharacterization U v hChar := by
  intro r hr N hN Q hQ G _ p _ hG hGQ hext ht
  obtain ⟨A, _, p₀, -, ⟨e₀, he₀⟩, huniq⟩ := hChar r hr N hN
  obtain ⟨e, he⟩ := huniq _ _ (universalGroupSpecification_completion hN hQ p hG hGQ hext ht)
  let C := valuedCompletion G p
  let j : C → WithValue C (normAddGroupNorm C) := fun x ↦ x
  have h1 : Isometry j := Isometry.of_dist_eq fun x y ↦
    (valueMetric_dist C (normAddGroupNorm C) x y).trans (dist_eq_norm (x : C) y).symm
  exact ⟨⟨AddEquiv.trans e e₀, he₀.comp (he.comp h1)⟩⟩

end Papers.NiemiecUniversalGroups260925151v1
