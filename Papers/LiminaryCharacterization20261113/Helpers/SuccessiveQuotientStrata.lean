module

public import Papers.LiminaryCharacterization20261113.Helpers.HomogeneousC0Decomposition
public import Papers.LiminaryCharacterization20261113.Helpers.Filtrations

/-! # Spectra of successive Pedersen quotients -/

@[expose] public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Helpers

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- [A representation of the ideal algebra annihilates the relative ideal exactly when
its extension to the ambient algebra annihilates the original ideal](goal). -/
lemma relativeIdeal_dualIdealHull_iff (I J : ClosedIdeal A)
    (t : Spectrum (closedIdealAlgebra J)) :
    t ∈ dualIdealHull (relativeIdeal I J) ↔
      idealExtensionDualMap J.1 J.2 t ∈ dualIdealHull I.1 := by
  constructor
  · intro ht a ha
    apply (mem_algebraKernel_idealExtensionDualMap_iff J.1 J.2 t a).2
    intro b
    have habI : a * (b : A) ∈ I.1 := I.1.mul_mem_right a (b : A) ha
    have habJ : a * (b : A) ∈ J.1 := J.1.mul_mem_left a (b : A) b.property
    have hrel : (⟨a * (b : A), habJ⟩ : closedIdealAlgebra J) ∈
        relativeIdeal I J := by
      change a * (b : A) ∈ I.1
      exact habI
    exact ht hrel
  · intro ht x hx
    have hxI : (x : A) ∈ I.1 := by
      change x ∈ TwoSidedIdeal.comap
        (NonUnitalStarSubalgebraClass.subtype (closedIdealAlgebra J)) I.1 at hx
      rw [TwoSidedIdeal.mem_comap] at hx
      exact hx
    have hkill := ht hxI
    revert hkill
    refine Quotient.inductionOn t ?_
    intro σ hkill
    change (x : A) ∈ algebraKernel (idealExtensionDualMap J.1 J.2 (Quotient.mk _ σ)) at hkill
    rw [idealExtensionDualMap_mk, algebraKernel_mk] at hkill
    have hxker : x ∈ {b : idealSubalgebra J.1 J.2 |
        (b : A) ∈ (idealExtensionRepresentation J.1 J.2 σ).kernel} := by
      exact hkill
    rw [idealExtensionRepresentation_kernel_preimage] at hxker
    change x ∈ algebraKernel (Quotient.mk _ σ)
    rw [algebraKernel_mk]
    exact hxker

/-- For [a C*-algebra](hyp:A) and [closed ideals I](hyp:I) and [J](hyp:J), this is
[the homeomorphism from the spectrum of J modulo its intersection with I to the part
of J's open spectrum lying in I's closed hull](goal). It uses [the identification of
J's spectrum with its ambient open spectrum](step:1) and [the induced identification
of the relative hull with the intersection of that open spectrum and I's hull](step:2). -/
noncomputable def relativeQuotientHullHomeomorph (I J : ClosedIdeal A) :
    Spectrum (ClosedIdealQuotient (relativeIdeal I J) (relativeIdeal_isClosed I J)) ≃ₜ
      {t : Spectrum A // t ∈ dualIdealOpen J.1 ∧ t ∈ dualIdealHull I.1} := by
  let e : Spectrum (closedIdealAlgebra J) ≃ₜ dualIdealOpen J.1 :=
    idealDualHomeomorph J.1 J.2
  have hmem (t : Spectrum (closedIdealAlgebra J)) :
      t ∈ dualIdealHull (relativeIdeal I J) ↔ (e t).1 ∈ dualIdealHull I.1 := by
    rw [idealDualHomeomorph_apply_coe]
    exact relativeIdeal_dualIdealHull_iff I J t
  let f : dualIdealHull (relativeIdeal I J) ≃ₜ
      {t : Spectrum A // t ∈ dualIdealOpen J.1 ∧ t ∈ dualIdealHull I.1} := {
    toEquiv := {
      toFun := fun t => ⟨(e t.1).1, ⟨(e t.1).2, (hmem t.1).mp t.2⟩⟩
      invFun := fun t =>
        ⟨e.symm ⟨t.1, t.2.1⟩, (hmem (e.symm ⟨t.1, t.2.1⟩)).mpr
          (by simpa using t.2.2)⟩
      left_inv := by intro t; apply Subtype.ext; simp
      right_inv := by intro t; apply Subtype.ext; simp
    }
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val)
    continuous_invFun := by
      apply Continuous.subtype_mk
      exact e.symm.continuous.comp
        (Continuous.subtype_mk continuous_subtype_val (fun x ↦ x.2.1))
  }
  exact (quotientDualHomeomorph (relativeIdeal I J) (relativeIdeal_isClosed I J)).trans f


/-- If [one subset of the representation spectrum is contained in another](hyp:hUV),
[the ideal associated with the first is contained in the ideal associated with the second](goal). -/
lemma idealOfSet_mono {U V : Set (Spectrum A)} (hUV : U ⊆ V) :
    idealOfSet U ≤ idealOfSet V := by
  intro a ha
  change a ∈ (⨅ t : (Uᶜ : Set (Spectrum A)), spectrumKernelIdeal t.1) at ha
  change a ∈ (⨅ t : (Vᶜ : Set (Spectrum A)), spectrumKernelIdeal t.1)
  simp only [TwoSidedIdeal.mem_iInf] at ha ⊢
  intro t
  exact ha ⟨t.1, fun htU ↦ t.2 (hUV htU)⟩

/-- If [the open spectrum of one closed ideal is contained in that of another](hyp:hIJ),
[the first ideal is contained in the second](goal). -/
lemma closedIdeal_le_of_idealOpenSet_subset (I J : ClosedIdeal A)
    (hIJ : idealOpenSet I.1 ⊆ idealOpenSet J.1) : I.1 ≤ J.1 := by
  intro a ha
  by_contra hnot
  have hpos : 0 < Metric.infDist a (J.1 : Set A) :=
    (J.2.notMem_iff_infDist_pos ⟨0, J.1.zero_mem⟩).1 hnot
  obtain ⟨p, hpJ, hpnorm⟩ :=
    Toolkit.Tricks.Analysis.Normed.exists_primitiveQuotientNorm_eq_infDist J.1 a hpos
  have hqpos : 0 < Toolkit.Tricks.Analysis.Normed.primitiveQuotientNorm p a := by
    rw [hpnorm]
    exact hpos
  have hnotker : a ∉ p.1 :=
    (Toolkit.Tricks.Analysis.Normed.primitiveQuotientNorm_pos_iff p a).mp hqpos
  obtain ⟨π, hπ⟩ := p.2
  let t : Spectrum A := Quotient.mk _ (ofToolkitIrreducible π)
  have hkernel : algebraKernel t = p.1 := by
    dsimp [t]
    rw [algebraKernel_mk]
    ext x
    rw [← hπ]
    change (ofToolkitIrreducible π).ρ x = 0 ↔ x ∈ π.1.kernel
    change π.1.hom x = 0 ↔ x ∈ π.1.kernel
    exact (Toolkit.Tricks.Analysis.Normed.HilbertRepresentation.mem_kernel_iff π.1 x).symm
  have htI : t ∈ idealOpenSet I.1 := by
    change t ∈ dualIdealOpen I.1
    intro hkill
    have ha : a ∈ algebraKernel t := hkill ha
    rw [hkernel] at ha
    exact hnotker ha
  have htJ : t ∉ idealOpenSet J.1 := by
    change ¬ t ∈ dualIdealOpen J.1
    intro hnotJ
    apply hnotJ
    intro b hb
    rw [hkernel]
    exact hpJ hb
  exact htJ (hIJ htI)

/-- If [two closed ideals have the same open subset of the representation spectrum](hyp:hIJ),
[the ideals are equal](goal). -/
lemma closedIdeal_eq_of_idealOpenSet_eq (I J : ClosedIdeal A)
    (hIJ : idealOpenSet I.1 = idealOpenSet J.1) : I = J := by
  apply Subtype.ext
  apply le_antisymm
  · exact closedIdeal_le_of_idealOpenSet_subset I J (by rw [hIJ])
  · exact closedIdeal_le_of_idealOpenSet_subset J I (by rw [hIJ])

/-- For [a C*-algebra](hyp:A) and [an algebraic two-sided ideal I](hyp:I), this is
[the closed two-sided ideal obtained by taking the topological closure of I](goal).
The construction takes [the additive subgroup underlying I](step:1), [its topological
closure as an additive subgroup](step:2), and [the two-sided ideal on that closed subgroup](step:3). -/
def closedIdealClosure (I : TwoSidedIdeal A) : ClosedIdeal A := by
  let S : AddSubgroup A :=
    { carrier := I
      zero_mem' := I.zero_mem
      add_mem' := I.add_mem
      neg_mem' := I.neg_mem }
  let C : AddSubgroup A := S.topologicalClosure
  have hC : (C : Set A) = closure (I : Set A) := by
    simp [C, S]
  let L : TwoSidedIdeal A := TwoSidedIdeal.mk' (C : Set A)
    C.zero_mem C.add_mem C.neg_mem
    (by
      intro x y hy
      rw [hC] at hy ⊢
      exact map_mem_closure (f := fun z : A => x * z) (by fun_prop) hy
        (fun z hz ↦ I.mul_mem_left x z hz))
    (by
      intro x y hx
      rw [hC] at hx ⊢
      exact map_mem_closure (f := fun z : A => z * y) (by fun_prop) hx
        (fun z hz ↦ I.mul_mem_right z y hz))
  exact ⟨L, by
    simpa [L, C, S] using (AddSubgroup.isClosed_topologicalClosure S)⟩

/-- [The underlying set of the closed ideal constructed from I is the topological
closure of the underlying set of I](goal). -/
lemma closedIdealClosure_coe (I : TwoSidedIdeal A) :
    ((closedIdealClosure I).1 : Set A) = closure (I : Set A) := by
  simp [closedIdealClosure, AddSubgroup.topologicalClosure_coe]

/-- If [one ordinal index is at most another](hyp:hαβ), [its canonical Pedersen ideal
is contained in the canonical Pedersen ideal at the larger index](goal). -/
lemma canonicalPedersenIdeal_mono {α β : Ordinal.{u + 1}} (hαβ : α ≤ β) :
    (canonicalPedersenIdeal (A := A) α).1 ≤
      (canonicalPedersenIdeal (A := A) β).1 := by
  apply idealOfSet_mono
  change (weightDerivative (dimensionWeight A) α)ᶜ ⊆
    (weightDerivative (dimensionWeight A) β)ᶜ
  intro t ht
  by_contra hβ
  have htβ : t ∈ weightDerivative (dimensionWeight A) β := by simpa using hβ
  exact ht (weightDerivative_antitone (dimensionWeight A) hαβ htβ)

/-- For [a C*-algebra](hyp:A) and [an ordinal λ](hyp:lam) that
[is a nonzero limit ordinal](hyp:hlam), this is [the algebraic two-sided ideal formed
by the union of all canonical Pedersen ideals with index below λ](goal). The construction
uses [the family of canonical ideals indexed by ordinals below λ](step:1) and
[the union of their underlying sets](step:2). -/
noncomputable def canonicalPedersenLimitUnionIdeal (lam : Ordinal.{u + 1})
    (hlam : Order.IsSuccLimit lam) : TwoSidedIdeal A := by
  classical
  let I : Iio lam → TwoSidedIdeal A :=
    fun β ↦ (canonicalPedersenIdeal (A := A) β.1).1
  let U : Set A := ⋃ β : Iio lam, (I β : Set A)
  have hzero : 0 ∈ U := by
    have h0 : (0 : Ordinal.{u + 1}) < lam := by
      exact lt_trans zero_lt_one (Ordinal.one_lt_of_isSuccLimit hlam)
    exact Set.mem_iUnion.mpr ⟨⟨0, h0⟩, (I ⟨0, h0⟩).zero_mem⟩
  have hadd : ∀ {x y}, x ∈ U → y ∈ U → x + y ∈ U := by
    intro x y hx hy
    rcases Set.mem_iUnion.mp hx with ⟨β, hxβ⟩
    rcases Set.mem_iUnion.mp hy with ⟨γ, hyγ⟩
    let δ : Ordinal.{u + 1} := max β.1 γ.1
    have hδ : δ < lam := max_lt_iff.mpr ⟨β.2, γ.2⟩
    refine Set.mem_iUnion.mpr ⟨⟨δ, hδ⟩, ?_⟩
    change x + y ∈ I ⟨δ, hδ⟩
    apply TwoSidedIdeal.add_mem
    · exact (canonicalPedersenIdeal_mono (A := A) (le_max_left β.1 γ.1)) hxβ
    · exact (canonicalPedersenIdeal_mono (A := A) (le_max_right β.1 γ.1)) hyγ
  have hneg : ∀ {x}, x ∈ U → -x ∈ U := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨β, hxβ⟩
    exact Set.mem_iUnion.mpr ⟨β, (I β).neg_mem hxβ⟩
  have hmul_left : ∀ {x y}, y ∈ U → x * y ∈ U := by
    intro x y hy
    rcases Set.mem_iUnion.mp hy with ⟨β, hyβ⟩
    exact Set.mem_iUnion.mpr ⟨β, (I β).mul_mem_left x y hyβ⟩
  have hmul_right : ∀ {x y}, x ∈ U → x * y ∈ U := by
    intro x y hx
    rcases Set.mem_iUnion.mp hx with ⟨β, hxβ⟩
    exact Set.mem_iUnion.mpr ⟨β, (I β).mul_mem_right x y hxβ⟩
  exact TwoSidedIdeal.mk' U hzero hadd hneg hmul_left hmul_right

/-- At [a nonzero limit ordinal λ](hyp:hlam), [the underlying set of the limit union
ideal is the union of the underlying sets of the canonical Pedersen ideals below λ](goal). -/
lemma canonicalPedersenLimitUnionIdeal_coe (lam : Ordinal.{u + 1})
    (hlam : Order.IsSuccLimit lam) :
    ((canonicalPedersenLimitUnionIdeal (A := A) lam hlam : TwoSidedIdeal A) : Set A) =
      ⋃ β : Iio lam, ((canonicalPedersenIdeal (A := A) β.1).1 : Set A) := by
  classical
  simp [canonicalPedersenLimitUnionIdeal, TwoSidedIdeal.coe_mk']

/-- [The open representation spectrum associated with the closure of a two-sided ideal
equals the open representation spectrum associated with the ideal itself](goal). -/
lemma idealOpenSet_closedIdealClosure (I : TwoSidedIdeal A) :
    idealOpenSet (closedIdealClosure I).1 = idealOpenSet I := by
  ext t
  change ¬ ((closedIdealClosure I).1 : Set A) ⊆ algebraKernel t ↔
    ¬ (I : Set A) ⊆ algebraKernel t
  rw [closedIdealClosure_coe]
  constructor
  · intro h
    by_contra hI
    exact h (closure_minimal hI (algebraKernel_isClosed t))
  · intro h hclosure
    apply h
    exact subset_closure.trans hclosure

/-- At [a nonzero limit ordinal λ](hyp:hlam), [the open spectrum of the limit union
ideal is the union of the open spectra of the canonical Pedersen ideals below λ](goal). -/
lemma idealOpenSet_canonicalPedersenLimitUnionIdeal (lam : Ordinal.{u + 1})
    (hlam : Order.IsSuccLimit lam) :
    idealOpenSet (canonicalPedersenLimitUnionIdeal (A := A) lam hlam) =
      ⋃ β : Iio lam,
        idealOpenSet ((canonicalPedersenIdeal (A := A) β.1).1) := by
  classical
  ext t
  simp only [idealOpenSet, dualIdealOpen, Set.mem_iUnion]
  rw [canonicalPedersenLimitUnionIdeal_coe]
  constructor
  · intro ht
    by_contra hnone
    have hsub (β : Iio lam) :
        ((canonicalPedersenIdeal (A := A) β.1).1 : Set A) ⊆ algebraKernel t := by
      intro x hx
      by_contra hxker
      exact hnone ⟨β, fun hβ ↦ hxker (hβ hx)⟩
    apply ht
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨β, hxβ⟩
    exact hsub β hxβ
  · rintro ⟨β, hβ⟩ hI
    apply hβ
    intro x hx
    exact hI (Set.mem_iUnion.mpr ⟨β, hx⟩)

/-- At [a nonzero limit ordinal λ](hyp:hlam), [the underlying set of the canonical
Pedersen ideal is the closure of the union of all earlier canonical Pedersen ideals](goal). -/
lemma canonicalPedersenIdeal_limit (lam : Ordinal.{u + 1})
    (hlam : Order.IsSuccLimit lam) :
    ((canonicalPedersenIdeal (A := A) lam).1 : Set A) =
      closure (⋃ β : Iio lam,
        ((canonicalPedersenIdeal (A := A) β.1).1 : Set A)) := by
  classical
  let w := dimensionWeight A
  let J := canonicalPedersenLimitUnionIdeal (A := A) lam hlam
  have hlamopen : idealOpenSet (canonicalPedersenIdeal (A := A) lam).1 =
      (weightDerivative w lam)ᶜ := by
    change idealOpenSet (idealOfSet (weightDerivative w lam)ᶜ) = _
    exact idealOpenSet_idealOfSet_eq (weightDerivative_isClosed w lam).isOpen_compl
  have hβopen (β : Iio lam) :
      idealOpenSet ((canonicalPedersenIdeal (A := A) β.1).1) =
        (weightDerivative w β.1)ᶜ := by
    change idealOpenSet (idealOfSet (weightDerivative w β.1)ᶜ) = _
    exact idealOpenSet_idealOfSet_eq (weightDerivative_isClosed w β.1).isOpen_compl
  have hJopen : idealOpenSet (closedIdealClosure J).1 =
      ⋃ β : Iio lam, (weightDerivative w β.1)ᶜ := by
    rw [idealOpenSet_closedIdealClosure,
      idealOpenSet_canonicalPedersenLimitUnionIdeal]
    simp_rw [hβopen]
  have hderiv := weightDerivative_limit w lam hlam
  have hopen : idealOpenSet (canonicalPedersenIdeal (A := A) lam).1 =
      idealOpenSet (closedIdealClosure J).1 := by
    rw [hlamopen, hJopen, hderiv]
    simp
  have hclosed := closedIdeal_eq_of_idealOpenSet_eq
    (canonicalPedersenIdeal (A := A) lam) (closedIdealClosure J) hopen
  calc
    ((canonicalPedersenIdeal (A := A) lam).1 : Set A) =
        ((closedIdealClosure J).1 : Set A) := by rw [hclosed]
    _ = closure (⋃ β : Iio lam,
        ((canonicalPedersenIdeal (A := A) β.1).1 : Set A)) := by
      rw [closedIdealClosure_coe]
      simp [J, canonicalPedersenLimitUnionIdeal, TwoSidedIdeal.coe_mk']
/-- [The representation corresponding to a point of the relative quotient spectrum
under the hull homeomorphism has the same dimension as that point](goal). -/
lemma representationDimension_relativeQuotientHullHomeomorph
    (I J : ClosedIdeal A)
    (q : Spectrum (ClosedIdealQuotient (relativeIdeal I J) (relativeIdeal_isClosed I J))) :
    representationDimension (relativeQuotientHullHomeomorph I J q).1 =
      representationDimension q := by
  change representationDimension
      (idealExtensionDualMap J.1 J.2
        (quotientDualMap (relativeIdeal I J) (relativeIdeal_isClosed I J) q)) =
      representationDimension q
  calc
    _ = representationDimension
        (idealDualHomeomorph J.1 J.2
          (quotientDualMap (relativeIdeal I J) (relativeIdeal_isClosed I J) q)).1 := by
      rw [idealDualHomeomorph_apply_coe]
    _ = representationDimension
        (quotientDualMap (relativeIdeal I J) (relativeIdeal_isClosed I J) q) :=
      representationDimension_idealDualHomeomorph J.1 J.2 _
    _ = representationDimension q := by
      rw [← quotientDualHomeomorph_apply_coe]
      exact representationDimension_quotientDualHomeomorph
        (relativeIdeal I J) (relativeIdeal_isClosed I J) q
/-- For [a C*-algebra](hyp:A) and [an ordinal index α](hyp:α), this is
[the homeomorphism from the spectrum of the successive canonical Pedersen quotient
at α to the dimension-weight stratum at α](goal). The construction uses [the canonical
ideal at α](step:1), [the canonical ideal at α plus one](step:2), [the ambient dimension
weight](step:3), and [the relative quotient's hull homeomorphism for those ideals](step:4). -/
noncomputable def canonicalPedersenQuotientStratumHomeomorph
    (α : Ordinal.{u + 1}) :
    Spectrum (successiveQuotient (canonicalPedersenIdeal (A := A)) α) ≃ₜ
      weightStratum (dimensionWeight A) α := by
  let I := canonicalPedersenIdeal (A := A) α
  let J := canonicalPedersenIdeal (A := A) (α + 1)
  let w := dimensionWeight A
  have hD : IsClosed (weightDerivative w α) := weightDerivative_isClosed w α
  have hDnext : IsClosed (weightDerivative w (α + 1)) :=
    weightDerivative_isClosed w (α + 1)
  have hIopen : idealOpenSet I.1 = (weightDerivative w α)ᶜ := by
    change idealOpenSet (idealOfSet (weightDerivative w α)ᶜ) = _
    exact idealOpenSet_idealOfSet_eq hD.isOpen_compl
  have hJopen : idealOpenSet J.1 = (weightDerivative w (α + 1))ᶜ := by
    change idealOpenSet (idealOfSet (weightDerivative w (α + 1))ᶜ) = _
    exact idealOpenSet_idealOfSet_eq hDnext.isOpen_compl
  let e := relativeQuotientHullHomeomorph I J
  have hset :
      {t : Spectrum A | t ∈ dualIdealOpen J.1 ∧ t ∈ dualIdealHull I.1} =
        weightStratum w α := by
    ext t
    change t ∈ dualIdealOpen J.1 ∧ t ∈ dualIdealHull I.1 ↔
      t ∈ weightStratum w α
    have hHull : dualIdealHull I.1 = (dualIdealOpen I.1)ᶜ := by
      ext x
      change ((I.1 : Set A) ⊆ algebraKernel x) ↔
        ¬ ¬ ((I.1 : Set A) ⊆ algebraKernel x)
      exact not_not.symm
    change dualIdealOpen I.1 = (weightDerivative w α)ᶜ at hIopen
    change dualIdealOpen J.1 = (weightDerivative w (α + 1))ᶜ at hJopen
    rw [hHull, hIopen, hJopen]
    simp [weightStratum, and_comm]
  exact e.trans (Homeomorph.setCongr hset)


/-- [The dimension weight of a point in a successive canonical Pedersen quotient equals
the ambient dimension weight of its image in the corresponding stratum](goal). -/
lemma dimensionWeight_canonicalPedersenQuotientStratumHomeomorph
    (α : Ordinal.{u + 1})
    (q : Spectrum (successiveQuotient (canonicalPedersenIdeal (A := A)) α)) :
    dimensionWeight (successiveQuotient (canonicalPedersenIdeal (A := A)) α) q =
      dimensionWeight A (canonicalPedersenQuotientStratumHomeomorph α q).1 := by
  change representationDimension q =
    representationDimension (canonicalPedersenQuotientStratumHomeomorph α q).1
  symm
  change representationDimension
    (relativeQuotientHullHomeomorph
      (canonicalPedersenIdeal (A := A) α)
      (canonicalPedersenIdeal (A := A) (α + 1)) q).1 =
    representationDimension q
  exact representationDimension_relativeQuotientHullHomeomorph _ _ q

/-- If [the algebra is type I and all its irreducible representations are
finite-dimensional](hyp:hA), [every successive canonical Pedersen quotient admits
a homogeneous decomposition](goal). -/
lemma canonicalPedersenSuccessiveQuotient_homogeneous
    (hA : HomogeneousFiltrationDomain A) (α : Ordinal.{u + 1}) :
    HasHomogeneousDecomposition
      (successiveQuotient (canonicalPedersenIdeal (A := A)) α) := by
  apply hasHomogeneousDecomposition_of_finite_locallyConstant_dimension
  · intro q
    rw [dimensionWeight_canonicalPedersenQuotientStratumHomeomorph]
    exact hA.2 _
  · have hstr := weightStratum_isLocallyConstant (dimensionWeight A) α
    have hEq :
        dimensionWeight (successiveQuotient (canonicalPedersenIdeal (A := A)) α) =
          fun q ↦ dimensionWeight A (canonicalPedersenQuotientStratumHomeomorph α q).1 := by
      funext q
      exact dimensionWeight_canonicalPedersenQuotientStratumHomeomorph α q
    rw [hEq]
    exact hstr.comp_continuous
      (canonicalPedersenQuotientStratumHomeomorph α).continuous
end Papers.LiminaryCharacterization20261113
