module
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2FixedDimensionRepresentationSpace
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredCountableDensityBridge

/-!
PF-047 source-ball lifting candidate for arXiv:2609.26319v2, §2.2.

This module separates the published C*-algebra gates from paper-owned quotient bookkeeping.
It defines the star operation on a quotient by a star-invariant two-sided ideal, uses
Ideal.quotientKerAlgEquivOfSurjective and upgrades the first-isomorphism map to a StarAlgHom
under the canonical quotient operations, and proves a generic near-lift/rescaling lemma from
Mathlib's IsQuotient.norm_lift. The intended
specialization is the quotient of a fixed-carrier representation by its kernel, followed by the
range restriction.

The source-specific theorem in this candidate uses Murphy §§3.1.4–3.1.5 and the shared
§3.1.6 range-closedness gate imported from the countable-density bridge to obtain the quotient and
range C*-structures, proves IsQuotient for the range restriction from the norm-matched
first-isomorphism map, and transfers finite-vector approximation to source contractions. The
source gates are deliberately explicit and this candidate is not yet compiled. It does not prove
Kaplansky density or the final representation-family Gδ. Mathlib's pinned noncommutative quotient
API supplies the additive quotient norm but explicitly has no normed-ring quotient structure;
the §3.1.4 gate therefore carries the quotient C*-structure together with an explicit norm match.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredSourceBallLift

open scoped CStarAlgebra
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2FixedDimensionRepresentationSpace
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredCountableDensityBridge

universe u v w

variable {A : Type u} {B : Type v} {R : Type w}

/-- Star on the additive quotient by a star-invariant ideal. This is the local algebraic quotient
construction; it uses no published theorem. -/
@[instance_reducible] def quotientStarOfInvariant
    [Ring A] [StarRing A] (I : Ideal A) [I.IsTwoSided]
    (hstar : ∀ ⦃a : A⦄, a ∈ I → star a ∈ I) : Star (A ⧸ I) where
  star := Quotient.map star (by
    intro a b hab
    have habq : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b := Quotient.sound hab
    have habmem : a - b ∈ I := Ideal.Quotient.eq.mp habq
    have hstar_mem : star (a - b) ∈ I := hstar habmem
    have hstar_sub : star a - star b ∈ I := by
      simpa only [star_sub] using hstar_mem
    exact Quotient.exact (Ideal.Quotient.eq.mpr hstar_sub))

@[simp] theorem quotientStarOfInvariant_mk
    [Ring A] [StarRing A] (I : Ideal A) [I.IsTwoSided]
    (hstar : ∀ ⦃a : A⦄, a ∈ I → star a ∈ I) (a : A) :
    (quotientStarOfInvariant I hstar).star (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk I (star a) := rfl

/-- Transport a complex algebra structure along an equality of semiring structures on its carrier.
The transport uses the induced equality of the corresponding dependent `Algebra` types. -/
def transportAlgebra
    {A : Type u} {S T : Semiring A}
    (h : S = T)
    (alg : @Algebra ℂ A (inferInstance : CommSemiring ℂ) S) :
    @Algebra ℂ A (inferInstance : CommSemiring ℂ) T :=
  (congrArg (fun S' : Semiring A =>
    @Algebra ℂ A (inferInstance : CommSemiring ℂ) S') h) ▸ alg

/-! ### Published-source gates

Each gate is restricted to the cited general operator-algebra result. In particular, no gate
asserts the paper's countable irreducibility criterion or the desired near-lift itself.
-/

/-- Source gate: G. J. Murphy, C*-Algebras and Operator Theory, Academic Press (1990),
§3.1, Theorem 3.1.4 (printed pp. 80–81). The quotient by a closed two-sided ideal is a
C*-algebra with its quotient norm and induced algebraic operations. The package fields identify
the C*-structure's ring, scalar map, star, and norm with the canonical quotient structures,
including the closed-submodule quotient norm used by Mathlib. -/
structure MurphyQuotientCStarData
    [CStarAlgebra A] (I : Ideal A) [I.IsTwoSided]
    (hI : IsClosed (I : Set A))
    (hstar : ∀ ⦃a : A⦄, a ∈ I → star a ∈ I) where
  cstar : CStarAlgebra (A ⧸ I)
  ring_agrees : cstar.toNormedRing.toRing = Ideal.Quotient.ring I
  semiring_agrees : cstar.toNormedRing.toSemiring = (Ideal.Quotient.ring I).toSemiring
  algebraMap_agrees : ∀ z : ℂ,
    letI : CStarAlgebra (A ⧸ I) := cstar
    algebraMap ℂ (A ⧸ I) z = Ideal.Quotient.mk I (algebraMap ℂ A z)
  algebra_agrees :
    (inferInstance : @Algebra ℂ (A ⧸ I) (inferInstance : CommSemiring ℂ)
        (Ideal.Quotient.ring I).toSemiring) =
      transportAlgebra semiring_agrees cstar.toNormedAlgebra.toAlgebra
  norm_agrees : ∀ x : A ⧸ I,
    @norm (A ⧸ I) cstar.toNormedRing.toNorm x =
      @norm (A ⧸ I) (Submodule.Quotient.normedAddCommGroup I).toNorm x
  star_agrees : ∀ x : A ⧸ I,
    letI : CStarAlgebra (A ⧸ I) := cstar
    star x = (quotientStarOfInvariant I hstar).star x

/-- Compatibility data used to apply Murphy's isometry theorem when a quotient hom is first
constructed with the canonical algebraic quotient operations. The equalities assert that the
operations used by the hom are exactly those of the supplied C*-algebra structure. -/
structure MurphyCStarAlgebraCompatibility
    (c : CStarAlgebra A) (S : Semiring A)
    (alg : @Algebra ℂ A (inferInstance : CommSemiring ℂ) S) (st : Star A) : Prop where
  semiring_eq : S = c.toNormedRing.toSemiring
  algebra_eq : alg = transportAlgebra semiring_eq.symm c.toNormedAlgebra.toAlgebra
  star_eq : ∀ x, st.star x = c.toStarRing.toStarAddMonoid.toStar.star x

/-- Murphy §3.1, Theorem 3.1.4, in the norm-matched form above. Its use requires the local
quotient star construction and the closed-kernel proof. -/
axiom murphy_3_1_4_closedIdeal_quotient_cstar
    [CStarAlgebra A] (I : Ideal A) [I.IsTwoSided]
    (hI : IsClosed (I : Set A))
    (hstar : ∀ ⦃a : A⦄, a ∈ I → star a ∈ I) : MurphyQuotientCStarData I hI hstar

/-- Source gate: Murphy, §3.1, Theorem 3.1.5 (printed p. 81): every injective *-homomorphism
between C*-algebras is isometric. The compatibility arguments make explicit that the source and
target algebraic operations used by `f` agree with the supplied C*-algebra operations. -/
axiom murphy_3_1_5_injective_starAlgHom_isometric
    [CStarAlgebra A] [CStarAlgebra B]
    {SA : Semiring A}
    {algA : @Algebra ℂ A (inferInstance : CommSemiring ℂ) SA}
    {starA : Star A}
    {SB : Semiring B}
    {algB : @Algebra ℂ B (inferInstance : CommSemiring ℂ) SB}
    {starB : Star B}
    (f : @StarAlgHom ℂ A B (inferInstance : CommSemiring ℂ) SA algA starA SB algB starB)
    (hinj : Function.Injective f)
    (hA : MurphyCStarAlgebraCompatibility (inferInstance : CStarAlgebra A) SA algA starA)
    (hB : MurphyCStarAlgebraCompatibility (inferInstance : CStarAlgebra B) SB algB starB)
    (a : A) :
    ‖f a‖ = ‖a‖

/-- Source-free algebraic first-isomorphism map, exposing the pinned Mathlib construction. -/
noncomputable def quotientKerAlgEquivOfSurjective
    [CommSemiring R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (hf : Function.Surjective f) :
    (A ⧸ RingHom.ker f) ≃ₐ[R] B :=
  Ideal.quotientKerAlgEquivOfSurjective hf

/-- Star quotient map induced by a surjective star algebra homomorphism. The algebra equivalence
is Mathlib's quotient first-isomorphism theorem; the star compatibility is proved by quotient
induction. -/
noncomputable def quotientKerStarAlgHomOfSurjective
    [CommSemiring R] [Star R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    [StarRing A] [StarRing B]
    (f : A →⋆ₐ[R] B) (hf : Function.Surjective f)
    [Star (A ⧸ RingHom.ker (f.toAlgHom))]
    (hstarMk : ∀ a, star (Ideal.Quotient.mk (RingHom.ker (f.toAlgHom)) a) =
      Ideal.Quotient.mk (RingHom.ker (f.toAlgHom)) (star a)) :
    (A ⧸ RingHom.ker (f.toAlgHom)) →⋆ₐ[R] B where
  toAlgHom := (quotientKerAlgEquivOfSurjective f.toAlgHom hf).toAlgHom
  map_star' := by
    intro x
    induction x using Quotient.inductionOn' with
    | h a =>
      change (quotientKerAlgEquivOfSurjective f.toAlgHom hf)
          (star (Ideal.Quotient.mk (RingHom.ker f.toAlgHom) a)) =
        star ((quotientKerAlgEquivOfSurjective f.toAlgHom hf)
          (Ideal.Quotient.mk (RingHom.ker f.toAlgHom) a))
      rw [hstarMk]
      simp [quotientKerAlgEquivOfSurjective,
        Ideal.quotientKerAlgEquivOfSurjective_mk, map_star]

/-- The kernel of a star algebra homomorphism is invariant under star. -/
theorem star_mem_ker_of_starAlgHom
    [CommSemiring R] [Star R] [Semiring A] [StarRing A] [Semiring B] [StarRing B]
    [Algebra R A] [Algebra R B]
    (f : A →⋆ₐ[R] B) {a : A} (ha : a ∈ RingHom.ker (f.toAlgHom)) :
    star a ∈ RingHom.ker (f.toAlgHom) := by
  rw [RingHom.mem_ker] at ha ⊢
  simpa [map_star] using congrArg star ha

/-- Forget the algebraic structure of a contractive star algebra homomorphism while retaining
the bounded-additive-map interface used by IsQuotient. -/
def normedMapOfContractiveStarAlgHom
    [NormedRing A] [NormedRing B] [Star A] [Star B]
    [Algebra ℂ A] [Algebra ℂ B]
    (f : A →⋆ₐ[ℂ] B) (hcontractive : ∀ a, ‖f a‖ ≤ ‖a‖) :
    NormedAddGroupHom A B where
  toFun := f
  map_add' := map_add f
  bound' := ⟨1, fun a => by simpa using hcontractive a⟩

/-- The kernel of the normed additive map is the additive subgroup underlying the algebraic
kernel. -/
theorem normedMapOfContractiveStarAlgHom_ker
    [NormedRing A] [NormedRing B] [Star A] [Star B]
    [Algebra ℂ A] [Algebra ℂ B]
    (f : A →⋆ₐ[ℂ] B) (hcontractive : ∀ a, ‖f a‖ ≤ ‖a‖) :
    (normedMapOfContractiveStarAlgHom f hcontractive).ker =
      (RingHom.ker f.toAlgHom).toAddSubgroup := by
  ext a
  rw [NormedAddGroupHom.mem_ker]
  change f a = 0 ↔ f.toAlgHom a = 0
  rfl

/-- A surjective contractive star hom is a norm quotient once its kernel quotient has the
Mathlib additive-quotient norm and the quotient-to-range algebra isomorphism is isometric.
Isometry is supplied here only by Murphy §3.1 Theorem 3.1.5; the quotient-norm match is an
explicit input from the separately named §3.1 Theorem 3.1.4 gate. -/
theorem normedMapOfContractiveStarAlgHom_isQuotient
    [CStarAlgebra A] [CStarAlgebra B]
    (f : A →⋆ₐ[ℂ] B) (hcontractive : ∀ a, ‖f a‖ ≤ ‖a‖)
    (hf : Function.Surjective f)
    (hI : IsClosed (RingHom.ker f.toAlgHom : Set A))
    (hstar : ∀ ⦃a : A⦄, a ∈ RingHom.ker f.toAlgHom →
      star a ∈ RingHom.ker f.toAlgHom)
    (qData : MurphyQuotientCStarData (RingHom.ker f.toAlgHom) hI hstar) :
    NormedAddGroupHom.IsQuotient
      (normedMapOfContractiveStarAlgHom f hcontractive) := by
  let I := RingHom.ker f.toAlgHom
  let Q := A ⧸ I
  -- Install canonical quotient operations before the C*-structure. This avoids asking Lean to
  -- replace parent instances after the C*-structure has already supplied them.
  letI : Ring Q := Ideal.Quotient.ring I
  letI : Algebra ℂ Q := Ideal.Quotient.algebra ℂ
  letI : Star Q := quotientStarOfInvariant I hstar
  letI : CStarAlgebra Q := qData.cstar
  have hstarMk : ∀ a,
      star (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (star a) :=
    fun a => quotientStarOfInvariant_mk I hstar a
  let e : Q →⋆ₐ[ℂ] B := quotientKerStarAlgHomOfSurjective f hf hstarMk
  have hCompatA : MurphyCStarAlgebraCompatibility qData.cstar
      (inferInstance : Semiring Q) (inferInstance : Algebra ℂ Q) (inferInstance : Star Q) := by
    refine ⟨qData.semiring_agrees.symm, qData.algebra_agrees, ?_⟩
    intro x
    exact (qData.star_agrees x).symm
  have hCompatB : MurphyCStarAlgebraCompatibility (inferInstance : CStarAlgebra B)
      (inferInstance : Semiring B) (inferInstance : Algebra ℂ B) (inferInstance : Star B) := by
    exact ⟨rfl, rfl, fun _ => rfl⟩
  have heInj : Function.Injective e := by
    intro x y hxy
    exact (quotientKerAlgEquivOfSurjective f.toAlgHom hf).injective hxy
  have heIso (x : A ⧸ RingHom.ker f.toAlgHom) : ‖e x‖ = ‖x‖ := by
    exact murphy_3_1_5_injective_starAlgHom_isometric
      (A := A ⧸ RingHom.ker f.toAlgHom) (B := B) (f := e) heInj
      hCompatA hCompatB x
  have hmk (a : A) : e (Ideal.Quotient.mk (RingHom.ker f.toAlgHom) a) = f a := by
    change (quotientKerAlgEquivOfSurjective f.toAlgHom hf)
        (Ideal.Quotient.mk (RingHom.ker f.toAlgHom) a) = f a
    exact Ideal.quotientKerAlgEquivOfSurjective_mk hf a
  refine ⟨?_, ?_⟩
  · intro b
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨a, rfl⟩
  · intro a
    change ‖f a‖ =
      sInf ((fun m => ‖a + m‖) '' (normedMapOfContractiveStarAlgHom f hcontractive).ker)
    rw [normedMapOfContractiveStarAlgHom_ker]
    calc
      ‖f a‖ = ‖e (Ideal.Quotient.mk (RingHom.ker f.toAlgHom) a)‖ := by rw [hmk]
      _ = ‖Ideal.Quotient.mk (RingHom.ker f.toAlgHom) a‖ := heIso _
      _ = @norm (A ⧸ RingHom.ker f.toAlgHom)
            (Submodule.Quotient.normedAddCommGroup (RingHom.ker f.toAlgHom)).toNorm
            (Ideal.Quotient.mk (RingHom.ker f.toAlgHom) a) := qData.norm_agrees _
      _ = sInf ((fun m => ‖a + m‖) '' (RingHom.ker f.toAlgHom).toAddSubgroup) := by
        change @norm (A ⧸ RingHom.ker f.toAlgHom)
          (Submodule.Quotient.normedAddCommGroup (RingHom.ker f.toAlgHom)).toNorm
          (QuotientAddGroup.mk' (RingHom.ker f.toAlgHom).toAddSubgroup a) = _
        exact quotient_norm_mk_eq (RingHom.ker f.toAlgHom).toAddSubgroup a

/-- From IsQuotient, a preimage can be chosen within any positive norm error. This is the
Mathlib quotient-norm interface used by the source-ball argument. -/
theorem exists_near_preimage_of_isQuotient
    {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (q : NormedAddGroupHom E F) (hq : NormedAddGroupHom.IsQuotient q)
    (b : F) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : E, q a = b ∧ ‖a‖ < ‖b‖ + ε :=
  hq.norm_lift hε b

/-- Turn a near-minimal preimage of a contraction into a source contraction, while changing its
image by a small amount in norm. This is a generic paper-owned rescaling lemma. -/
theorem exists_contractive_preimage_close
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (q : NormedAddGroupHom E F)
    (hqLinear : ∀ (c : ℂ) (a : E), q (c • a) = c • q a)
    (hq : NormedAddGroupHom.IsQuotient q)
    {b : F} (hb : ‖b‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : E, ‖a‖ ≤ 1 ∧ ‖q a - b‖ < ε := by
  obtain ⟨a₀, ha₀, hnorm⟩ := hq.norm_lift hε b
  let c : ℝ := (1 + ε)⁻¹
  let a : E := (c : ℂ) • a₀
  have hcpos : 0 < c := by
    dsimp [c]
    positivity
  have hcnorm : ‖(c : ℂ)‖ = c := by
    rw [Complex.norm_real]
    exact abs_of_nonneg hcpos.le
  have haBound : ‖a‖ < 1 := by
    change ‖(c : ℂ) • a₀‖ < 1
    rw [norm_smul, hcnorm]
    calc
      c * ‖a₀‖ < c * (‖b‖ + ε) := mul_lt_mul_of_pos_left hnorm hcpos
      _ ≤ c * (1 + ε) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hb ε) hcpos.le
      _ = 1 := by
        dsimp [c]
        field_simp
  refine ⟨a, haBound.le, ?_⟩
  have hqa : q a = (c : ℂ) • b := by
    dsimp [a]
    change q ((c : ℂ) • a₀) = (c : ℂ) • b
    calc
      q ((c : ℂ) • a₀) = (c : ℂ) • q a₀ := hqLinear (c : ℂ) a₀
      _ = (c : ℂ) • b := by rw [ha₀]
  have hsub : (c : ℂ) • b - b = ((c : ℂ) - 1) • b := by
    rw [sub_smul, one_smul]
  have hc_le_one : c ≤ 1 := by
    dsimp [c]
    exact (inv_le_one₀ (by positivity)).2 (by linarith)
  have hcminus : ‖(c : ℂ) - 1‖ = 1 - c := by
    have hcomplex : (c : ℂ) - 1 = -((1 - c : ℝ) : ℂ) := by push_cast; ring
    rw [hcomplex, norm_neg, Complex.norm_real]
    exact Real.norm_of_nonneg (by linarith : 0 ≤ 1 - c)
  calc
    ‖q a - b‖ = ‖((c : ℂ) - 1) • b‖ := by rw [hqa, hsub]
    _ = ‖(c : ℂ) - 1‖ * ‖b‖ := norm_smul _ _
    _ = (1 - c) * ‖b‖ := by rw [hcminus]
    _ ≤ 1 - c := mul_le_of_le_one_right (by linarith : 0 ≤ 1 - c) hb
    _ < ε := by
      have hden : 0 < 1 + ε := by linarith
      have hratio : 1 - c = ε / (1 + ε) := by
        dsimp [c]
        field_simp [ne_of_gt hden]
        ring
      rw [hratio]
      exact (div_lt_iff₀ hden).2 (by nlinarith [mul_pos hden hε])

/-- Finite-vector form of the generic source-ball estimate. `act` is a linear action of the quotient
range on the Hilbert space; a norm-nonincreasing action turns operator-norm closeness into the
finite strong-operator estimate. -/
theorem exists_contractive_preimage_finiteVector_close
    {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (q : NormedAddGroupHom E F)
    (hqLinear : ∀ (c : ℂ) (a : E), q (c • a) = c • q a)
    (hq : NormedAddGroupHom.IsQuotient q)
    (act : F →ₗ[ℂ] H →L[ℂ] H)
    (hact : ∀ x, ‖act x‖ ≤ ‖x‖)
    {b : F} (hb : ‖b‖ ≤ 1) (S : Finset H) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : E, ‖a‖ ≤ 1 ∧ ∀ ξ ∈ S,
      dist ((act (q a)) ξ) ((act b) ξ) < ε := by
  classical
  by_cases hS : S.Nonempty
  · let M : ℝ := S.sup' hS fun ξ => ‖ξ‖
    have hM : 0 ≤ M := by
      obtain ⟨ξ, hξ⟩ := hS
      exact (norm_nonneg _).trans (Finset.le_sup' (fun ξ => ‖ξ‖) hξ)
    let δ : ℝ := ε / (M + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨a, ha, hclose⟩ :=
      exists_contractive_preimage_close q hqLinear hq hb hδ
    refine ⟨a, ha, ?_⟩
    intro ξ hξ
    have hξM : ‖ξ‖ ≤ M := Finset.le_sup' (fun ξ => ‖ξ‖) hξ
    have hξfactor : ‖ξ‖ ≤ M + 1 := by linarith
    have haction :
        dist ((act (q a)) ξ) ((act b) ξ) ≤ ‖q a - b‖ * ‖ξ‖ := by
      rw [dist_eq_norm, ← ContinuousLinearMap.sub_apply, ← map_sub act]
      calc
        ‖act (q a - b) ξ‖ ≤ ‖act (q a - b)‖ * ‖ξ‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖q a - b‖ * ‖ξ‖ :=
          mul_le_mul_of_nonneg_right (hact _) (norm_nonneg _)
    have hprod : ‖q a - b‖ * ‖ξ‖ < δ * (M + 1) := by
      calc
        ‖q a - b‖ * ‖ξ‖ ≤ ‖q a - b‖ * (M + 1) :=
          mul_le_mul_of_nonneg_left hξfactor (norm_nonneg _)
        _ < δ * (M + 1) := mul_lt_mul_of_pos_right hclose (by linarith)
    have hδM : δ * (M + 1) = ε := by
      dsimp [δ]
      field_simp
    exact lt_of_le_of_lt haction (hδM ▸ hprod)
  · refine ⟨0, by simp, ?_⟩
    intro ξ hξ
    exact (hS ⟨ξ, hξ⟩).elim

/-- Kernel of the fixed-carrier representation, viewed as an ideal. -/
abbrev representationKernel {D : Type u} {H : Type v}
    [CStarAlgebra D] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : RepOn D H) : Ideal D := RingHom.ker (π.rangeRestrict.toAlgHom)

/-- The representation kernel is closed because the representation is continuous. -/
theorem representationKernel_isClosed
    {D : Type u} {H : Type v} [CStarAlgebra D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : RepOn D H) : IsClosed (representationKernel π : Set D) := by
  let _ := NonUnitalStarAlgHom.instContinuousLinearMapClassComplex
    (F := D →⋆ₙₐ[ℂ] (H →L[ℂ] H))
  have hcont : Continuous (fun a : D => π a) := by
    change Continuous (π.toNonUnitalStarAlgHom : D → H →L[ℂ] H)
    exact map_continuous _
  have hpre : IsClosed ((fun a : D => π a) ⁻¹' ({0} : Set (H →L[ℂ] H))) :=
    isClosed_singleton.preimage hcont
  have hker : (representationKernel π : Set D) =
      (fun a : D => π a) ⁻¹' ({0} : Set (H →L[ℂ] H)) := by
    ext a
    change π.rangeRestrict a = 0 ↔ π a = 0
    constructor
    · intro h
      exact congrArg (fun x : π.range => (x : H →L[ℂ] H)) h
    · intro h
      exact Subtype.ext h
  rw [hker]
  exact hpre

/-- The fixed-carrier representation range inherits a C*-algebra structure after the separately
cited closed-range theorem. -/
@[instance_reducible] noncomputable def representationRangeCStar
    {D : Type u} {H : Type v} [CStarAlgebra D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : RepOn D H) : CStarAlgebra π.range := by
  have hclosed := murphy_3_1_6_starHom_range_closed π
  have hclosed' : IsClosed (π.range : Set (H →L[ℂ] H)) := by
    simpa [StarAlgHom.range] using hclosed
  exact StarSubalgebra.cstarAlgebra π.range (h_closed := hclosed')

/-- Source-specific quotient theorem: the representation range restriction is a norm quotient.
The proof consumes Murphy §§3.1.4–3.1.6 separately, Mathlib's quotient first-isomorphism map,
and the local star quotient bookkeeping. -/
theorem representationRange_isQuotient
    {D : Type u} {H : Type v} [CStarAlgebra D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : RepOn D H) :
    letI : CStarAlgebra π.range := representationRangeCStar π
    ∃ q : NormedAddGroupHom D π.range,
      NormedAddGroupHom.IsQuotient q ∧
        (∀ (c : ℂ) (a : D), q (c • a) = c • q a) ∧
        (∀ a : D, q a = π.rangeRestrict a) := by
  letI : CStarAlgebra π.range := representationRangeCStar π
  letI : Algebra ℂ π.range :=
    (representationRangeCStar π).toNormedAlgebra.toAlgebra
  let I := representationKernel π
  have hstar : ∀ ⦃a : D⦄, a ∈ I → star a ∈ I := by
    intro a ha
    exact star_mem_ker_of_starAlgHom π.rangeRestrict ha
  have hIclosed : IsClosed (I : Set D) := representationKernel_isClosed π
  let qData := murphy_3_1_4_closedIdeal_quotient_cstar I hIclosed hstar
  letI : CStarAlgebra (D ⧸ I) := qData.cstar
  have hcontractive : ∀ a : D, ‖π.rangeRestrict a‖ ≤ ‖a‖ := by
    intro a
    change ‖π a‖ ≤ ‖a‖
    exact NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom a
  have hsurjective : Function.Surjective π.rangeRestrict := by
    intro x
    rcases x with ⟨x, ⟨a, rfl⟩⟩
    exact ⟨a, rfl⟩
  refine ⟨normedMapOfContractiveStarAlgHom π.rangeRestrict hcontractive, ?_, ?_, ?_⟩
  · exact normedMapOfContractiveStarAlgHom_isQuotient
      π.rangeRestrict hcontractive hsurjective hIclosed hstar qData
  · intro c a
    change π.rangeRestrict (c • a) = c • π.rangeRestrict a
    exact map_smul π.rangeRestrict c a
  · intro a
    rfl

/-- Kaplansky-type finite-vector transfer input: a contraction already in the represented range
can be approximated on any finite vector set by the image of a contraction from the source
algebra. This is the near-minimal lift step needed after the separate Kaplansky gate. -/
theorem representationRange_sourceBall_finiteVector
    {D : Type u} {H : Type v} [CStarAlgebra D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : RepOn D H) (b : π.range) (hb : ‖b‖ ≤ 1)
    (S : Finset H) {ε : ℝ} (hε : 0 < ε) :
    letI : CStarAlgebra π.range := representationRangeCStar π
    ∃ a : D, ‖a‖ ≤ 1 ∧ ∀ ξ ∈ S,
      dist (π a ξ) ((b : H →L[ℂ] H) ξ) < ε := by
  letI : CStarAlgebra π.range := representationRangeCStar π
  letI : Algebra ℂ π.range :=
    (representationRangeCStar π).toNormedAlgebra.toAlgebra
  obtain ⟨q, hq, hlinear, hq_apply⟩ := representationRange_isQuotient π
  let act : π.range →ₗ[ℂ] H →L[ℂ] H := {
    toFun := fun x => x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hact : ∀ x : π.range, ‖act x‖ ≤ ‖x‖ := fun _ => le_of_eq rfl
  obtain ⟨a, ha, happrox⟩ := exists_contractive_preimage_finiteVector_close
    q hlinear hq act hact hb S hε
  refine ⟨a, ha, ?_⟩
  have hleft (a : D) : act (q a) = π a := by
    change ((q a : π.range) : H →L[ℂ] H) = π a
    rw [hq_apply a]
    rfl
  have hright (x : π.range) : act x = (x : H →L[ℂ] H) := rfl
  intro ξ hξ
  simpa only [hleft, hright] using happrox ξ hξ

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredSourceBallLift

end
