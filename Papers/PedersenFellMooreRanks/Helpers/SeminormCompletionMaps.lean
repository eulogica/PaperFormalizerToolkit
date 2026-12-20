module
public import Papers.PedersenFellMooreRanks.Helpers.UniversalCStarCompletion

/-!
# Maps between canonical C*-seminorm completions

A seminorm-contractive map extends to the actual canonical completion. A linear map which
preserves multiplication and involution modulo the target nullspace also extends. Surjectivity
is proved by extending an explicitly bounded linear right inverse; no closed-range theorem is
assumed.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped CStarAlgebra
namespace Papers.PedersenFellMooreRanks.CanonicalCStarCompletion
universe u v
variable {E : Type u} [NonUnitalRing E] [Module ℂ E] [StarRing E]
  [StarModule ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
  {F : Type v} [NonUnitalRing F] [Module ℂ F] [StarRing F]
  [StarModule ℂ F] [IsScalarTower ℂ F F] [SMulCommClass ℂ F F]
  (p : Data E) (q : Data F)

/-- Given [source](hyp:p) and [target C*-seminorm data](hyp:q), [a complex-linear map preserving
multiplication and involution](hyp:f) that [does not increase the seminorm](hyp:hf) has an
[extension to a homomorphism between the canonical C*-completions](goal). -/
noncomputable def map (f : E →⋆ₙₐ[ℂ] F) (hf : ∀ x, q.seminorm (f x) ≤ p.seminorm x) :
    Carrier p →⋆ₙₐ[ℂ] Carrier q :=
  lift p ((of q).comp f) (fun x ↦ (norm_of q (f x)).le.trans (hf x))

/-- If [the homomorphism does not increase the seminorm](hyp:hf), then [its extension sends the
canonical image of a source element to the canonical image of that element's image under the
original homomorphism](goal). -/
@[simp] lemma map_of (f : E →⋆ₙₐ[ℂ] F) (hf : ∀ x, q.seminorm (f x) ≤ p.seminorm x)
    (x : E) : map p q f hf (of p x) = of q (f x) := lift_of _ _ _ _

/-- Given [source](hyp:p) and [target C*-seminorm data](hyp:q), [a complex-linear map from the
target algebra to the source algebra](hyp:s), [a real bound](hyp:C), and [a bound on its output
seminorm by that constant times the input seminorm](hyp:hs), the [continuous linear extension
from the target completion to the source completion](goal) extends this map. -/
noncomputable def boundedLinearCompletionSection (s : F →ₗ[ℂ] E)
    (C : ℝ) (hs : ∀ y, p.seminorm (s y) ≤ C * q.seminorm y) :
    Carrier q →L[ℂ] Carrier p :=
  (({toFun := fun y ↦ s (show F from y)
     map_add' := map_add s
     map_smul' := map_smul s} : WithSeminorm q →ₗ[ℂ] WithSeminorm p).mkContinuous C hs).completion

/-- If [the linear map's output seminorm is bounded by the given constant times the input
seminorm](hyp:hs), then [its continuous extension sends the canonical image of an element to
the canonical image of its image under the original linear map](goal). -/
@[simp] lemma boundedLinearCompletionSection_of (s : F →ₗ[ℂ] E)
    (C : ℝ) (hs : ∀ y, p.seminorm (s y) ≤ C * q.seminorm y) (y : F) :
    boundedLinearCompletionSection p q s C hs (of q y) = of p (s y) :=
  ContinuousLinearMap.completion_apply_coe _ _

-- keep: Preserve the verified public map_surjective_of_bounded_linear_section interface in SeminormCompletionMaps from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- If [the homomorphism does not increase the seminorm](hyp:hf), [a linear map in the reverse
direction is bounded by the given seminorm constant](hyp:hs), and [that map is a right inverse
of the homomorphism](hyp:hfs), then [the homomorphism's extension to the canonical completions
is surjective](goal). -/
lemma map_surjective_of_bounded_linear_section (f : E →⋆ₙₐ[ℂ] F)
    (hf : ∀ x, q.seminorm (f x) ≤ p.seminorm x) (s : F →ₗ[ℂ] E)
    (C : ℝ) (hs : ∀ y, p.seminorm (s y) ≤ C * q.seminorm y)
    (hfs : ∀ y, f (s y) = y) : Function.Surjective (map p q f hf) := by
  let S := boundedLinearCompletionSection p q s C hs
  have h : (fun y ↦ map p q f hf (S y)) = id := by
    apply (denseRange_of q).equalizer
      ((map_continuous (map p q f hf)).comp S.continuous) continuous_id
    funext y
    change map p q f hf (boundedLinearCompletionSection p q s C hs (of q y)) = of q y
    rw [boundedLinearCompletionSection_of, map_of, hfs]
  intro y
  exact ⟨S y, congrFun h y⟩

/-- Given [target C*-seminorm data](hyp:q) and [a complex-linear map into the target algebra](hyp:T)
whose [multiplication errors have zero target seminorm](hyp:hmul) and whose [involution errors
have zero target seminorm](hyp:hstar), the [homomorphism into the target completion](goal) sends
each source element to the canonical image of its image under the linear map. -/
noncomputable def linearToCompletionHom (T : E →ₗ[ℂ] F)
    (hmul : ∀ x y, q.seminorm (T (x * y) - T x * T y) = 0)
    (hstar : ∀ x, q.seminorm (T (star x) - star (T x)) = 0) :
    E →⋆ₙₐ[ℂ] Carrier q where
  toFun x := of q (T x)
  map_zero' := by rw [map_zero, map_zero]
  map_add' x y := by rw [map_add, map_add]
  map_smul' c x := by rw [map_smul, map_smul]; rfl
  map_mul' x y := by
    apply sub_eq_zero.mp
    rw [← map_mul (of q), ← map_sub (of q)]
    apply norm_eq_zero.mp
    rw [norm_of, hmul]
  map_star' x := by
    apply sub_eq_zero.mp
    rw [← map_star (of q), ← map_sub (of q)]
    apply norm_eq_zero.mp
    rw [norm_of, hstar]

/-- Given [source](hyp:p) and [target C*-seminorm data](hyp:q), [a complex-linear map](hyp:T) whose
[multiplication errors have zero target seminorm](hyp:hmul), whose [involution errors have zero
target seminorm](hyp:hstar), and which [does not increase the seminorm](hyp:hT), the [induced
homomorphism between the canonical completions](goal) extends the linear map. -/
noncomputable def mapLinear (T : E →ₗ[ℂ] F)
    (hmul : ∀ x y, q.seminorm (T (x * y) - T x * T y) = 0)
    (hstar : ∀ x, q.seminorm (T (star x) - star (T x)) = 0)
    (hT : ∀ x, q.seminorm (T x) ≤ p.seminorm x) :
    Carrier p →⋆ₙₐ[ℂ] Carrier q :=
  lift p (linearToCompletionHom q T hmul hstar)
    (fun x ↦ (norm_of q (T x)).le.trans (hT x))

/-- If [the linear map's multiplication errors have zero target seminorm](hyp:hmul), [its
involution errors have zero target seminorm](hyp:hstar), and [it does not increase the
seminorm](hyp:hT), then [the induced completion homomorphism sends the canonical image of an
element to the canonical image of its image under the linear map](goal). -/
@[simp] lemma mapLinear_of (T : E →ₗ[ℂ] F)
    (hmul : ∀ x y, q.seminorm (T (x * y) - T x * T y) = 0)
    (hstar : ∀ x, q.seminorm (T (star x) - star (T x)) = 0)
    (hT : ∀ x, q.seminorm (T x) ≤ p.seminorm x) (x : E) :
    mapLinear p q T hmul hstar hT (of p x) = of q (T x) := lift_of _ _ _ _

/-- If [the linear map's multiplication errors have zero target seminorm](hyp:hmul), [its
involution errors have zero target seminorm](hyp:hstar), and [it does not increase the
seminorm](hyp:hT), and if [a reverse linear map satisfies the given seminorm bound](hyp:hs) and
[is a right inverse](hyp:hTs), then [the induced homomorphism between canonical completions
is surjective](goal). -/
lemma mapLinear_surjective_of_bounded_section (T : E →ₗ[ℂ] F)
    (hmul : ∀ x y, q.seminorm (T (x * y) - T x * T y) = 0)
    (hstar : ∀ x, q.seminorm (T (star x) - star (T x)) = 0)
    (hT : ∀ x, q.seminorm (T x) ≤ p.seminorm x) (s : F →ₗ[ℂ] E)
    (C : ℝ) (hs : ∀ y, p.seminorm (s y) ≤ C * q.seminorm y)
    (hTs : ∀ y, T (s y) = y) :
    Function.Surjective (mapLinear p q T hmul hstar hT) := by
  let S := boundedLinearCompletionSection p q s C hs
  have h : (fun y ↦ mapLinear p q T hmul hstar hT (S y)) = id := by
    apply (denseRange_of q).equalizer
      ((map_continuous (mapLinear p q T hmul hstar hT)).comp S.continuous) continuous_id
    funext y
    change mapLinear p q T hmul hstar hT
      (boundedLinearCompletionSection p q s C hs (of q y)) = of q y
    rw [boundedLinearCompletionSection_of, mapLinear_of, hTs]
  intro y
  exact ⟨S y, congrFun h y⟩
end Papers.PedersenFellMooreRanks.CanonicalCStarCompletion
