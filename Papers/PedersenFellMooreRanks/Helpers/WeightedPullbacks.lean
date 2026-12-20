module
public import Papers.PedersenFellMooreRanks.Helpers.WeightedProducts
/-!
# Weighted ranks under continuous restrictions and open quotient maps
-/

@[expose] public section

universe u
namespace Papers.PedersenFellMooreRanks
open Set Ordinal Order
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- [The weighted derivative at a successor stage is the preceding derivative with the points
where the weight is locally constant on that derivative removed](goal). -/
lemma weightDerivative_add_one (w : X → ℕ) (α : Ordinal.{u}) :
    weightDerivative w (α + 1) =
      weightDerivative w α \ localConstancyLocus w (weightDerivative w α) := by
  unfold weightDerivative
  rw [OrdinalApprox.gfpApprox_add_one (weightRemoval w) (subset_univ _) α]
  rfl

/-- If [a map is continuous](hyp:hf), then [at every ordinal stage the derivative for the
weight composed with the map is contained in the preimage of the target's weighted
derivative](goal). -/
lemma weightDerivative_continuous_preimage_subset (f : X → Y) (hf : Continuous f)
    (w : Y → ℕ) (α : Ordinal.{u}) :
    weightDerivative (w ∘ f) α ⊆ f ⁻¹' weightDerivative w α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp [weightDerivative, OrdinalApprox.gfpApprox_zero]
  | add_one α ih =>
      rw [weightDerivative_add_one, weightDerivative_add_one]
      rintro x ⟨hx, hn⟩
      refine ⟨ih hx, ?_⟩
      rintro ⟨_, U, hU, hfxU, hconst⟩
      apply hn
      refine ⟨hx, f ⁻¹' U, hU.preimage hf, hfxU, ?_⟩
      intro y hy
      exact hconst (f y) ⟨hy.1, ih hy.2⟩
  | limit α hα ih =>
      unfold weightDerivative
      rw [OrdinalApprox.gfpApprox_of_isSuccLimit (weightRemoval (w ∘ f)) hα,
        OrdinalApprox.gfpApprox_of_isSuccLimit (weightRemoval w) hα]
      simp only [iInf_eq_iInter]
      intro x hx
      change f x ∈ ⋂ β : Iio α, weightDerivative w β.1
      apply Set.mem_iInter.mpr
      intro β
      exact ih β.1 β.2 (Set.mem_iInter.mp hx β)

/-- If [a map is continuous](hyp:hf) and [its target is a preliminary weighted space](hyp:hY),
then [each point's order for the composed weight is at most the order of its image](goal). -/
lemma pointOrder_comp_le (f : X → Y) (hf : Continuous f) (w : Y → ℕ)
    (hY : PreliminarySpace Y w) (x : X) :
    pointOrder (w ∘ f) x ≤ pointOrder w (f x) := by
  have hy := mem_weightStratum_pointOrder w hY (f x)
  have hxnot : x ∉ weightDerivative (w ∘ f) (pointOrder w (f x) + 1) :=
    fun hx ↦ hy.2 (weightDerivative_continuous_preimage_subset f hf w _ hx)
  obtain ⟨β, hβ, hxβ⟩ := exists_stratum_of_notMem_derivative (w ∘ f) x _ hxnot
  rw [pointOrder_eq_of_mem_stratum (w ∘ f) x β hxβ]
  exact lt_add_one_iff.mp hβ

/-- If [a map is continuous](hyp:hf) and [its target is a preliminary weighted space](hyp:hY),
then [each point's rank for the composed weight is at most the rank of its image](goal). -/
lemma pointRank_comp_le (f : X → Y) (hf : Continuous f) (w : Y → ℕ)
    (hY : PreliminarySpace Y w) (x : X) :
    pointRank (w ∘ f) x ≤ pointRank w (f x) := by
  unfold pointRank
  exact add_le_add (mul_le_mul_right (pointOrder_comp_le f hf w hY x) _) le_rfl

/-- If [a map is continuous](hyp:hf) and [its target is a preliminary weighted space](hyp:hY),
then [the rank of its source with the composed weight is at most the target's weighted
rank](goal). -/
lemma spaceRank_comp_le (f : X → Y) (hf : Continuous f) (w : Y → ℕ)
    (hY : PreliminarySpace Y w) : spaceRank (w ∘ f) ≤ spaceRank w := by
  apply Ordinal.iSup_le
  intro x
  exact (pointRank_comp_le f hf w hY x).trans (Ordinal.le_iSup _ (f x))

/-- If [a map is continuous](hyp:hf) and [maps open sets to open sets](hyp:hopen), then
[the points where the composed weight is locally constant on the preimage of a set are
exactly the preimage of the points where the target weight is locally constant on that
set](goal). -/
lemma localConstancyLocus_openMap_preimage (f : X → Y) (hf : Continuous f)
    (hopen : IsOpenMap f) (w : Y → ℕ) (S : Set Y) :
    localConstancyLocus (w ∘ f) (f ⁻¹' S) = f ⁻¹' localConstancyLocus w S := by
  ext x
  constructor
  · rintro ⟨hxS, U, hU, hxU, hconst⟩
    refine ⟨hxS, f '' U, hopen U hU, ⟨x, hxU, rfl⟩, ?_⟩
    intro y hy
    obtain ⟨z, hzU, hzy⟩ := hy.1
    have hzS : z ∈ f ⁻¹' S := by change f z ∈ S; rw [hzy]; exact hy.2
    simpa [Function.comp_def, hzy] using hconst z ⟨hzU, hzS⟩
  · rintro ⟨hxS, V, hV, hfxV, hconst⟩
    exact ⟨hxS, f ⁻¹' V, hV.preimage hf, hfxV,
      fun y hy ↦ hconst (f y) ⟨hy.1, hy.2⟩⟩

/-- If [a map is continuous](hyp:hf) and [maps open sets to open sets](hyp:hopen), then
[at every ordinal stage the derivative for the composed weight equals the preimage of the
target's weighted derivative](goal). -/
lemma weightDerivative_openMap_preimage (f : X → Y) (hf : Continuous f)
    (hopen : IsOpenMap f) (w : Y → ℕ) (α : Ordinal.{u}) :
    weightDerivative (w ∘ f) α = f ⁻¹' weightDerivative w α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp [weightDerivative, OrdinalApprox.gfpApprox_zero]
  | add_one α ih =>
      rw [weightDerivative_add_one, weightDerivative_add_one, ih,
        localConstancyLocus_openMap_preimage f hf hopen, preimage_sdiff]
  | limit α hα ih =>
      unfold weightDerivative
      rw [OrdinalApprox.gfpApprox_of_isSuccLimit (weightRemoval (w ∘ f)) hα,
        OrdinalApprox.gfpApprox_of_isSuccLimit (weightRemoval w) hα]
      simp only [iInf_eq_iInter, preimage_iInter]
      exact iInter_congr fun β ↦ ih β.1 β.2

/-- If [a map is continuous](hyp:hf) and [maps open sets to open sets](hyp:hopen), then
[each point's order for the composed weight equals the order of its image](goal). -/
lemma pointOrder_openMap_comp (f : X → Y) (hf : Continuous f)
    (hopen : IsOpenMap f) (w : Y → ℕ) (x : X) :
    pointOrder (w ∘ f) x = pointOrder w (f x) := by
  have hstr (α : Ordinal.{u}) :
      weightStratum (w ∘ f) α = f ⁻¹' weightStratum w α := by
    simp only [weightStratum, weightDerivative_openMap_preimage f hf hopen,
      preimage_sdiff]
  simp only [pointOrder, hstr, mem_preimage]

/-- If [a map is continuous](hyp:hf), [maps open sets to open sets](hyp:hopen), and
[is surjective](hyp:hsurj), then [the rank of its source with the composed weight equals
the target's weighted rank](goal). -/
lemma spaceRank_openMap_comp (f : X → Y) (hf : Continuous f)
    (hopen : IsOpenMap f) (hsurj : Function.Surjective f) (w : Y → ℕ) :
    spaceRank (w ∘ f) = spaceRank w := by
  have hr (x : X) : pointRank (w ∘ f) x = pointRank w (f x) := by
    simp only [pointRank, pointOrder_openMap_comp f hf hopen, Function.comp_apply]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro x
    exact (hr x).trans_le (Ordinal.le_iSup _ (f x))
  · apply Ordinal.iSup_le
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    exact (hr x).symm.trans_le (Ordinal.le_iSup _ x)

end Papers.PedersenFellMooreRanks
