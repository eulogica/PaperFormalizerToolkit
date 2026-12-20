module

public import Papers.LiminaryCharacterization20261113.Helpers.Derivatives

/-! # Derivatives and ordinal invariants under restriction -/

public section

universe u
namespace Papers.LiminaryCharacterization20261113
open Set Filter Order Ordinal
open scoped Topology

variable {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]

-- @node: localConstancyLocus_pullback
/-- Suppose [the map between the spaces is continuous](hyp:hf), [it maps the source subset
into the target subset](hyp:hST), [the chosen point belongs to the source subset](hyp:hz),
and [the target weight is locally constant at its image relative to the target subset](hyp:hloc).
Then [the weight pulled back along the map is locally constant at the chosen point relative
to the source subset](goal). -/
lemma localConstancyLocus_pullback (w : X → ℕ∞) (f : Z → X) (hf : Continuous f)
    {S : Set Z} {T : Set X} (hST : S ⊆ f ⁻¹' T) {z : Z}
    (hz : z ∈ S) (hloc : f z ∈ localConstancyLocus w T) :
    z ∈ localConstancyLocus (w ∘ f) S := by
  obtain ⟨_, V, hV, hzV, hconst⟩ := (localConstancyLocus_iff _ _ _).mp hloc
  exact (localConstancyLocus_iff _ _ _).mpr
    ⟨hz, f ⁻¹' V, hV.preimage hf, hzV, fun y hy ↦ hconst (f y) ⟨hy.1, hST hy.2⟩⟩

-- @node: weightDerivative_pullback_subset
/-- If [the map between the spaces is continuous](hyp:hf), then [the stage-α derivative
of the pulled-back weight is contained in the inverse image of the original stage-α
derivative](goal). -/
lemma weightDerivative_pullback_subset (w : X → ℕ∞) (f : Z → X) (hf : Continuous f)
    (α : Ordinal.{u}) : weightDerivative (w ∘ f) α ⊆ f ⁻¹' weightDerivative w α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp [weightDerivative_zero]
  | add_one α ih =>
    rw [weightDerivative_succ, weightDerivative_succ]
    intro z hz
    exact ⟨ih hz.1, fun h ↦ hz.2 (localConstancyLocus_pullback w f hf ih hz.1 h)⟩
  | limit α hα ih =>
    rw [weightDerivative_limit _ _ hα, weightDerivative_limit _ _ hα]
    intro z hz
    exact mem_iInter.mpr fun β ↦ ih β.1 β.2 (mem_iInter.mp hz β)

-- @node: localConstancyLocus_open_preimage
/-- If [the restricting subset is open](hyp:hU), then [the local constancy locus of the
restricted weight relative to the restricted target subset is exactly the original
relative local constancy locus intersected with the open subset](goal). -/
lemma localConstancyLocus_open_preimage (w : X → ℕ∞) (U : Set X) (hU : IsOpen U)
    (T : Set X) :
    localConstancyLocus (fun x : U ↦ w x.1) (Subtype.val ⁻¹' T) =
      Subtype.val ⁻¹' localConstancyLocus w T := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxT, V, hV, hxV, hc⟩ := (localConstancyLocus_iff _ _ _).mp hx
    apply (localConstancyLocus_iff _ _ _).mpr
    refine ⟨hxT, Subtype.val '' V, hU.isOpenMap_subtype_val V hV, ⟨x, hxV, rfl⟩, ?_⟩
    rintro y ⟨⟨z, hz, rfl⟩, hyT⟩
    exact hc z ⟨hz, hyT⟩
  · intro hx
    exact localConstancyLocus_pullback w Subtype.val continuous_subtype_val
      (fun _ h ↦ h) hx.1 hx

-- @node: weightDerivative_open_preimage
/-- If [the restricting subset is open](hyp:hU), then [the stage-α derivative of the
restricted weight consists exactly of the points of that open subset belonging to the
original stage-α derivative](goal). -/
lemma weightDerivative_open_preimage (w : X → ℕ∞) (U : Set X) (hU : IsOpen U)
    (α : Ordinal.{u}) :
    weightDerivative (fun x : U ↦ w x.1) α = Subtype.val ⁻¹' weightDerivative w α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp [weightDerivative_zero]
  | add_one α ih =>
    rw [weightDerivative_succ, weightDerivative_succ, ih,
      localConstancyLocus_open_preimage w U hU]
    rfl
  | limit α hα ih =>
    rw [weightDerivative_limit _ _ hα, weightDerivative_limit _ _ hα]
    ext x
    simp only [mem_iInter, mem_preimage]
    exact forall_congr' fun β ↦ by rw [ih β.1 β.2]; rfl

-- @node: weightStratum_open_preimage
/-- If [the restricting subset is open](hyp:hU), then [the stage-α stratum of the
restricted weight consists exactly of the points of that open subset belonging to the
original stage-α stratum](goal). -/
lemma weightStratum_open_preimage (w : X → ℕ∞) (U : Set X) (hU : IsOpen U)
    (α : Ordinal.{u}) :
    weightStratum (fun x : U ↦ w x.1) α = Subtype.val ⁻¹' weightStratum w α := by
  simp only [weightStratum, weightDerivative_open_preimage w U hU]
  rfl

-- @node: exists_stratum_of_notMem_derivative
/-- If [a point is absent from the stage-α derivative](hyp:hx), then
[it belongs to a stratum at some stage strictly earlier than α](goal). -/
lemma exists_stratum_of_notMem_derivative (w : X → ℕ∞) (α : Ordinal.{u}) (x : X)
    (hx : x ∉ weightDerivative w α) : ∃ β < α, x ∈ weightStratum w β := by
  induction α using Ordinal.limitRecOn with
  | zero => exact False.elim (hx (by rw [weightDerivative_zero]; trivial))
  | add_one α ih =>
    by_cases h : x ∈ weightDerivative w α
    · exact ⟨α, lt_add_one α, h, hx⟩
    · obtain ⟨β, hβ, hxβ⟩ := ih h
      exact ⟨β, hβ.trans (lt_add_one α), hxβ⟩
  | limit α hα ih =>
    rw [weightDerivative_limit _ _ hα] at hx
    obtain ⟨β, hβ⟩ := not_forall.mp (fun h ↦ hx (mem_iInter.mpr h))
    obtain ⟨γ, hγ, hxγ⟩ := ih β.1 β.2 hβ
    exact ⟨γ, hγ.trans β.2, hxγ⟩

-- @node: weightStratum_index_unique
/-- If [a point belongs to the stage-α stratum](hyp:hα) and
[also belongs to the stage-β stratum](hyp:hβ), then [α and β are equal](goal). -/
lemma weightStratum_index_unique (w : X → ℕ∞) {x : X} {α β : Ordinal.{u}}
    (hα : x ∈ weightStratum w α) (hβ : x ∈ weightStratum w β) : α = β := by
  apply le_antisymm
  · by_contra h
    exact hβ.2 (weightDerivative_antitone w (add_one_le_of_lt (lt_of_not_ge h)) hα.1)
  · by_contra h
    exact hα.2 (weightDerivative_antitone w (add_one_le_of_lt (lt_of_not_ge h)) hβ.1)

-- @node: pointOrder_eq_of_mem_stratum
/-- If [a point belongs to the stage-α stratum](hyp:hx), then
[its point order is α](goal). -/
lemma pointOrder_eq_of_mem_stratum (w : X → ℕ∞) {x : X} {α : Ordinal.{u}}
    (hx : x ∈ weightStratum w α) : pointOrder w x = α := by
  unfold pointOrder
  have hs : {β | x ∈ weightStratum w β} = {α} := by
    ext β
    exact ⟨fun h ↦ weightStratum_index_unique w h hx, fun h ↦ by simpa using h ▸ hx⟩
  rw [hs, csInf_singleton]

-- @node: pointOrder_pullback_le
/-- If [the map between the spaces is continuous](hyp:hf) and [the original weight has an
empty derivative at some ordinal stage](hyp:hex), then [a point's order for the pulled-back
weight is at most the order of its image for the original weight](goal). -/
lemma pointOrder_pullback_le (w : X → ℕ∞) (f : Z → X) (hf : Continuous f)
    (hex : ∃ α : Ordinal.{u}, weightDerivative w α = ∅) (z : Z) :
    pointOrder (w ∘ f) z ≤ pointOrder w (f z) := by
  obtain ⟨γ, hγ⟩ := hex
  obtain ⟨α, _, hxα⟩ := exists_stratum_of_notMem_derivative w γ (f z) (by simp [hγ])
  have hz : z ∉ weightDerivative (w ∘ f) (α + 1) :=
    fun h ↦ hxα.2 (weightDerivative_pullback_subset w f hf (α + 1) h)
  obtain ⟨β, hβ, hzβ⟩ := exists_stratum_of_notMem_derivative (w ∘ f) (α + 1) z hz
  rw [pointOrder_eq_of_mem_stratum _ hxα, pointOrder_eq_of_mem_stratum _ hzβ]
  exact Order.lt_succ_iff.mp hβ

-- @node: pointRank_pullback_le
/-- If [the map between the spaces is continuous](hyp:hf) and [the original weight has an
empty derivative at some ordinal stage](hyp:hex), then [a point's rank for the pulled-back
weight is at most the rank of its image for the original weight](goal). -/
lemma pointRank_pullback_le (w : X → ℕ∞) (f : Z → X) (hf : Continuous f)
    (hex : ∃ α : Ordinal.{u}, weightDerivative w α = ∅) (z : Z) :
    pointRank (w ∘ f) z ≤ pointRank w (f z) := by
  unfold pointRank omegaMul
  exact add_le_add_left (mul_le_mul_right (pointOrder_pullback_le w f hf hex z) _) _

-- @node: support_derivative_exhausts
/-- If [the original weight has an empty derivative at some ordinal stage](hyp:hex), then
[its restriction to the set of points with nonzero weight also has an empty derivative
at some ordinal stage](goal). -/
lemma support_derivative_exhausts (w : X → ℕ∞)
    (hex : ∃ α : Ordinal.{u}, weightDerivative w α = ∅) :
    ∃ α : Ordinal.{u}, weightDerivative (fun x : Function.support w ↦ w x.1) α = ∅ := by
  obtain ⟨α, hα⟩ := hex
  refine ⟨α, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro x hx
  have h := weightDerivative_pullback_subset w Subtype.val continuous_subtype_val α hx
  simp [hα] at h

-- @node: restriction_global_invariants_le
/-- If [the original weight has an empty derivative at some ordinal stage](hyp:hex), then
[restricting it to any subset cannot increase either the space's length or its rank](goal). -/
lemma restriction_global_invariants_le (w : X → ℕ∞) (Y : Set X)
    (hex : ∃ α : Ordinal.{u}, weightDerivative w α = ∅) :
    spaceLength (fun x : Y ↦ w x.1) ≤ spaceLength w ∧
      spaceRank (fun x : Y ↦ w x.1) ≤ spaceRank w := by
  let v : Function.support w → ℕ∞ := fun x ↦ w x.1
  let f : Function.support (fun x : Y ↦ w x.1) → Function.support w :=
    fun x ↦ ⟨x.1.1, x.2⟩
  have hf : Continuous f := by fun_prop
  have hvex : ∃ α : Ordinal.{u}, weightDerivative v α = ∅ :=
    support_derivative_exhausts w hex
  constructor
  · have hmem : weightDerivative v (spaceLength w) = ∅ := csInf_mem hvex
    apply csInf_le'
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h := weightDerivative_pullback_subset v f hf (spaceLength w) hx
    simp [hmem] at h
  · apply Ordinal.iSup_le
    intro x
    exact (pointRank_pullback_le v f hf hvex x).trans (Ordinal.le_iSup _ (f x))

end Papers.LiminaryCharacterization20261113
