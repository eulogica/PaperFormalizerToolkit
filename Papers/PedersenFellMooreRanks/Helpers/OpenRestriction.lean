module
public import Papers.PedersenFellMooreRanks.Helpers.Derivatives

/-!
# Restriction to open subspaces
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open Set Ordinal
-- @env: S1
variable {X : Type u} [TopologicalSpace X]
namespace Assumptions
-- @node: ass:open-restriction-open-subset
/-- For [a subset U of the topological space](hyp:U), the
[open-subspace assumption](goal) means that U is open. -/
def open_restriction_open_subset (U : Set X) : Prop := IsOpen U -- @realizes U(open subspace)
end Assumptions

-- @node: weight_inequality_subtype
/-- If [the sum of the weights over all limits of any sequence is at most the lower limit
of its weights](hyp:hw), then [the same inequality holds after restricting the weight
to any subset with its induced topology](goal). -/
lemma weight_inequality_subtype (w : X → ℕ∞)
    (hw : Assumptions.weight_inequality X w) (U : Set X) :
    Assumptions.weight_inequality U (fun x ↦ w x.1) := by
  classical
  intro z
  let e : sequenceLimits U z ↪ sequenceLimits X (fun n ↦ (z n).1) :=
    ⟨fun x ↦ ⟨x.1.1, continuous_subtype_val.continuousAt.tendsto.comp x.2⟩,
      fun x y h ↦ by
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun z : sequenceLimits X (fun n ↦ (z n).1) ↦ z.1) h⟩
  apply le_trans ?_ (hw (fun n ↦ (z n).1))
  apply iSup_le
  intro E
  calc
    ∑ x ∈ E, w x.1.1 = ∑ x ∈ E.map e, w x.1 := by
      rw [Finset.sum_map]
      rfl
    _ ≤ finiteSubsum X w (sequenceLimits X (fun n ↦ (z n).1)) := by
      unfold finiteSubsum
      exact le_iSup (fun E : Finset (sequenceLimits X (fun n ↦ (z n).1)) ↦
        ∑ x ∈ E, w x.1) (E.map e)

-- @node: fellSpace_open
/-- If [the ambient space is T0, second countable, locally compact, and every closed
subspace is Baire](hyp:F), and [U is open](hyp:hU), then
[U has all four of these properties with its induced topology](goal). -/
lemma fellSpace_open (F : FellSpace X) (U : Set X) (hU : IsOpen U) : FellSpace U := by
  have : T0Space X := F.t0
  have : SecondCountableTopology X := F.secondCountable
  have : LocallyCompactSpace X := F.locallyCompact
  refine ⟨(inferInstance : T0Space U), (inferInstance : SecondCountableTopology U),
    hU.locallyCompactSpace, ?_⟩
  intro C hC
  obtain ⟨D, hD, hCD⟩ := isClosed_induced_iff.mp hC
  have : BaireSpace D := F.hereditarilyBaire D hD
  let f : C → D := fun x ↦ ⟨x.1.1, by
    have hx : x.1 ∈ Subtype.val ⁻¹' D := by rw [hCD]; exact x.2
    exact hx⟩
  have hf : Topology.IsEmbedding f :=
    (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal).codRestrict D _
  have hr : range f = Subtype.val ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.1.2
    · intro hx
      refine ⟨⟨⟨x.1, hx⟩, ?_⟩, Subtype.ext rfl⟩
      rw [← hCD]
      exact x.2
  exact (show Topology.IsOpenEmbedding f from
    ⟨hf, hr ▸ hU.preimage continuous_subtype_val⟩).baireSpace

-- @node: preliminary_open
/-- If [the ambient space is a Fell space carrying a strictly positive natural-valued
weight satisfying the sequence weight inequality](hyp:hX), and [U is open](hyp:hU),
then [U is a Fell space with the same properties for the restricted weight](goal). -/
lemma preliminary_open (w : X → ℕ) (hX : PreliminarySpace X w) (U : Set X)
    (hU : IsOpen U) : PreliminarySpace U (fun x ↦ w x.1) := by
  obtain ⟨F, hw, hpos⟩ := hX.qualification
  let FU := fellSpace_open F U hU
  exact ⟨⟨FU, ⟨weight_inequality_subtype _ hw.inequality U⟩, fun x ↦ hpos x.1⟩⟩

-- @node: localConstancyLocus_preimage_open
/-- If [U is open](hyp:hU), then [the points where the restricted weight is locally
constant on the part of Y in U are exactly the points of U where the original weight
is locally constant on Y](goal). -/
lemma localConstancyLocus_preimage_open (w : X → ℕ) {U : Set X} (hU : IsOpen U)
    (Y : Set X) :
    localConstancyLocus (fun x : U ↦ w x.1) (Subtype.val ⁻¹' Y) =
      Subtype.val ⁻¹' localConstancyLocus w Y := by
  ext x
  constructor
  · rintro ⟨hx, V, hV, hxV, hconst⟩
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
    refine ⟨hx, W ∩ U, hW.inter hU, ⟨hxV, x.2⟩, ?_⟩
    rintro y ⟨⟨hyW, hyU⟩, hyY⟩
    exact hconst ⟨y, hyU⟩ ⟨hyW, hyY⟩
  · rintro ⟨hx, W, hW, hxW, hconst⟩
    exact ⟨hx, Subtype.val ⁻¹' W, hW.preimage continuous_subtype_val, hxW,
      fun y hy ↦ hconst y.1 hy⟩

-- @node: weightDerivative_preimage_open
/-- If [U is open](hyp:hU), then [at any ordinal stage the derivative of the restricted
weight consists exactly of the points of U in the derivative of the original weight
at that stage](goal). -/
lemma weightDerivative_preimage_open (w : X → ℕ) {U : Set X} (hU : IsOpen U)
    (α : Ordinal.{u}) :
    weightDerivative (fun x : U ↦ w x.1) α = Subtype.val ⁻¹' weightDerivative w α := by
  unfold weightDerivative
  induction α using Ordinal.limitRecOn with
  | zero => simp only [OrdinalApprox.gfpApprox_zero, preimage_univ]
  | add_one β ih =>
    rw [OrdinalApprox.gfpApprox_add_one _ (subset_univ _) β,
      OrdinalApprox.gfpApprox_add_one _ (subset_univ _) β, ih]
    change _ \ localConstancyLocus (fun x : U ↦ w x.1) _ = Subtype.val ⁻¹' (_ \ _)
    rw [localConstancyLocus_preimage_open w hU, preimage_sdiff]
  | limit β hβ ih =>
    rw [OrdinalApprox.gfpApprox_of_isSuccLimit (weightRemoval (fun x : U ↦ w x.1)) hβ,
      OrdinalApprox.gfpApprox_of_isSuccLimit (weightRemoval w) hβ]
    simp only [iInf_eq_iInter, preimage_iInter]
    exact iInter_congr fun i ↦ ih i.1 i.2

-- @node: lem:open-restriction
/-- If [U is an open subset](hyp:hU), then [at every ordinal stage the weight derivative
and stratum computed within U equal the intersections of U with their ambient
counterparts, and every point of U has the same order and rank for the restricted
weight as for the ambient weight](goal). -/
lemma openRestriction (w : X → ℕ) (U : Set X)
    (hU : Assumptions.open_restriction_open_subset U) :
    (∀ α : Ordinal.{u},
      Subtype.val '' weightDerivative (fun x : U ↦ w x.1) α = U ∩ weightDerivative w α ∧
      Subtype.val '' weightStratum (fun x : U ↦ w x.1) α = U ∩ weightStratum w α) ∧
    (∀ x : U, pointOrder w x.1 = pointOrder (fun y : U ↦ w y.1) x ∧
      pointRank w x.1 = pointRank (fun y : U ↦ w y.1) x) := by
  have hder := weightDerivative_preimage_open w hU
  have hstr (α : Ordinal.{u}) :
      weightStratum (fun x : U ↦ w x.1) α = Subtype.val ⁻¹' weightStratum w α := by
    simp only [weightStratum, hder, preimage_sdiff]
  constructor
  · intro α
    simp only [hder, hstr, Subtype.image_preimage_coe, and_self]
  · intro x
    have ho : pointOrder w x.1 = pointOrder (fun y : U ↦ w y.1) x := by
      unfold pointOrder
      simp only [hstr, mem_preimage]
    exact ⟨ho, by simp only [pointRank, ho]⟩


end Papers.PedersenFellMooreRanks
