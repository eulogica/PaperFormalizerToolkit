module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalMetricDensity
public import Papers.DixmierSpectra260926319v2.Certificate.InternalFiniteSequenceIndexing
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Interpreting represented metric density in an ambient pseudometric space

The index type is the subtype of members of the model's omega. The carrier
decode and the strict-distance correspondence are supplied. Positive
decoded radii arbitrarily close to zero suffice to test density.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (InternalRelation)

private theorem exists_internalMetricSequenceValue (M : MembershipModel)
    {omega carrier sequence : M.Carrier}
    (hSequence : IsInternalSequenceIn M omega carrier sequence)
    (i : {i : M.Carrier // M.mem i omega}) :
    ∃ y : {y : M.Carrier // M.mem y carrier}, InternalFunctionValue M sequence i.val y.val := by
  obtain ⟨y, p, hp, hPair⟩ := hSequence.1.2.1 i.val i.property
  have hy : InternalFunctionValue M sequence i.val y := ⟨p, hp, hPair⟩
  exact ⟨⟨y, hSequence.2 i.val y hy⟩, hy⟩

/-- Decode the unique represented value at each member of internal omega. -/
@[no_expose] noncomputable def decodeInternalMetricSequence (M : MembershipModel)
    {X : Type*} {omega carrier sequence : M.Carrier}
    (decode : {y : M.Carrier // M.mem y carrier} ≃ X)
    (hSequence : IsInternalSequenceIn M omega carrier sequence) :
    {i : M.Carrier // M.mem i omega} → X :=
  fun i => decode (Classical.choose (exists_internalMetricSequenceValue M hSequence i))

/-- The decoded sequence has exactly the values specified by the represented graph. -/
theorem decodeInternalMetricSequence_eq_iff (M : MembershipModel)
    {X : Type*} {omega carrier sequence : M.Carrier}
    (decode : {y : M.Carrier // M.mem y carrier} ≃ X)
    (hSequence : IsInternalSequenceIn M omega carrier sequence)
    (i : {i : M.Carrier // M.mem i omega}) (y : {y : M.Carrier // M.mem y carrier}) :
    decodeInternalMetricSequence M decode hSequence i = decode y ↔
      InternalFunctionValue M sequence i.val y.val := by
  let witness := exists_internalMetricSequenceValue M hSequence i
  change decode (Classical.choose witness) = decode y ↔
    InternalFunctionValue M sequence i.val y.val
  have hValue := Classical.choose_spec witness
  constructor
  · intro h
    exact (congrArg Subtype.val (decode.injective h)) ▸ hValue
  · intro hy
    exact congrArg (fun z => decode z)
      (Subtype.ext (graphValue_unique M hSequence.1 hValue hy))

/-- A function with the exact represented lookup is dense precisely when the
represented density condition holds. -/
theorem denseRange_iff_internalMetricDenseSequence (M : MembershipModel)
    {X : Type*} [PseudoMetricSpace X]
    {omega carrier distance strictLess radii sequence : M.Carrier}
    (decode : {y : M.Carrier // M.mem y carrier} ≃ X)
    (decodeRadius : {r : M.Carrier // M.mem r radii} → ℝ)
    (hPositive : ∀ r, 0 < decodeRadius r)
    (hCofinal : ∀ ε : ℝ, 0 < ε → ∃ r, decodeRadius r < ε)
    (hDistance : ∀ (y x : {a : M.Carrier // M.mem a carrier})
        (r : {r : M.Carrier // M.mem r radii}),
      (∃ d : M.Carrier, InternalBinaryOperationValue M distance y.val x.val d ∧
        InternalRelation M strictLess d r.val) ↔ dist (decode y) (decode x) < decodeRadius r)
    (hSequence : IsInternalSequenceIn M omega carrier sequence)
    (f : {i : M.Carrier // M.mem i omega} → X)
    (hLookup : ∀ i y, f i = decode y ↔ InternalFunctionValue M sequence i.val y.val) :
    DenseRange f ↔ IsInternalMetricDenseSequence M omega carrier distance strictLess radii sequence := by
  rw [Metric.denseRange_iff]
  constructor
  · intro hDense
    refine ⟨hSequence, ?_⟩
    intro x hx r hr
    let center : {a : M.Carrier // M.mem a carrier} := ⟨x, hx⟩
    let radius : {r : M.Carrier // M.mem r radii} := ⟨r, hr⟩
    obtain ⟨i, hi⟩ := hDense (decode center) (decodeRadius radius) (hPositive radius)
    let point := decode.symm (f i)
    have hPoint : f i = decode point := (decode.apply_symm_apply (f i)).symm
    have hValue := (hLookup i point).mp hPoint
    have hClose : dist (decode point) (decode center) < decodeRadius radius := by
      calc
        dist (decode point) (decode center) = dist (decode center) (f i) := by
          rw [← hPoint]
          exact dist_comm _ _
        _ < decodeRadius radius := hi
    obtain ⟨d, hd, hLess⟩ := (hDistance point center radius).mpr hClose
    exact ⟨i.val, i.property, point.val, hValue, d, hd, hLess⟩
  · rintro ⟨_, hDense⟩
    intro x ε hε
    let center := decode.symm x
    obtain ⟨r, hRadius⟩ := hCofinal ε hε
    obtain ⟨k, hk, y, hy, d, hd, hLess⟩ :=
      hDense center.val center.property r.val r.property
    let i : {i : M.Carrier // M.mem i omega} := ⟨k, hk⟩
    let point : {a : M.Carrier // M.mem a carrier} := ⟨y, hSequence.2 k y hy⟩
    have hPoint := (hLookup i point).mpr hy
    have hCenter : decode center = x := decode.apply_symm_apply x
    have hClose := (hDistance point center r).mp ⟨d, hd, hLess⟩
    refine ⟨i, ?_⟩
    calc
      dist x (f i) = dist (f i) x := dist_comm _ _
      _ = dist (decode point) (decode center) := by rw [hPoint, hCenter]
      _ < decodeRadius r := hClose
      _ < ε := hRadius

/-- The canonical decoded sequence has dense range exactly when its represented
graph satisfies the internal density formula's semantic predicate. -/
theorem denseRange_decodeInternalMetricSequence_iff (M : MembershipModel)
    {X : Type*} [PseudoMetricSpace X]
    {omega carrier distance strictLess radii sequence : M.Carrier}
    (decode : {y : M.Carrier // M.mem y carrier} ≃ X)
    (decodeRadius : {r : M.Carrier // M.mem r radii} → ℝ)
    (hPositive : ∀ r, 0 < decodeRadius r)
    (hCofinal : ∀ ε : ℝ, 0 < ε → ∃ r, decodeRadius r < ε)
    (hDistance : ∀ (y x : {a : M.Carrier // M.mem a carrier})
        (r : {r : M.Carrier // M.mem r radii}),
      (∃ d : M.Carrier, InternalBinaryOperationValue M distance y.val x.val d ∧
        InternalRelation M strictLess d r.val) ↔ dist (decode y) (decode x) < decodeRadius r)
    (hSequence : IsInternalSequenceIn M omega carrier sequence) :
    DenseRange (decodeInternalMetricSequence M decode hSequence) ↔
      IsInternalMetricDenseSequence M omega carrier distance strictLess radii sequence :=
  denseRange_iff_internalMetricDenseSequence M decode decodeRadius hPositive hCofinal hDistance
    hSequence (decodeInternalMetricSequence M decode hSequence)
    (decodeInternalMetricSequence_eq_iff M decode hSequence)

end Papers.DixmierSpectra260926319v2.Certificate
