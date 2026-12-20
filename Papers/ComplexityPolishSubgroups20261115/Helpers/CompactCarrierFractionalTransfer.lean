module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CompactCarrierPointclassTransfer
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy FractionalOrdinal
open scoped Ordinal

namespace FractionalOrdinal

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

private theorem zero_or_omega_of_not_successor (a : Ordinal.{0})
    (h : ¬ ∃ b : Ordinal.{0}, a = b + 1) : a = 0 ∨ ω ≤ a := by
  refine (@Ordinal.limitRecOn
    (fun b : Ordinal.{0} ↦ (¬ ∃ c : Ordinal.{0}, b = c + 1) → b = 0 ∨ ω ≤ b)
    a ?_ ?_ ?_) h
  · exact fun _ ↦ Or.inl rfl
  · intro b _ hn
    exact (hn ⟨b, rfl⟩).elim
  · intro b hLim _ _
    exact Or.inr (Ordinal.omega0_le_of_isSuccLimit hLim)

/-- On a σ-compact carrier, every row of the cumulative table transfers for
a nonclosed set. Its first multiplicative row fails in both ambients. -/
theorem cumulative_image_of_isSigmaCompact_carrier {f : X → Y} (hf : Continuous f)
    (hi : Function.Injective f) {U A : Set X} (hU : IsSigmaCompact U) (hAU : A ⊆ U)
    (hNonclosed : ¬ IsClosed A) (ξ : FractionalOrdinal) :
    Cumulative Y ξ (f '' A) ↔ Cumulative X ξ A := by
  have hPre := hi.preimage_image A
  have hPi α (ha : (2 : Ordinal.{0}) < α) :
      IsPi Y α (f '' A) ↔ IsPi X α A :=
    ⟨fun h ↦ hPre ▸ h.preimage hf, fun h ↦ h.image_of_isSigmaCompact_carrier hf hi hU hAU ha⟩
  have hSigma α (ha : (1 : Ordinal.{0}) < α) :
      IsSigma Y α (f '' A) ↔ IsSigma X α A :=
    ⟨fun h ↦ hPre ▸ h.preimage hf, fun h ↦ h.image_of_isSigmaCompact_carrier hf hi hU hAU ha⟩
  have hDiff α (ha : (1 : Ordinal.{0}) < α) :
      IsDifferencePi Y α (f '' A) ↔ IsDifferencePi X α A :=
    ⟨fun h ↦ hPre ▸ h.preimage hf, fun h ↦ h.image_of_isSigmaCompact_carrier hf hi hU hAU ha⟩
  have hSuccPi (hSucc : HasSuccessorBase ξ) : (2 : Ordinal.{0}) < 1 + (base ξ).val + 1 := by
    obtain ⟨b, hb⟩ := hSucc
    have hOne : (1 : Ordinal.{0}) ≤ (base ξ).val := by
      rw [hb]
      exact le_add_self
    have hTwo : (2 : Ordinal.{0}) ≤ 1 + (base ξ).val := by
      simpa only [one_add_one_eq_two] using add_le_add_right hOne (1 : Ordinal.{0})
    exact hTwo.trans_lt (lt_add_one _)
  have hAboveOne : (1 : Ordinal.{0}) < 1 + (base ξ).val + 1 :=
    (show (1 : Ordinal.{0}) ≤ 1 + (base ξ).val from le_self_add).trans_lt (lt_add_one _)
  unfold Cumulative
  dsimp only
  split_ifs with _ hSucc hLower hHalf _
  · exact hPi _ (hSuccPi hSucc)
  · rcases zero_or_omega_of_not_successor _ hSucc with hZero | hLarge
    · rw [hZero, add_zero]
      constructor
      · intro h
        exact hPre ▸ h.preimage hf
      · intro h
        exact (hNonclosed ((isPi_one_iff X).mp h)).elim
    · have hAboveTwo : (2 : Ordinal.{0}) < 1 + (base ξ).val :=
        ((Ordinal.natCast_lt_omega0 2).trans_le hLarge).trans_le le_add_self
      exact hPi _ hAboveTwo
  · exact or_congr (hPi _ (hSuccPi (lower_base_is_successor ξ hLower))) (hSigma _ hAboveOne)
  · exact hDiff _ hAboveOne
  · exact hSigma _ hAboveOne
  · exact hDiff _ hAboveOne

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- The image of a nonclosed Borel set supported on a σ-compact carrier
has the same least fractional Borel index. -/
theorem borelIndex_image_of_isSigmaCompact_carrier {f : X → Y} (hf : Continuous f)
    (hi : Function.Injective f) {U A : Set X} (hU : IsSigmaCompact U) (hAU : A ⊆ U)
    (hNonclosed : ¬ IsClosed A) (hA : MeasurableSet A) :
    ∃ hImage : MeasurableSet (f '' A), borelIndex Y (f '' A) hImage = borelIndex X A hA := by
  have hC ξ := cumulative_image_of_isSigmaCompact_carrier hf hi hU hAU hNonclosed ξ
  have hForward := (hC _).mpr (cumulative_borelIndex X A hA)
  let hImage := cumulative_measurable Y _ _ hForward
  refine ⟨hImage, le_antisymm (borelIndex_le_of_cumulative Y (f '' A) hImage hForward) ?_⟩
  exact borelIndex_le_of_cumulative X A hA ((hC _).mp (cumulative_borelIndex Y _ hImage))

end FractionalOrdinal

section CompactRange

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]

/-- Take the actual closures of the images of the integral closed balls. -/
theorem exists_isSigmaCompact_superset_compactOperator_range (T : E →L[ℝ] X)
    (hCompact : IsCompactOperator T) :
    ∃ U : Set X, IsSigmaCompact U ∧ range T ⊆ U := by
  let K (n : ℕ) := closure (T '' Metric.closedBall (0 : E) (n : ℝ))
  refine ⟨⋃ n, K n, ⟨K, fun n ↦ hCompact.isCompact_closure_image_closedBall (n : ℝ), rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨n : ℕ, hn⟩ := exists_nat_ge ‖x‖
  exact mem_iUnion.mpr ⟨n, subset_closure
    ⟨x, by simpa only [Metric.mem_closedBall, dist_zero_right] using hn, rfl⟩⟩

variable [NormedSpace ℝ Y] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- Postcomposing the compact operator by a continuous linear injection
preserves the exact fractional index of its nonclosed range. -/
theorem borelIndex_comp_of_compactOperator (T : E →L[ℝ] X) (hCompact : IsCompactOperator T)
    (P : X →L[ℝ] Y) (hi : Function.Injective P) (hNonclosed : ¬ IsClosed (range T))
    (hBorel : MeasurableSet (range T)) :
    ∃ hImage : MeasurableSet (range (P.comp T)),
      borelIndex Y (range (P.comp T)) hImage = borelIndex X (range T) hBorel := by
  obtain ⟨U, hU, hSub⟩ := exists_isSigmaCompact_superset_compactOperator_range T hCompact
  rw [show range (P.comp T) = P '' range T from range_comp P T]
  exact borelIndex_image_of_isSigmaCompact_carrier P.continuous hi hU hSub hNonclosed hBorel

end CompactRange

end Papers.ComplexityPolishSubgroups20261115
