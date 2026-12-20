module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelMonotonicity
public import Papers.ComplexityPolishSubgroups20261115.Foundations.FractionalOrdinal
public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishSubgroup
public import Papers.ComplexityPolishSubgroups20261115.Helpers.PolishCompleteLength

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.Hjorth2006

open TopologicalSpace BorelHierarchy SequenceGroups
open scoped Ordinal

universe u

section FixedHost

variable (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The multiplicative levels fail cofinally for actual Polish subgroups of the given host. -/
def CofinalNotPi : Prop :=
  ∀ a : CountableOrdinal, 1 ≤ a.val →
    ∃ H : PolishSubgroup G, ¬ IsPi G a.val (H.subgroup : Set G)

/-- For each ordinary Borel level, some actual Polish subgroup lies in neither class. -/
def UnboundedBorelRanks : Prop :=
  ∀ a : CountableOrdinal, 1 ≤ a.val →
    ∃ H : PolishSubgroup G,
      ¬ IsSigma G a.val (H.subgroup : Set G) ∧ ¬ IsPi G a.val (H.subgroup : Set G)

/-- Cofinal failure of the multiplicative bounds is equivalent to ordinary hierarchy
unboundedness. For the forward implication take a witness against the successor bound. -/
theorem cofinalNotPi_iff_unboundedBorelRanks : CofinalNotPi G ↔ UnboundedBorelRanks G := by
  constructor
  · intro h a ha
    let : PseudoMetricSpace G := pseudoMetrizableSpacePseudoMetric G
    have ha0 := zero_lt_one.trans_le ha
    have hNext : a.val < a.succ.val := by
      rw [CountableOrdinal.succ_val]
      exact lt_add_one a.val
    obtain ⟨H, hH⟩ := h a.succ (ha.trans hNext.le)
    refine ⟨H, ?_, fun hPi ↦ hH (hPi.mono ha0 hNext.le)⟩
    intro hSigma
    exact hH (CountableOrdinal.succ_val a ▸ hSigma.to_pi_succ ha0)
  · intro h a ha
    obtain ⟨H, _, hPi⟩ := h a ha
    exact ⟨H, hPi⟩

end FixedHost

/-- A metric inducing the given topology that is complete and invariant under both
left and right translations. -/
def CompatibleCompleteTwoSidedMetric (G : Type u) [CommGroup G] [t : TopologicalSpace G] : Prop :=
  ∃ m : MetricSpace G,
    m.toUniformSpace.toTopologicalSpace = t ∧
    @CompleteSpace G m.toUniformSpace ∧
    (∀ a x y : G, @dist G m.toDist (a * x) (a * y) = @dist G m.toDist x y) ∧
    (∀ a x y : G, @dist G m.toDist (x * a) (y * a) = @dist G m.toDist x y)

/-- The complete invariant metric used in the source proof exists for each host
from the stated abelian Polish group hypotheses. -/
theorem exists_compatibleCompleteTwoSidedMetric (G : Type u)
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] :
    CompatibleCompleteTwoSidedMetric G := by
  obtain ⟨L, m, hm, hLength, hComplete⟩ :=
    exists_compatibleCompleteGroupNorm_of_polishCommGroup G
  have hLeft (a x y : G) : @dist G m.toDist (a * x) (a * y) = @dist G m.toDist x y := by
    simp only [hLength, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  exact ⟨m, hm, hComplete, hLeft, fun a x y ↦
    by simpa only [mul_comm x a, mul_comm y a] using hLeft a x y⟩

/-- Hjorth, *Subgroups of abelian Polish groups* (2006), printed p. 297,
expressed as cofinal failure of multiplicative bounds. This definition is the
proposition used by the local adapter. -/
def PublishedStatement : Prop :=
  ∀ (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G],
    ¬ Countable G → CofinalNotPi G

/-- The same source result in its setting with the metric fixed as part of the setup. -/
def MetricForm : Prop :=
  ∀ (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G],
    ¬ Countable G → CompatibleCompleteTwoSidedMetric G → CofinalNotPi G

theorem publishedStatement_iff_metricForm : PublishedStatement.{u} ↔ MetricForm.{u} := by
  constructor
  · intro h G _ _ _ _ hUncountable _
    exact h G hUncountable
  · intro h G _ _ _ _ hUncountable
    exact h G hUncountable (exists_compatibleCompleteTwoSidedMetric G)

/-- The manuscript's assertion follows from the stated source proposition as an
explicit premise, with the actual subgroup carrier and both ordinary Borel classes. -/
theorem unboundedBorelRanks_of_publishedStatement (hSource : PublishedStatement.{u})
    (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    (hUncountable : ¬ Countable G) : UnboundedBorelRanks G :=
  (cofinalNotPi_iff_unboundedBorelRanks G).mp (hSource G hUncountable)

end Papers.ComplexityPolishSubgroups20261115.Hjorth2006
