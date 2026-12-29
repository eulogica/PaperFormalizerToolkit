module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.KatetovExtension

/-! The metric spaces underlying the universal valued groups of exponent zero and two are Urysohn
spaces; in particular Urysohn spaces exist. -/

public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u
open TopologicalSpace
open scoped ENNReal

/-- For a family of metric spaces, let the space at [a parameter](hyp:r) be complete and separable,
[of diameter at most one if the parameter is one](hyp:h1), and [have the one-point extension
property](hyp:hP). Then [it satisfies the specification of the Urysohn space](goal). -/
theorem HasPointExtension.urysohnSpecification (U : ℝ≥0∞ → Type u) [∀ r, MetricSpace (U r)]
    {r : ℝ≥0∞} [CompleteSpace (U r)] [SeparableSpace (U r)]
    (h1 : r = 1 → ∀ x y : U r, dist x y ≤ 1) (hP : HasPointExtension r (U r)) :
    UrysohnSpecification U r := by
  classical
  have hne := hP.nonempty
  refine ⟨hne, inferInstance, inferInstance, fun hr ↦ ⟨h1 hr, ?_⟩, fun X _ _ hX ↦
    exists_isometry_of_hasPointExtension hX hP, fun A B e ↦ ?_⟩
  · let x : U r := Classical.arbitrary _
    obtain ⟨y, hy⟩ := hP PUnit (fun _ ↦ x) (fun _ ↦ 1) (fun _ _ ↦ by simp) fun _ _ ↦ le_rfl
    exact ⟨y, x, hy PUnit.unit⟩
  · let S : Set (U r × U r) := Set.range fun a : A ↦ ((a : U r), (e a : U r))
    have hS : MetricGraph S := by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact (e.isometry.dist_eq a b).symm
    obtain ⟨E, hE⟩ := exists_isometryEquiv_extending h1 h1 hP hP hS (Set.finite_range _)
    exact ⟨E, fun a ↦ hE _ ⟨a, rfl⟩⟩

variable (U : ℝ≥0∞ → ℕ → Type u) [∀ r N, AddCommGroup (U r N)] (v : ∀ r N, AddGroupNorm (U r N))

/-- For [a family of Niemiec's universal valued groups](hyp:hChar), the metric spaces underlying
[the groups of exponent zero or two](hyp:hN) [satisfy the specification of the Urysohn
space](goal). This is Theorem 5.1 of Niemiec's paper. -/
theorem niemiecGroup_urysohnSpecification (hChar : niemiecCharacterization U v) {r : ℝ≥0∞}
    (hr : ValidDiameterParameter r) {N : ℕ} (hN : N = 0 ∨ N = 2) :
    UrysohnSpecification (fun s ↦ WithValue (U s N) (v s N)) r := by
  have hN' : ValidExponentParameter N := hN.imp id fun h ↦ h.ge
  have hU := niemiecCharacterization_specification U v hChar hr hN'
  have := hU.1.1
  have hX := (inValuedClass_iff _ r hN').mp hU.1.2
  have := hX.separable
  have hX1 (h : r = 1) (x y : WithValue (U r N) (v r N)) : dist x y ≤ 1 := by
    rw [dist_eq_norm]
    exact hX.bounded h _
  exact ((hU.hasFiniteExtension hN').hasPointExtension hN hX (hU.dense_torsion hN')
    hX1).urysohnSpecification (fun s ↦ WithValue (U s N) (v s N)) hX1

/-- [There is a family of metric spaces which satisfies the specification of the Urysohn
spaces](goal) of diameter one and of infinite diameter. -/
theorem exists_urysohnSpaces : ∃ (Ur : ℝ≥0∞ → Type u) (_ : ∀ r, MetricSpace (Ur r)),
    ∀ r, ValidDiameterParameter r → UrysohnSpecification Ur r := by
  obtain ⟨U, _, v, hChar⟩ := exists_niemiecFamily.{u}
  exact ⟨fun s ↦ WithValue (U s 0) (v s 0), fun _ ↦ inferInstance,
    fun r hr ↦ niemiecGroup_urysohnSpecification U v hChar hr (.inl rfl)⟩

end Papers.NiemiecUniversalGroups260925151v1
