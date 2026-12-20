module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelHierarchy
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Clopen

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy

/-- Zero-dimensionality is the existence of a clopen basis. -/
def HasClopenBasis (X : Type*) [TopologicalSpace X] : Prop :=
  IsTopologicalBasis {U : Set X | IsClopen U}

/-- The additive hardness assertion in the zero-dimensional Wadge order. -/
def WadgeSigmaHard {X : Type} [TopologicalSpace X] (a : CountableOrdinal) (A : Set X) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] [PolishSpace Z], HasClopenBasis Z →
    ∀ B : Set Z, IsSigma Z a.val B → ∃ f : Z → X, Continuous f ∧ f ⁻¹' A = B

/-- The multiplicative hardness assertion in the zero-dimensional Wadge order. -/
def WadgePiHard {X : Type} [TopologicalSpace X] (a : CountableOrdinal) (A : Set X) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] [PolishSpace Z], HasClopenBasis Z →
    ∀ B : Set Z, IsPi Z a.val B → ∃ f : Z → X, Continuous f ∧ f ⁻¹' A = B

/-- The two Borel-set hardness equivalences of Kechris, *Classical Descriptive
Set Theory*, Theorem 22.10, p. 169. This is a conditional source interface at
universe zero. Both the source and target of reductions are zero-dimensional
Polish spaces. No instance of this proposition is asserted here. -/
def KechrisWadgeCompleteness : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X], HasClopenBasis X →
    ∀ (a : CountableOrdinal), 1 ≤ a.val →
      ∀ (A : Set X), @MeasurableSet X (borel X) A →
        (WadgeSigmaHard a A ↔ ¬ IsPi X a.val A) ∧
        (WadgePiHard a A ↔ ¬ IsSigma X a.val A)

theorem hasClopenBasis_discrete (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    HasClopenBasis X := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · exact fun _ h ↦ h.2
  · intro x U hx _
    exact ⟨{x}, isClopen_discrete _, mem_singleton x, singleton_subset_iff.mpr hx⟩

theorem hasClopenBasis_pi {ι : Type*} (X : ι → Type*) [∀ i, TopologicalSpace (X i)]
    (h : ∀ i, HasClopenBasis (X i)) : HasClopenBasis (∀ i, X i) := by
  classical
  apply isTopologicalBasis_of_isOpen_of_nhds
  · exact fun _ h ↦ h.2
  · intro x U hx hU
    obtain ⟨I, V, hV, hSub⟩ := isOpen_pi_iff.mp hU x hx
    choose W hW hWx hWV using fun i hi ↦ (h i).exists_subset_of_mem_open (hV i hi).2 (hV i hi).1
    let D (i : ι) := if hi : i ∈ I then W i hi else univ
    have hD (i : ι) (hi : i ∈ I) : IsClopen (D i) ∧ x i ∈ D i ∧ D i ⊆ V i := by
      simpa only [D, dif_pos hi] using ⟨hW i hi, hWx i hi, hWV i hi⟩
    refine ⟨(I : Set ι).pi D,
      ⟨isClosed_set_pi (fun i hi ↦ (hD i hi).1.1),
        isOpen_set_pi I.finite_toSet (fun i hi ↦ (hD i hi).1.2)⟩,
      fun i hi ↦ (hD i hi).2.1, ?_⟩
    exact fun z hz ↦ hSub (fun i hi ↦ (hD i hi).2.2 (hz i hi))

end Papers.ComplexityPolishSubgroups20261115
