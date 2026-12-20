module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishSubgroup
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelHierarchy
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Baire.Lemmas

/-!
# The literal first Solecki carrier and source-statement candidates

The carrier is the actual formula of manuscript lines985–995 and Solecki1999,p351.
No existence, Polishability, neighbourhood-basis or absorption assertion is assumed
by these definitions. The final proposition is only a typed candidate for the exact
published Lemma2.3 and its chosen-basis convergence Claim2, not an asserted axiom.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology
open scoped Pointwise

namespace Solecki

variable {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [PolishSpace G]

/-- Ambient closure of the literal image of an intrinsic set. -/
def ambientClosure (H : PolishSubgroup G) (V : Set H.subgroup) : Set G :=
  closure ((fun x : H.subgroup ↦ (x : G)) '' V)

/-- Membership in both an H-left translate and an H-right translate of every
intrinsic identity neighbourhood's ambient closure. -/
def firstCarrier (H : PolishSubgroup G) : Set G :=
  {g | ∀ V : Set H.subgroup, @IsOpen H.subgroup H.topology V → (1 : H.subgroup) ∈ V →
    ∃ a b : H.subgroup,
      (a : G)⁻¹ * g ∈ ambientClosure H V ∧ g * (b : G)⁻¹ ∈ ambientClosure H V}

/-- The inverse-translation formula is exactly the two translates in the source. -/
theorem mem_firstCarrier_iff (H : PolishSubgroup G) (g : G) :
    g ∈ firstCarrier H ↔
      ∀ V : Set H.subgroup, @IsOpen H.subgroup H.topology V → (1 : H.subgroup) ∈ V →
        ∃ a b : H.subgroup,
          g ∈ (fun x : G ↦ (a : G) * x) '' ambientClosure H V ∧
          g ∈ (fun x : G ↦ x * (b : G)) '' ambientClosure H V := by
  constructor
  · intro hg V hV h1
    obtain ⟨a, b, ha, hb⟩ := hg V hV h1
    exact ⟨a, b, ⟨(a : G)⁻¹ * g, ha, by simp⟩,
      ⟨g * (b : G)⁻¹, hb, by simp⟩⟩
  · intro hg V hV h1
    obtain ⟨a, b, ⟨x, hx, rfl⟩, ⟨y, hy, heq⟩⟩ := hg V hV h1
    refine ⟨a, b, by simpa using hx, ?_⟩
    rw [← heq]
    simpa using hy

/-- Containment of H follows directly from the literal carrier formula. -/
theorem subgroup_subset_firstCarrier (H : PolishSubgroup G) :
    (H.subgroup : Set G) ⊆ firstCarrier H := by
  intro g hg V _hV h1
  have hid : (1 : G) ∈ ambientClosure H V :=
    subset_closure ⟨(1 : H.subgroup), h1, rfl⟩
  exact ⟨⟨g, hg⟩, ⟨g, hg⟩, by simpa using hid, by simpa using hid⟩

/-- The first stage stays inside the ambient closure of H, without a density assumption. -/
theorem firstCarrier_subset_closure (H : PolishSubgroup G) :
    firstCarrier H ⊆ closure (H.subgroup : Set G) := by
  intro g hg
  obtain ⟨a, _b, ha, _hb⟩ :=
    hg Set.univ (@isOpen_univ H.subgroup H.topology) (Set.mem_univ _)
  have himage : (fun x : H.subgroup ↦ (x : G)) '' Set.univ = (H.subgroup : Set G) := by
    ext x
    simp
  have hleft : (a : G)⁻¹ * g ∈ H.subgroup.topologicalClosure := by
    change (a : G)⁻¹ * g ∈ (H.subgroup.topologicalClosure : Set G)
    rw [Subgroup.topologicalClosure_coe]
    simpa only [ambientClosure, himage] using ha
  have hproduct := H.subgroup.topologicalClosure.mul_mem
    (H.subgroup.le_topologicalClosure a.property) hleft
  rw [← Subgroup.topologicalClosure_coe]
  simpa only [mul_inv_cancel_left, SetLike.mem_coe] using hproduct

/-- An explicit intrinsic open symmetric cube-shrinking countable neighbourhood basis,
as chosen on printedp351 before Claim2. -/
def GoodBasis (H : PolishSubgroup G) (V : ℕ → Set H.subgroup) : Prop :=
  (@nhds H.subgroup H.topology 1).HasBasis (fun _ : ℕ ↦ True) V ∧
    (∀ n, @IsOpen H.subgroup H.topology (V n)) ∧
    (∀ n, (1 : H.subgroup) ∈ V n) ∧
    (∀ n, (V n)⁻¹ = V n) ∧
    ∀ n, V (n + 1) * V (n + 1) * V (n + 1) ⊆ V n

/-- The exact sequence convergence criterion of printedp352,Claim2, for its chosen basis. -/
def FirstSequentialStatement (H K : PolishSubgroup G) (V : ℕ → Set H.subgroup) : Prop :=
  ∀ (u : ℕ → K.subgroup) (g : K.subgroup),
    @Tendsto ℕ K.subgroup u atTop (@nhds K.subgroup K.topology g) ↔
      ∀ k, ∀ᶠ n in atTop,
        (g : G)⁻¹ * (u n : G) ∈ ambientClosure H (V k) ∧
          (u n : G) * (g : G)⁻¹ ∈ ambientClosure H (V k)

/-- Candidate only: Lemma2.3 on p351 together with the chosen-basis Claim2 on p352.
This proposition has no assertion attached. Its neighbourhood API must be derived locally. -/
def Solecki1999FirstStageStatement (H : PolishSubgroup G) : Prop :=
  ∃ K : PolishSubgroup G,
    (K.subgroup : Set G) = firstCarrier H ∧
    BorelHierarchy.IsPi G 3 (K.subgroup : Set G) ∧
    ∃ h : H.subgroup ≤ K.subgroup,
      @Dense K.subgroup K.topology (Set.range (PolishSubgroup.inclusion h)) ∧
      (∀ A : Set G, BorelHierarchy.IsPi G 3 A → (H.subgroup : Set G) ⊆ A →
        @IsMeagre K.subgroup K.topology {x : K.subgroup | (x : G) ∉ A}) ∧
      ∃ V : ℕ → Set H.subgroup, GoodBasis H V ∧ FirstSequentialStatement H K V

end Solecki

#check Solecki.firstCarrier
#check Solecki.mem_firstCarrier_iff
#check Solecki.subgroup_subset_firstCarrier
#check Solecki.firstCarrier_subset_closure
set_option pp.explicit true in
#print Solecki.Solecki1999FirstStageStatement
#print axioms Solecki.mem_firstCarrier_iff
#print axioms Solecki.subgroup_subset_firstCarrier
#print axioms Solecki.firstCarrier_subset_closure

end Papers.ComplexityPolishSubgroups20261115
