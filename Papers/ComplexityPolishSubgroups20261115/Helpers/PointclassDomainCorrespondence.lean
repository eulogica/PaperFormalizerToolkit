module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelRelativeExtension
public import Papers.ComplexityPolishSubgroups20261115.Foundations.GenericPotentialPointclass

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set

universe u

namespace PolishPointclass

/-- A pointclass is self-dual if its complement class agrees on every Polish space. -/
def SelfDualOnPolish (Γ : PolishPointclass.{u}) : Prop :=
  ∀ (X : Type u) (t : TopologicalSpace X), @PolishSpace X t →
    ∀ A : Set X, Γ.Holds X t A ↔ Γ.dual.Holds X t A

theorem selfDualOnPolish_of_selfDual {Γ : PolishPointclass.{u}} (h : Γ.SelfDual) :
    Γ.SelfDualOnPolish := by
  intro X t _ A
  exact Iff.of_eq (congrArg (fun Δ : PolishPointclass.{u} ↦ Δ.Holds X t A) h)

/-- Exact complexity in the manuscript's sense, evaluated on a Polish space. -/
def ExactOnPolish (Γ : PolishPointclass.{u}) (X : Type u) [TopologicalSpace X]
    [PolishSpace X] (A : Set X) : Prop :=
  ¬ Γ.SelfDualOnPolish ∧ Γ.Holds X inferInstance A ∧ ¬ Γ.dual.Holds X inferInstance A

theorem exactOnPolish_iff_exact (Γ : PolishPointclass.{u}) (X : Type u) [TopologicalSpace X]
    [PolishSpace X] (A : Set X) : Γ.ExactOnPolish X A ↔ Γ.Exact X A := by
  constructor
  · rintro ⟨hΓ, hA, hNotDual⟩
    exact ⟨fun h ↦ hΓ (selfDualOnPolish_of_selfDual h), hA, hNotDual⟩
  · rintro ⟨_, hA, hNotDual⟩
    exact ⟨fun h ↦ hNotDual ((h X inferInstance inferInstance A).mp hA), hA, hNotDual⟩

private theorem indiscreteBool_not_polish : ¬ @PolishSpace (ULift.{u} Bool) ⊤ := by
  let T := ULift.{u} Bool
  let : TopologicalSpace T := ⊤
  intro h
  let : PolishSpace T := h
  have hOpen : IsOpen ({ULift.up true} : Set T)ᶜ := isClosed_singleton.isOpen_compl
  rcases (TopologicalSpace.isOpen_top_iff _).mp hOpen with hEmpty | hUniv
  · have hFalse : (ULift.up false : T) ∈ ({ULift.up true} : Set T)ᶜ := by simp [T]
    rw [hEmpty] at hFalse
    exact hFalse
  · have hTrue : (ULift.up true : T) ∈ ({ULift.up true} : Set T)ᶜ := by rw [hUniv]; trivial
    simp at hTrue

/-- Arbitrary values at non-Polish topologies can change literal record equality. -/
theorem exists_selfDualOnPolish_not_selfDual :
    ∃ Γ : PolishPointclass.{u}, Γ.SelfDualOnPolish ∧ ¬ Γ.SelfDual := by
  let Γ : PolishPointclass.{u} := {
    Holds := fun X t A ↦ ¬ @PolishSpace X t ∧ A = ∅
    borel_of_holds := by
      intro X t h A hA
      exact (hA.1 h).elim
    preimage := by
      intro X Y tX tY hX hY f hf A hA
      exact (hA.1 hY).elim }
  refine ⟨Γ, ?_, ?_⟩
  · intro X t h A
    exact ⟨fun hA ↦ (hA.1 h).elim, fun hA ↦ (hA.1 h).elim⟩
  · intro h
    let T := ULift.{u} Bool
    have hA : Γ.Holds T ⊤ ∅ := ⟨indiscreteBool_not_polish, rfl⟩
    have hd : Γ.dual.Holds T ⊤ ∅ := by rw [← h]; exact hA
    have he : (∅ : Set T)ᶜ = ∅ := hd.2
    have hTrue : (ULift.up true : T) ∈ (∅ : Set T)ᶜ := by simp
    rw [he] at hTrue
    exact hTrue

end PolishPointclass

namespace BorelHierarchy

/-- The ambient traces of a pointclass on a given subset, represented as sets of the subtype. -/
def AmbientTrace {X : Type u} (P : Set X → Prop) (S : Set X) (C : Set S) : Prop :=
  ∃ A : Set X, P A ∧ Subtype.val ⁻¹' A = C

variable {X : Type u} [TopologicalSpace X] {S : Set X} {C : Set S} {a : Ordinal.{0}}

theorem ambientTrace_sigma_iff : AmbientTrace (IsSigma X a) S C ↔ IsSigma S a C := by
  refine ⟨?_, IsSigma.exists_ambient⟩
  rintro ⟨A, hA, rfl⟩
  exact hA.preimage continuous_subtype_val

theorem ambientTrace_pi_iff : AmbientTrace (IsPi X a) S C ↔ IsPi S a C := by
  refine ⟨?_, IsPi.exists_ambient⟩
  rintro ⟨A, hA, rfl⟩
  exact hA.preimage continuous_subtype_val

theorem ambientTrace_differencePi_iff :
    AmbientTrace (IsDifferencePi X a) S C ↔ IsDifferencePi S a C := by
  refine ⟨?_, IsDifferencePi.exists_ambient⟩
  rintro ⟨A, hA, rfl⟩
  exact hA.preimage continuous_subtype_val

end BorelHierarchy

#print axioms PolishPointclass.selfDualOnPolish_of_selfDual
#print axioms PolishPointclass.exactOnPolish_iff_exact
#print axioms PolishPointclass.exists_selfDualOnPolish_not_selfDual
#print axioms BorelHierarchy.ambientTrace_sigma_iff
#print axioms BorelHierarchy.ambientTrace_pi_iff
#print axioms BorelHierarchy.ambientTrace_differencePi_iff

end Papers.ComplexityPolishSubgroups20261115
