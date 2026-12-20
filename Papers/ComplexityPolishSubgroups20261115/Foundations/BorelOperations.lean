module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelHierarchy

/-!
# Basic pointclass operations on the actual Borel hierarchy

The classes are closed under continuous preimages by induction on their genuine constructors.
The equality of first-difference classes D(Pi)=D(Sigma) is an actual complement calculation.
No classification, exactness or hierarchy monotonicity is assumed.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BorelHierarchy

open Set

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The ambiguous Borel class means membership in both additive and multiplicative classes. -/
def IsDelta (α : Ordinal.{0}) (A : Set X) : Prop := IsSigma X α A ∧ IsPi X α A

/-- The first difference of additive-class sets is one actual set difference. -/
def IsDifferenceSigma (α : Ordinal.{0}) (A : Set X) : Prop :=
  ∃ B C : Set X, IsSigma X α B ∧ IsSigma X α C ∧ A = B \ C

/-- Actual additive classes pull back along continuous functions. -/
theorem IsSigma.preimage {α : Ordinal.{0}} {A : Set Y} (hA : IsSigma Y α A)
    {f : X → Y} (hf : Continuous f) : IsSigma X α (f ⁻¹' A) := by
  induction hA with
  | openSet hA => exact IsSigma.openSet (hA.preimage hf)
  | lowerUnion β A hβ hA ih =>
    rw [preimage_iUnion]
    exact IsSigma.lowerUnion β (fun n ↦ f ⁻¹' A n) hβ
      (fun n ↦ by simpa only [preimage_compl] using ih n)

theorem IsPi.preimage {α : Ordinal.{0}} {A : Set Y} (hA : IsPi Y α A)
    {f : X → Y} (hf : Continuous f) : IsPi X α (f ⁻¹' A) := by
  simpa only [IsPi, preimage_compl] using (IsSigma.preimage hA hf)

theorem IsDelta.preimage {α : Ordinal.{0}} {A : Set Y} (hA : IsDelta α A)
    {f : X → Y} (hf : Continuous f) : IsDelta α (f ⁻¹' A) :=
  ⟨hA.1.preimage hf, hA.2.preimage hf⟩

theorem IsDifferencePi.preimage {α : Ordinal.{0}} {A : Set Y}
    (hA : IsDifferencePi Y α A) {f : X → Y} (hf : Continuous f) :
    IsDifferencePi X α (f ⁻¹' A) := by
  obtain ⟨B, C, hB, hC, rfl⟩ := hA
  exact ⟨f ⁻¹' B, f ⁻¹' C, hB.preimage hf, hC.preimage hf, preimage_sdiff f B C⟩

/-- D(Pi)=D(Sigma), by B\C=Cᶜ\Bᶜ and the actual dual-class definition. -/
theorem isDifferencePi_iff_isDifferenceSigma {α : Ordinal.{0}} {A : Set X} :
    IsDifferencePi X α A ↔ IsDifferenceSigma α A := by
  constructor
  · rintro ⟨B, C, hB, hC, rfl⟩
    refine ⟨Cᶜ, Bᶜ, hC, hB, ?_⟩
    ext x
    simp only [mem_sdiff, mem_compl_iff, not_not]
    exact and_comm
  · rintro ⟨B, C, hB, hC, rfl⟩
    refine ⟨Cᶜ, Bᶜ, ?_, ?_, ?_⟩
    · simpa only [IsPi, compl_compl] using hC
    · simpa only [IsPi, compl_compl] using hB
    · ext x
      simp only [mem_sdiff, mem_compl_iff, not_not]
      exact and_comm

theorem IsDifferenceSigma.preimage {α : Ordinal.{0}} {A : Set Y}
    (hA : IsDifferenceSigma α A) {f : X → Y} (hf : Continuous f) :
    IsDifferenceSigma α (f ⁻¹' A) :=
  isDifferencePi_iff_isDifferenceSigma.mp
    ((isDifferencePi_iff_isDifferenceSigma.mpr hA).preimage hf)

#print axioms IsSigma.preimage
#print axioms IsPi.preimage
#print axioms IsDifferencePi.preimage
#print axioms isDifferencePi_iff_isDifferenceSigma

end Papers.ComplexityPolishSubgroups20261115.BorelHierarchy
