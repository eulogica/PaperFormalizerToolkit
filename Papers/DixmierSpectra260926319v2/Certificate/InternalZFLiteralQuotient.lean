module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFSurjectionFibers
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFGraphOfRealizedFunction

/-!
# The literal set of fibers in the countable-cover obstruction

The first uncountable ordinal maps bijectively to the represented fibers
of an ordinal-code surjection. An injection of that quotient into the
real codes would compose to the injection excluded by Specker's theorem.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)

/-- The represented fiber quotient is in represented bijection with the given range. -/
theorem zfModel_internalSurjectionFiberBijection (M : MembershipModel) (hZF : SatisfiesZF M)
    {domain range graph : M.Carrier} (hGraph : IsInternalSurjection M domain range graph) :
    ∃ quotient bijection,
      (∀ fiber, M.mem fiber quotient ↔
        ∃ output, M.mem output range ∧ IsInternalRelationFiber M domain graph output fiber) ∧
      IsInternalBijection M range quotient bijection := by
  obtain ⟨quotient, hQuotient, _, hLabel⟩ := zfModel_internalSurjectionFiberQuotient M hZF hGraph
  let formula : MembershipLanguage.Formula (Fin 4) := internalRelationFiberFormula 0 1 2 3
  let params : Fin 2 → M.Carrier := ![domain, graph]
  obtain ⟨bijection, hBijection, hLookup⟩ := zfModel_graphOfRealizedFunction M hZF range formula params
    (IsInternalRelationFiber M domain graph)
    (fun output fiber => internalRelationFiberFormula_realizes M
      (Fin.snoc (Fin.snoc params output) fiber) 0 1 2 3)
    (fun output _ => zfModel_internalFunctionFiber_existsUnique M hZF domain graph output)
  refine ⟨quotient, bijection, hQuotient, ⟨⟨hBijection, ?_, ?_⟩, ?_⟩⟩
  · intro output fiber hValue
    obtain ⟨hOutput, hFiber⟩ := (hLookup output fiber).mp hValue
    exact (hQuotient fiber).mpr ⟨output, hOutput, hFiber⟩
  · intro y z fiber hy hz
    obtain ⟨hyRange, hyFiber⟩ := (hLookup y fiber).mp hy
    exact hLabel y z fiber hyRange hyFiber ((hLookup z fiber).mp hz).2
  · intro fiber hFiber
    obtain ⟨output, hOutput, hCode⟩ := (hQuotient fiber).mp hFiber
    exact ⟨output, (hLookup output fiber).mpr ⟨hOutput, hCode⟩⟩

/-- The literal represented quotient by an ordinal-code surjection cannot inject into the reals. -/
theorem internalLiteralQuotientObstruction_of_countableCover
    (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega omegaOne reals sequence realOrdinalCode : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hOmegaOne : IsInternalOmegaOne M omega omegaOne)
    (hReals : M.IsPowerSet omega reals)
    (hCover : IsInternalCountableCover M omega reals sequence)
    (hCode : IsInternalSurjection M reals omegaOne realOrdinalCode) :
    ∃ quotient,
      (∀ fiber, M.mem fiber quotient ↔
        ∃ output, M.mem output omegaOne ∧ IsInternalRelationFiber M reals realOrdinalCode output fiber) ∧
      ¬ ∃ injection, IsInternalInjection M quotient reals injection := by
  obtain ⟨quotient, bijection, hQuotient, hBijection⟩ := zfModel_internalSurjectionFiberBijection M hZF hCode
  refine ⟨quotient, hQuotient, ?_⟩
  rintro ⟨injection, hInjection⟩
  exact (halbeisen2012_proposition_4_12_specker M hZF hOmega hOmegaOne hReals hCover)
    (zfModel_internalInjection_comp M hZF (left := bijection) (right := injection) hBijection.1 hInjection)

/-- The first two assertions of the countable-cover obstruction.
Theorem 4.11 supplies the ordinal-code surjection. Proposition 4.12 gives
noninjection, and the fiber quotient is constructed by the represented ZF schemes. -/
theorem internalCountableCoverLiteralQuotientObstruction
    (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega omegaOne reals sequence : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hOmegaOne : IsInternalOmegaOne M omega omegaOne)
    (hReals : M.IsPowerSet omega reals)
    (hCover : IsInternalCountableCover M omega reals sequence) :
    (¬ ∃ injection, IsInternalInjection M omegaOne reals injection) ∧
    ∃ realOrdinalCode quotient,
      IsInternalSurjection M reals omegaOne realOrdinalCode ∧
      (∀ fiber, M.mem fiber quotient ↔
        ∃ output, M.mem output omegaOne ∧ IsInternalRelationFiber M reals realOrdinalCode output fiber) ∧
      ¬ ∃ injection, IsInternalInjection M quotient reals injection := by
  obtain ⟨realOrdinalCode, hCode⟩ :=
    halbeisen2012_theorem_4_11_reals_surject_omegaOne M hZF hOmega hOmegaOne hReals
  obtain ⟨quotient, hQuotient, hNoInjection⟩ :=
    internalLiteralQuotientObstruction_of_countableCover M hZF hOmega hOmegaOne hReals hCover hCode
  exact ⟨halbeisen2012_proposition_4_12_specker M hZF hOmega hOmegaOne hReals hCover,
    realOrdinalCode, quotient, hCode, hQuotient, hNoInjection⟩

end Papers.DixmierSpectra260926319v2.Certificate
