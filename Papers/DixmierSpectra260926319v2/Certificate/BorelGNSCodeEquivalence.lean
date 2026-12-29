module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSCodeRightInverse

/-!
# Unitary equivalence under Borel GNS coding

The chosen basis changes transport unitary intertwiners in both directions.
The first-vector map respects the same equivalence relations by the
right-inverse identity up to unitary equivalence.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed

universe u

variable {A : Type u} [CStarAlgebra A]

local notation "Pure" => {f : WeakDual ℂ A // IsPureState f}
local notation "Code" => GNSIrreducibleCodeSum A

/-- Unitary equivalence on the sum of the fixed-model representation carriers. -/
theorem gnsCodeUnitaryEquivalent_equivalence : Equivalence (GNSCodeUnitaryEquivalent (A := A)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro π
    exact ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl⟩
  · intro π ρ h
    obtain ⟨U, hU⟩ := h
    refine ⟨U.symm, ?_⟩
    intro b x
    apply U.injective
    simpa using (hU b (U.symm x)).symm
  · intro π ρ σ hπρ hρσ
    obtain ⟨U, hU⟩ := hπρ
    obtain ⟨V, hV⟩ := hρσ
    refine ⟨U.trans V, ?_⟩
    intro b x
    change V (U (π.2.val b x)) = σ.2.val b (V (U x))
    rw [hU, hV]

/-- The unitary equivalence setoid for the representation codes. -/
def gnsCodeUnitarySetoid (A : Type u) [CStarAlgebra A] : Setoid (GNSIrreducibleCodeSum A) :=
  ⟨GNSCodeUnitaryEquivalent, gnsCodeUnitaryEquivalent_equivalence⟩

/-- The code of [a pure state](hyp:f) is [unitarily equivalent to its GNS
representation](goal). -/
theorem gnsCodeMap_coordinateIntertwiner (a : ℕ → A) (ha : DenseRange a)
    (f : Pure) :
    let π := pureStateGNSCodeMap a ha f
    ∃ F : (pureStateGNS f).rep.val.H ≃ₗᵢ[ℂ] GNSModel (GNSPositiveDimensionIndex π.1),
      ∀ b x, F ((pureStateGNS f).rep.val.hom b x) = π.2.val b (F x) := by
  have hf : f ∈ ⋃ i, pureStateGNSPositiveDimensionStratum a i := by
    rw [pureStateGNSPositiveDimensionStratum_cover a ha]
    exact Set.mem_univ _
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hf
  dsimp only
  rw [pureStateGNSCodeMap_of_mem a ha hi]
  cases i with
  | none =>
      let e := pureStateGNSInfiniteRankEquiv a f hi
      refine ⟨(reindexGNSHilbertBasis
        (pureStateGNSResidualHilbertBasis (pureStateGNS f) a ha) e).repr, ?_⟩
      intro b x
      exact (pureStateGNSFixedRep_intertwines (pureStateGNS f) a ha e b x).symm
  | some n =>
      let e := pureStateGNSFiniteRankEquiv a f hi
      refine ⟨(reindexGNSHilbertBasis
        (pureStateGNSResidualHilbertBasis (pureStateGNS f) a ha) e).repr, ?_⟩
      intro b x
      exact (pureStateGNSFixedRep_intertwines (pureStateGNS f) a ha e b x).symm

/-- Borel GNS coding preserves and reflects the pure-state equivalence relation. -/
theorem pureStateGNSEquivalent_iff_codeUnitaryEquivalent (a : ℕ → A) (ha : DenseRange a)
    (f g : Pure) :
    pureStateGNSEquivalent f g ↔
      GNSCodeUnitaryEquivalent (pureStateGNSCodeMap a ha f) (pureStateGNSCodeMap a ha g) := by
  let π := pureStateGNSCodeMap a ha f
  let ρ := pureStateGNSCodeMap a ha g
  obtain ⟨F, hF⟩ := gnsCodeMap_coordinateIntertwiner a ha f
  obtain ⟨G, hG⟩ := gnsCodeMap_coordinateIntertwiner a ha g
  constructor
  · rintro ⟨U, hU⟩
    refine ⟨(F.symm.trans U).trans G, ?_⟩
    intro b x
    obtain ⟨y, rfl⟩ := F.surjective x
    change G (U (F.symm (π.2.val b (F y)))) = ρ.2.val b (G (U (F.symm (F y))))
    calc
      G (U (F.symm (π.2.val b (F y)))) =
          G (U (F.symm (F ((pureStateGNS f).rep.val.hom b y)))) :=
        congrArg (fun v => G (U (F.symm v))) (hF b y).symm
      _ = G (U ((pureStateGNS f).rep.val.hom b y)) :=
        congrArg (fun v => G (U v)) (F.symm_apply_apply _)
      _ = G ((pureStateGNS g).rep.val.hom b (U y)) := congrArg (fun v => G v) (hU b y)
      _ = ρ.2.val b (G (U y)) := hG b (U y)
      _ = ρ.2.val b (G (U (F.symm (F y)))) :=
        congrArg (fun v => ρ.2.val b (G (U v))) (F.symm_apply_apply y).symm
  · rintro ⟨U, hU⟩
    refine ⟨(F.trans U).trans G.symm, ?_⟩
    intro b x
    change G.symm (U (F ((pureStateGNS f).rep.val.hom b x))) =
      (pureStateGNS g).rep.val.hom b (G.symm (U (F x)))
    apply G.injective
    simp only [G.apply_symm_apply, hF, hU, hG]

/-- The first-vector map preserves and reflects unitary equivalence of codes. -/
theorem gnsCodeUnitaryEquivalent_iff_firstVector (a : ℕ → A) (ha : DenseRange a)
    (hUnit : a 0 = 1) (π ρ : Code) :
    GNSCodeUnitaryEquivalent π ρ ↔
      pureStateGNSEquivalent (gnsCodeFirstVectorPureState π) (gnsCodeFirstVectorPureState ρ) := by
  rw [pureStateGNSEquivalent_iff_codeUnitaryEquivalent a ha]
  have hπ := pureStateGNSCodeMap_rightInverse_mod_unitary a ha hUnit π
  have hρ := pureStateGNSCodeMap_rightInverse_mod_unitary a ha hUnit ρ
  let e := gnsCodeUnitaryEquivalent_equivalence (A := A)
  exact ⟨fun h => e.trans hπ (e.trans h (e.symm hρ)),
    fun h => e.trans (e.symm hπ) (e.trans h hρ)⟩

end Papers.DixmierSpectra260926319v2.Certificate
