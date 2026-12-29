module

public import Papers.DixmierSpectra260926319v2.Certificate.FockSectorCompressionCode
public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSCodeSum
public import Toolkit.Foundations.Operator.WordToeplitzAlgebraAt

/-!
# A Borel compression code on the Fock sector

The scalar rank strata cover the irreducible representations with
nonzero vacuum. The fixed-model compression maps glue along this
countable measurable partition.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator
open Toolkit.Tricks.Analysis.Normed
open CollapseS2FixedDimensionRepresentationSpace CollapseS2IrreducibleRepresentationGDelta
open scoped CStarAlgebra

universe u w

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H]

variable (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 ℕ ℂ →L[ℂ] HilbertSumL2 ℕ ℂ))
  (hρ : Function.Injective ρ)

local notation "D" => WordToeplitzAlgebraAt (I := ℕ) (A := A) H (wordToeplitzCorrespondence ρ hρ)
local notation "V" => fun (σ : RepOn D H) =>
  orthogonalIsometryVacuum (wordToeplitzRepresentationLetter ρ hρ σ)

abbrev FockIrreducibleVacuumSector :=
  {σ : RepOn D H // IsIrreducibleRep σ ∧ V σ ≠ ⊥}

local notation "Sector" => FockIrreducibleVacuumSector ρ hρ (H := H)

local instance : TopologicalSpace (RepOn D H) := pointwiseSOTTopology D H
local instance : MeasurableSpace (RepOn D H) := borel _

variable (v : ℕ → H) (hv : DenseRange v)

local notation "q" => fockSectorResidualTest ρ hρ v

def fockSectorPositiveCompressionStratum : Option ℕ → Set Sector
  | none => Subtype.val ⁻¹' nonzeroGramRowInfiniteDomain q
  | some n => Subtype.val ⁻¹' nonzeroGramRowFiniteDomain q (n + 1)

include hv in
theorem fockSector_not_mem_zero_dimension (s : Sector) :
    s.val ∉ nonzeroGramRowFiniteDomain q 0 := by
  intro hz
  let e := fockSectorFiniteRankEquiv ρ hρ v (d := 0) ⟨s.val, hz⟩
  let b := fockSectorResidualHilbertBasis ρ hρ v s.val hv
  apply s.property.2
  apply le_antisymm _ bot_le
  intro x hx
  let z : V s.val := ⟨x, hx⟩
  have hCoordinate : b.repr z = b.repr 0 := by
    apply Subtype.ext
    funext i
    exact Fin.elim0 (e i)
  exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val (b.repr.injective hCoordinate))

include hv in
theorem fockSectorPositiveCompressionStratum_cover :
    (⋃ i, fockSectorPositiveCompressionStratum ρ hρ v i) = (Set.univ : Set Sector) := by
  classical
  apply Set.eq_univ_of_forall
  intro s
  by_cases hAll : ∀ n, s.val ∈ nonzeroGramRowRankDomain q n
  · exact Set.mem_iUnion.mpr ⟨none, Set.mem_iInter.mpr hAll⟩
  have hMissing : ∃ n, s.val ∉ nonzeroGramRowRankDomain q n := not_forall.mp hAll
  let d := Nat.find hMissing
  have hd : s.val ∉ nonzeroGramRowRankDomain q d := Nat.find_spec hMissing
  have hDim : s.val ∈ nonzeroGramRowFiniteDomain q d := by
    intro n
    constructor
    · intro hn
      by_contra h
      exact hd (antitone_nonzeroGramRowRankDomain q (le_of_not_gt h) hn)
    · intro hn
      by_contra h
      exact (not_le_of_gt hn) (Nat.find_min' hMissing h)
  have hdPos : d ≠ 0 := by
    intro h0
    rw [h0] at hDim
    exact fockSector_not_mem_zero_dimension ρ hρ v hv s hDim
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hdPos
  refine Set.mem_iUnion.mpr ⟨some n, ?_⟩
  change s.val ∈ nonzeroGramRowFiniteDomain q n.succ
  rw [← hn]
  exact hDim

theorem fockSectorPositiveCompressionStratum_eq_of_mem {s : Sector}
    {i j : Option ℕ} (hi : s ∈ fockSectorPositiveCompressionStratum ρ hρ v i)
    (hj : s ∈ fockSectorPositiveCompressionStratum ρ hρ v j) : i = j := by
  have hCross (n : ℕ) (hFinite : s.val ∈ nonzeroGramRowFiniteDomain q (n + 1))
      (hInfinite : s.val ∈ nonzeroGramRowInfiniteDomain q) : False :=
    (Nat.lt_irrefl (n + 1)) ((hFinite (n + 1)).mp (Set.mem_iInter.mp hInfinite (n + 1)))
  have hLt {n m : ℕ} (hn : s.val ∈ nonzeroGramRowFiniteDomain q (n + 1))
      (hm : s.val ∈ nonzeroGramRowFiniteDomain q (m + 1)) (h : n < m) : False :=
    (Nat.lt_irrefl (n + 1)) ((hn (n + 1)).mp ((hm (n + 1)).mpr (Nat.succ_lt_succ h)))
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some m => exact (hCross m hj hi).elim
  | some n =>
    cases j with
    | none => exact (hCross n hi hj).elim
    | some m =>
      rcases lt_trichotomy n m with h | h | h
      · exact (hLt hi hj h).elim
      · exact congrArg some h
      · exact (hLt hj hi h).elim

theorem measurableSet_fockSectorPositiveCompressionStratum
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] (i : Option ℕ) :
    MeasurableSet (fockSectorPositiveCompressionStratum ρ hρ v i) := by
  cases i with
  | none => exact
      (measurableSet_fockSectorInfiniteVacuumDimension ρ hρ v).preimage measurable_subtype_coe
  | some n => exact
      (measurableSet_fockSectorFiniteVacuumDimension ρ hρ v (n + 1)).preimage measurable_subtype_coe

def fockSectorCompressionCodeAtDimension :
    ∀ i, fockSectorPositiveCompressionStratum ρ hρ v i → GNSIrreducibleCode A i
  | none, s => by
      letI : Nontrivial (GNSModel ℕ) := gnsPositiveDimensionModel_nontrivial none
      let t : nonzeroGramRowInfiniteDomain q := ⟨s.val.val, s.property⟩
      exact ⟨fockSectorInfiniteCompression ρ hρ v hv t,
        isIrreducibleRep_fockSectorFixedCompression ρ hρ v hv s.val.val
          s.val.property.1 s.val.property.2 (fockSectorInfiniteRankEquiv ρ hρ v t)⟩
  | some n, s => by
      letI : Nontrivial (GNSModel (Fin (n + 1))) := gnsPositiveDimensionModel_nontrivial (some n)
      let t : nonzeroGramRowFiniteDomain q (n + 1) := ⟨s.val.val, s.property⟩
      exact ⟨fockSectorFiniteCompression ρ hρ v hv (n + 1) t,
        isIrreducibleRep_fockSectorFixedCompression ρ hρ v hv s.val.val
          s.val.property.1 s.val.property.2 (fockSectorFiniteRankEquiv ρ hρ v t)⟩

theorem measurable_fockSectorCompressionCodeAtDimension
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (a : ℕ → A) (ha : DenseRange a) (i : Option ℕ) :
    Measurable (fockSectorCompressionCodeAtDimension ρ hρ v hv i) := by
  cases i with
  | none =>
    let F := fockSectorPositiveCompressionStratum ρ hρ v none
    let toRaw (s : F) : nonzeroGramRowInfiniteDomain q := ⟨s.val.val, s.property⟩
    have hVal : Measurable (fun s : F => s.val.val) :=
      measurable_subtype_coe.comp measurable_subtype_coe
    exact ((measurable_fockSectorInfiniteCompression ρ hρ v hv a ha).comp
      (show Measurable toRaw from hVal.subtype_mk)).subtype_mk
      (h := fun s => (fockSectorCompressionCodeAtDimension ρ hρ v hv none s).property)
  | some n =>
    let F := fockSectorPositiveCompressionStratum ρ hρ v (some n)
    let toRaw (s : F) : nonzeroGramRowFiniteDomain q (n + 1) := ⟨s.val.val, s.property⟩
    have hVal : Measurable (fun s : F => s.val.val) :=
      measurable_subtype_coe.comp measurable_subtype_coe
    exact ((measurable_fockSectorFiniteCompression ρ hρ v hv a ha (n + 1)).comp
      (show Measurable toRaw from hVal.subtype_mk)).subtype_mk
      (h := fun s => (fockSectorCompressionCodeAtDimension ρ hρ v hv (some n) s).property)

theorem fockSectorCompressionCodeAtDimension_agree
    (i j : Option ℕ) (s : Sector)
    (hi : s ∈ fockSectorPositiveCompressionStratum ρ hρ v i)
    (hj : s ∈ fockSectorPositiveCompressionStratum ρ hρ v j) :
    (⟨i, fockSectorCompressionCodeAtDimension ρ hρ v hv i ⟨s, hi⟩⟩ : GNSIrreducibleCodeSum A) =
      ⟨j, fockSectorCompressionCodeAtDimension ρ hρ v hv j ⟨s, hj⟩⟩ := by
  have h := fockSectorPositiveCompressionStratum_eq_of_mem ρ hρ v hi hj
  subst j
  rfl

def fockSectorCompressionCodeMap : Sector → GNSIrreducibleCodeSum A :=
  Set.liftCover (fockSectorPositiveCompressionStratum ρ hρ v)
    (fun i s => ⟨i, fockSectorCompressionCodeAtDimension ρ hρ v hv i s⟩)
    (fockSectorCompressionCodeAtDimension_agree ρ hρ v hv)
    (fockSectorPositiveCompressionStratum_cover ρ hρ v hv)

theorem measurable_fockSectorCompressionCodeMap
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (a : ℕ → A) (ha : DenseRange a) :
    Measurable (fockSectorCompressionCodeMap ρ hρ v hv) :=
  measurable_liftCover (β := GNSIrreducibleCodeSum A)
    (fockSectorPositiveCompressionStratum ρ hρ v)
    (measurableSet_fockSectorPositiveCompressionStratum ρ hρ v)
    (fun i s => ⟨i, fockSectorCompressionCodeAtDimension ρ hρ v hv i s⟩)
    (fun i => (measurable_gnsIrreducibleCode_inclusion (A := A) i).comp
      (measurable_fockSectorCompressionCodeAtDimension ρ hρ v hv a ha i))
    (fockSectorCompressionCodeAtDimension_agree ρ hρ v hv)
    (fockSectorPositiveCompressionStratum_cover ρ hρ v hv)

#print axioms measurable_fockSectorCompressionCodeMap

end Papers.DixmierSpectra260926319v2.Certificate