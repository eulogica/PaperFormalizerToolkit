module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiCarrier
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequentialBasis

/-!
# Intrinsic first-stage neighborhood bases from the exact sequence criterion

The imported modules implement the literal carrier and a generic sequence/filter bridge.
These local theorems take the published sequence criterion as an explicit hypothesis;
no existence or canonical-topology assertion is assumed as an axiom here.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.Solecki

open Set Filter
open scoped Topology Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [PolishSpace G]

/-- The source's cube-shrinking basis is genuinely decreasing. -/
theorem GoodBasis.antitone {H : PolishSubgroup G} {V : ℕ → Set H.subgroup}
    (hV : GoodBasis H V) : Antitone V := by
  apply antitone_nat_of_succ_le
  intro n x hx
  apply hV.2.2.2.2 n
  have h1 := hV.2.2.1 (n + 1)
  simpa only [mul_one] using Set.mul_mem_mul (Set.mul_mem_mul hx h1) h1

/-- The literal closed ambient basis pulled back to the actual first-stage carrier. -/
def closedBasis (H K : PolishSubgroup G) (V : ℕ → Set H.subgroup) (n : ℕ) :
    Set K.subgroup :=
  {x | (x : G) ∈ ambientClosure H (V n)}

theorem closedBasis_antitone {H K : PolishSubgroup G} {V : ℕ → Set H.subgroup}
    (hV : GoodBasis H V) : Antitone (closedBasis H K V) := by
  intro m n hmn x hx
  exact closure_mono (Set.image_mono (hV.antitone hmn)) hx

/-- The actual intrinsic neighbourhood basis follows locally from the exact published
sequence-convergence criterion. No neighbourhood conclusion is inserted as a premise. -/
theorem identity_hasBasis {H K : PolishSubgroup G} {V : ℕ → Set H.subgroup}
    (hV : GoodBasis H V) (hseq : FirstSequentialStatement H K V) :
    (@nhds K.subgroup K.topology 1).HasBasis (fun _ : ℕ ↦ True) (closedBasis H K V) := by
  let : TopologicalSpace K.subgroup := K.topology
  have : PolishSpace K.subgroup := K.polish
  apply filter_hasBasis_of_sequence_criterion (𝓝 (1 : K.subgroup))
    (closedBasis H K V) (closedBasis_antitone hV)
  intro u
  simpa [closedBasis] using hseq u 1

/-- Every original intrinsic open identity neighbourhood supplies an actual
first-stage neighbourhood by ambient closure and restriction. -/
theorem ambientClosure_mem_nhds_identity {H K : PolishSubgroup G}
    {V : ℕ → Set H.subgroup} (hV : GoodBasis H V)
    (hseq : FirstSequentialStatement H K V) {W : Set H.subgroup}
    (hW : @IsOpen H.subgroup H.topology W) (h1 : (1 : H.subgroup) ∈ W) :
    {x : K.subgroup | (x : G) ∈ ambientClosure H W} ∈
      @nhds K.subgroup K.topology 1 := by
  let : TopologicalSpace H.subgroup := H.topology
  obtain ⟨n, _, hn⟩ := hV.1.mem_iff.1 (hW.mem_nhds h1)
  exact mem_of_superset ((identity_hasBasis hV hseq).mem_of_mem trivial)
    fun x hx ↦ closure_mono (Set.image_mono hn) hx

set_option pp.explicit true in
#check identity_hasBasis
set_option pp.explicit true in
#check ambientClosure_mem_nhds_identity
#print axioms GoodBasis.antitone
#print axioms identity_hasBasis
#print axioms ambientClosure_mem_nhds_identity


/-- Ambient closure of the literal right translate of an intrinsic input set. -/
def translatedAmbientClosure (H : PolishSubgroup G) (W : Set H.subgroup) (x : G) : Set G :=
  closure ((fun h : H.subgroup ↦ (h : G) * x) '' W)

theorem mem_translatedAmbientClosure_iff (H : PolishSubgroup G) (W : Set H.subgroup)
    (x y : G) : y ∈ translatedAmbientClosure H W x ↔ y * x⁻¹ ∈ ambientClosure H W := by
  have himage : (fun h : H.subgroup ↦ (h : G) * x) '' W =
      (Homeomorph.mulRight x) '' ((fun h : H.subgroup ↦ (h : G)) '' W) := by
    rw [Set.image_image]
    rfl
  rw [translatedAmbientClosure, himage, ← (Homeomorph.mulRight x).image_closure]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa only [ambientClosure, Homeomorph.coe_mulRight, mul_inv_cancel_right] using hz
  · intro hy
    exact ⟨y * x⁻¹, hy, by simp⟩

/-- The actual intrinsic basis at any point is obtained by right translation. -/
theorem point_hasBasis {H K : PolishSubgroup G} {V : ℕ → Set H.subgroup}
    (hV : GoodBasis H V) (hseq : FirstSequentialStatement H K V) (x : K.subgroup) :
    (@nhds K.subgroup K.topology x).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ {y : K.subgroup | (y : G) * (x : G)⁻¹ ∈ ambientClosure H (V n)}) := by
  let : TopologicalSpace K.subgroup := K.topology
  have : IsTopologicalGroup K.subgroup := K.topologicalGroup
  simpa only [closedBasis, Set.mem_ofPred_eq, div_eq_mul_inv, Subgroup.coe_mul,
    Subgroup.coe_inv] using
    (identity_hasBasis hV hseq).nhds_of_one x

/-- This is the source manuscript's literal family of translated ambient closures. -/
theorem translated_closure_hasBasis {H K : PolishSubgroup G} {V : ℕ → Set H.subgroup}
    (hV : GoodBasis H V) (hseq : FirstSequentialStatement H K V) (x : K.subgroup) :
    (@nhds K.subgroup K.topology x).HasBasis
      (fun W : Set H.subgroup ↦ @IsOpen H.subgroup H.topology W ∧ (1 : H.subgroup) ∈ W)
      (fun W ↦ {y : K.subgroup | (y : G) ∈ translatedAmbientClosure H W (x : G)}) := by
  let : TopologicalSpace H.subgroup := H.topology
  have hp := point_hasBasis hV hseq x
  simp_rw [← mem_translatedAmbientClosure_iff] at hp
  refine ⟨fun S ↦ ⟨?_, ?_⟩⟩
  · intro hS
    obtain ⟨n, _, hn⟩ := hp.mem_iff.1 hS
    exact ⟨V n, ⟨hV.2.1 n, hV.2.2.1 n⟩, hn⟩
  · rintro ⟨W, ⟨hW, h1⟩, hWS⟩
    obtain ⟨n, _, hn⟩ := hV.1.mem_iff.1 (hW.mem_nhds h1)
    apply mem_of_superset (hp.mem_of_mem (i := n) trivial)
    intro y hy
    exact hWS (closure_mono (Set.image_mono hn) hy)

set_option pp.explicit true in
#check translated_closure_hasBasis
#print axioms mem_translatedAmbientClosure_iff
#print axioms point_hasBasis
#print axioms translated_closure_hasBasis

end Papers.ComplexityPolishSubgroups20261115.Solecki
