module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.MetricSpace.PiNat

/-!
# Analytic sets have the Baire property

The proof (Lusin and Sierpiński) replaces each piece of a continuous image of the Baire space by the
closed set of the points near which the piece is not meagre. A point that lies in the hull of the
whole image but not in the image drops out at some stage, so it lies in one of countably many
meagre sets.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace Filter

namespace AnalyticBaire

variable {X : Type*} [TopologicalSpace X]

/-- The points near which a set is not meagre. -/
def nonmeagreHull (A : Set X) : Set X := {x | ∀ U, IsOpen U → x ∈ U → ¬ IsMeagre (A ∩ U)}

theorem isClosed_nonmeagreHull (A : Set X) : IsClosed (nonmeagreHull A) := by
  refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_)
  simp only [nonmeagreHull, mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hx
  obtain ⟨U, hU, hxU, hA⟩ := hx
  exact ⟨U, fun y hy h ↦ h U hU hy hA, hU, hxU⟩

theorem nonmeagreHull_subset_closure (A : Set X) : nonmeagreHull A ⊆ closure A := by
  intro x hx
  refine mem_closure_iff.mpr fun U hU hxU ↦ ?_
  rw [inter_comm]
  exact nonempty_of_not_isMeagre (hx U hU hxU)

theorem isMeagre_diff_nonmeagreHull [SecondCountableTopology X] (A : Set X) :
    IsMeagre (A \ nonmeagreHull A) := by
  have h : A \ nonmeagreHull A ⊆
      ⋃ B : {B : countableBasis X // IsMeagre (A ∩ (B : Set X))}, A ∩ (B.1 : Set X) := by
    rintro x ⟨hxA, hx⟩
    simp only [nonmeagreHull, mem_ofPred_eq, not_forall, not_not] at hx
    obtain ⟨U, hU, hxU, hA⟩ := hx
    obtain ⟨B, hB, hxB, hBU⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hxU hU
    exact mem_iUnion.mpr ⟨⟨⟨B, hB⟩, hA.mono (inter_subset_inter_right A hBU)⟩, hxA, hxB⟩
  have : Countable (countableBasis X) := (countable_countableBasis X).to_subtype
  exact (isMeagre_iUnion fun B ↦ B.2).mono h

/-- The hull of a countable union is covered by the hulls of the pieces, up to a meagre set. -/
theorem isMeagre_nonmeagreHull_diff_iUnion [SecondCountableTopology X] {ι : Type*} [Countable ι]
    {A : Set X} {P : ι → Set X} (hA : A ⊆ ⋃ i, P i) :
    IsMeagre (nonmeagreHull A \ ⋃ i, nonmeagreHull (P i)) := by
  let D := nonmeagreHull A \ ⋃ i, nonmeagreHull (P i)
  have hD : BaireMeasurableSet D := by
    let _ : MeasurableSpace X := borel X
    let _ : BorelSpace X := ⟨rfl⟩
    exact ((isClosed_nonmeagreHull A).measurableSet.diff
      (.iUnion fun i ↦ (isClosed_nonmeagreHull (P i)).measurableSet)).baireMeasurableSet
  have hAD : IsMeagre (A ∩ D) := by
    refine (isMeagre_iUnion fun i ↦ isMeagre_diff_nonmeagreHull (P i)).mono ?_
    rintro x ⟨hxA, hxD⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hA hxA)
    exact mem_iUnion.mpr ⟨i, hi, fun h ↦ hxD.2 (mem_iUnion.mpr ⟨i, h⟩)⟩
  obtain ⟨O, hO, hDO⟩ := hD.residualEq_isOpen
  have hR : IsMeagre {x | ¬ (x ∈ D ↔ x ∈ O)} := by
    change {x | ¬ (x ∈ D ↔ x ∈ O)}ᶜ ∈ residual X
    refine Filter.mem_of_superset (hDO.mono fun x hx ↦ (iff_of_eq hx : x ∈ D ↔ x ∈ O)) ?_
    intro x hx h
    exact h hx
  by_contra hmeagre
  have hne : (D ∩ O).Nonempty := by
    refine nonempty_of_not_isMeagre fun h ↦ hmeagre ((h.union hR).mono fun x hx ↦ ?_)
    by_cases hxO : x ∈ O
    · exact Or.inl ⟨hx, hxO⟩
    · exact Or.inr fun h ↦ hxO (h.mp hx)
  obtain ⟨x, hxD, hxO⟩ := hne
  refine hxD.1 O hO hxO ((hAD.union hR).mono ?_)
  rintro y ⟨hyA, hyO⟩
  by_cases hyD : y ∈ D
  · exact Or.inl ⟨hyA, hyD⟩
  · exact Or.inr fun h ↦ hyD (h.mpr hyO)

/-- The sequences of natural numbers that begin with a given finite sequence, listed backwards. -/
def cyl (s : List ℕ) : Set (ℕ → ℕ) := {σ | PiNat.res σ s.length = s}

theorem cyl_nil : cyl [] = univ := eq_univ_of_forall fun _ ↦ rfl

theorem cyl_subset_iUnion (s : List ℕ) : cyl s ⊆ ⋃ n, cyl (n :: s) := by
  intro σ hσ
  refine mem_iUnion.mpr ⟨σ s.length, ?_⟩
  change PiNat.res σ (s.length + 1) = σ s.length :: s
  rw [PiNat.res_succ, show PiNat.res σ s.length = s from hσ]

/-- A point that lies in the hulls of all the pieces along a branch is the image of the branch. -/
theorem eq_of_forall_mem_closure [RegularSpace X] [T2Space X] {f : (ℕ → ℕ) → X} (hf : Continuous f)
    {σ : ℕ → ℕ} {x : X} (h : ∀ n, x ∈ closure (f '' cyl (PiNat.res σ n))) : f σ = x := by
  by_contra hne
  obtain ⟨F, hF, hFc, hFx⟩ := exists_mem_nhds_isClosed_subset
    (isOpen_compl_singleton.mem_nhds (show f σ ∈ ({x}ᶜ : Set X) from hne))
  obtain ⟨V, ⟨τ, n, rfl⟩, hσ, hV⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ ↦ ℕ)).mem_nhds_iff.mp (hf.continuousAt hF)
  have hsub : f '' cyl (PiNat.res σ n) ⊆ F := by
    rintro _ ⟨ρ, hρ, rfl⟩
    apply hV
    rw [← PiNat.mem_cylinder_iff_eq.mp hσ, PiNat.cylinder_eq_res]
    simpa only [cyl, PiNat.res_length, mem_ofPred_eq] using hρ
  exact hFx (closure_minimal hsub hFc (h n)) rfl

theorem baireMeasurableSet_range [RegularSpace X] [T2Space X] [SecondCountableTopology X]
    {f : (ℕ → ℕ) → X} (hf : Continuous f) : BaireMeasurableSet (range f) := by
  let P (s : List ℕ) : Set X := nonmeagreHull (f '' cyl s)
  let M : Set X := ⋃ s, P s \ ⋃ n, P (n :: s)
  have hM : IsMeagre M := by
    refine isMeagre_iUnion fun s ↦ isMeagre_nonmeagreHull_diff_iUnion ?_
    rw [← image_iUnion]
    exact image_mono (cyl_subset_iUnion s)
  have hsub : P [] \ range f ⊆ M := by
    rintro x ⟨hx, hxf⟩
    by_contra hxM
    have hstep (s : List ℕ) (hs : x ∈ P s) : ∃ n, x ∈ P (n :: s) := by
      by_contra! h
      exact hxM (mem_iUnion.mpr ⟨s, hs, fun h' ↦ (mem_iUnion.mp h').elim h⟩)
    choose! g hg using hstep
    let t : ℕ → List ℕ := Nat.rec [] fun _ s ↦ g s :: s
    have ht (n : ℕ) : x ∈ P (t n) := by
      induction n with
      | zero => exact hx
      | succ n ih => exact hg _ ih
    let σ : ℕ → ℕ := fun n ↦ g (t n)
    have hres (n : ℕ) : PiNat.res σ n = t n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [PiNat.res_succ, ih]
    refine hxf ⟨σ, eq_of_forall_mem_closure hf fun n ↦ ?_⟩
    rw [hres]
    exact nonmeagreHull_subset_closure _ (ht n)
  have hdiff : IsMeagre (range f \ P []) := by
    have h := isMeagre_diff_nonmeagreHull (f '' cyl [])
    rwa [cyl_nil, image_univ, show nonmeagreHull (range f) = P [] by
      simp only [P, cyl_nil, image_univ]] at h
  have hP : BaireMeasurableSet (P []) := by
    let _ : MeasurableSpace X := borel X
    let _ : BorelSpace X := ⟨rfl⟩
    exact (isClosed_nonmeagreHull _).measurableSet.baireMeasurableSet
  have heq : range f = (P [] ∪ (range f \ P [])) \ (P [] \ range f) := by
    ext x
    simp only [Set.mem_sdiff, mem_union]
    tauto
  rw [heq]
  exact (hP.union hdiff.baireMeasurableSet).diff (hM.mono hsub).baireMeasurableSet

end AnalyticBaire

/-- An analytic set has the Baire property (Lusin and Sierpiński). -/
theorem _root_.MeasureTheory.AnalyticSet.baireMeasurableSet {X : Type*} [TopologicalSpace X]
    [RegularSpace X] [T2Space X] [SecondCountableTopology X] {A : Set X}
    (hA : MeasureTheory.AnalyticSet A) : BaireMeasurableSet A := by
  rw [MeasureTheory.AnalyticSet] at hA
  rcases hA with rfl | ⟨f, hf, rfl⟩
  · exact IsMeagre.empty.baireMeasurableSet
  · exact AnalyticBaire.baireMeasurableSet_range hf

end Papers.ComplexityPolishSubgroups20261115

#print axioms MeasureTheory.AnalyticSet.baireMeasurableSet
