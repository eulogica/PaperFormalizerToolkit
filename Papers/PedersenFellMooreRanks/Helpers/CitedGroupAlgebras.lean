module
public import Papers.PedersenFellMooreRanks.Helpers.GroupAlgebras
public import Papers.PedersenFellMooreRanks.Helpers.FullGroupCStarAnalyticClaims
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Blackadar full group representation gate
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open Set

/-- For every locally compact Hausdorff topological group, [each nondegenerate representation
of its full group C*-algebra is the integrated form of a unique strongly continuous unitary group
action on the same Hilbert space, and a strongly continuous unitary group representation is
irreducible exactly when its integrated representation is irreducible](goal).

B. Blackadar (2006), *Operator Algebras*, §II.10.2.4,
printed p. 198 / published scan PDF p. 213 (DOI 10.1007/3-540-28517-2); handle `cite:blackadar-2006-ii-10-2-3-4`.

The first field is the inverse integrated-form correspondence: each nondegenerate representation of
the full group C*-algebra is the integrated form of a unique strongly continuous unitary group
representation on the same Hilbert space. Blackadar §II.10.2.4 gives this C*(G) correspondence;
§II.10.2.2 supports the underlying L1(G) representation statement, and §II.10.2.3 gives the
universal completion. The second field is preservation of irreducibility under integration, also
supported by §II.10.2.4 via the bicommutant identity. These results hold for locally compact groups,
without second-countability, Type I, or Moore restrictions. The full arbitrary-universe analytic payload is registered in FullGroupCStarAnalyticClaims.
This exact legacy two-field API is a proved projection; constructed envelope clauses and the
factoriality consequence are proved in FullGroupCStarCanonicalProof. The paper cites Blackadar at `processed.tex:150` (`def:group-algebra-identification`). -/
-- @node: helper:blackadar-full-group-legacy-projection
theorem blackadarFullGroupCStarRepresentationStatement :
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G],
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  (∀ π : HilbertRepresentation.{u, u} (FullGroupCStarAlgebra G),
    ∃! op : G → π.H →L[ℂ] π.H,
      ∃ (mapOne : op 1 = 1) (mapMul : ∀ g h, op (g * h) = op g * op h)
        (unitary : ∀ g, star (op g) * op g = 1 ∧ op g * star (op g) = 1)
        (stronglyContinuous : ∀ ξ : π.H, Continuous (fun g ↦ op g ξ)),
        integratedForm G
          { H := π.H, op := op, map_one := mapOne, map_mul := mapMul,
            isUnitary := unitary, stronglyContinuous := stronglyContinuous } = π.ρ) ∧
  (∀ π : StronglyContinuousUnitaryRepresentation.{u, u} G,
    π.IsIrreducible ↔ (integratedHilbertRepresentation G π).IsIrreducible) :=
  blackadarFullGroupCStarRepresentationStatement_of_analytic
    blackadarFullGroupCStarAnalytic_source.{u, u}

private lemma groupAlgebraKernel_eq_kernel_out (A : Type u) [NonUnitalCStarAlgebra A]
    (t : AlgebraDual A) : (Quotient.out t).1.kernel = algebraKernel t := by
  induction t using Quotient.inductionOn with
  | h π =>
    change (Quotient.out (Quotient.mk _ π)).1.kernel = π.1.kernel
    have heq := @Quotient.out_eq _ (irreducibleRepresentationSetoid A) (Quotient.mk _ π)
    have hrel := @Quotient.exact _ (irreducibleRepresentationSetoid A)
      (Quotient.out (Quotient.mk _ π)) π heq
    change (Quotient.out (Quotient.mk _ π)).1.UnitaryEquivalent π.1 at hrel
    exact HilbertRepresentation.kernel_eq_of_unitaryEquivalent hrel

private noncomputable def groupAlgebraDualMapOfIrr (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (hirr : ∀ π : StronglyContinuousUnitaryRepresentation.{u, u} G,
      π.IsIrreducible ↔ (groupIntegratedRepresentation G π).IsIrreducible) :
    UnitaryDual G → AlgebraDual (GroupAlgebra G) := by
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  refine Quotient.map (fun π : GroupIrreducibleRepresentation G =>
    (⟨groupIntegratedRepresentation G π.1, (hirr π.1).mp π.2⟩ :
      IrreducibleHilbertRepresentation (GroupAlgebra G))) ?_
  intro π σ h
  have hinst : groupAlgebraCStar G =
      (by
        letI : MeasurableSpace G := borel G
        letI : BorelSpace G := ⟨rfl⟩
        exact fullGroupCStarAlgebra_inst G) := by rfl
  have hq : Quotient.mk (groupRepresentationSetoid G) π.1 =
      Quotient.mk (groupRepresentationSetoid G) σ.1 := Quotient.sound h
  have hall := congrArg (blackadar_full_group_representation_classes_equiv G) hq
  rw [blackadar_full_group_representation_classes_equiv_spec G π.1,
    blackadar_full_group_representation_classes_equiv_spec G σ.1] at hall
  have hFull : (integratedHilbertRepresentation G π.1).UnitaryEquivalent
      (integratedHilbertRepresentation G σ.1) := Quotient.exact hall
  have hGrp : (groupIntegratedRepresentation G π.1).UnitaryEquivalent
      (groupIntegratedRepresentation G σ.1) := by
    simpa only [groupIntegratedRepresentation, hinst] using hFull
  exact hGrp

private lemma groupAlgebraDualMapOfIrr_mk (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (hirr : ∀ π : StronglyContinuousUnitaryRepresentation.{u, u} G,
      π.IsIrreducible ↔ (groupIntegratedRepresentation G π).IsIrreducible)
    (π : GroupIrreducibleRepresentation G) :
    groupAlgebraDualMapOfIrr G hirr (Quotient.mk _ π) =
      Quotient.mk _ ⟨groupIntegratedRepresentation G π.1, (hirr π.1).mp π.2⟩ := rfl

private lemma groupAlgebraDualMapOfIrr_injective (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (hirr : ∀ π : StronglyContinuousUnitaryRepresentation.{u, u} G,
      π.IsIrreducible ↔ (groupIntegratedRepresentation G π).IsIrreducible) :
    Function.Injective (groupAlgebraDualMapOfIrr G hirr) := by
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  intro q r h
  induction q using Quotient.inductionOn with
  | h q =>
    induction r using Quotient.inductionOn with
    | h r =>
      have hU : (groupIntegratedRepresentation G q.1).UnitaryEquivalent
          (groupIntegratedRepresentation G r.1) := Quotient.exact h
      have hinst : groupAlgebraCStar G =
          (by
            letI : MeasurableSpace G := borel G
            letI : BorelSpace G := ⟨rfl⟩
            exact fullGroupCStarAlgebra_inst G) := by rfl
      have hFull : (integratedHilbertRepresentation G q.1).UnitaryEquivalent
          (integratedHilbertRepresentation G r.1) := by
        simpa only [groupIntegratedRepresentation, hinst] using hU
      have hq : Quotient.mk (groupRepresentationSetoid G) q.1 =
          Quotient.mk (groupRepresentationSetoid G) r.1 := by
        apply (blackadar_full_group_representation_classes_equiv G).injective
        rw [blackadar_full_group_representation_classes_equiv_spec G q.1,
          blackadar_full_group_representation_classes_equiv_spec G r.1]
        exact Quotient.sound hFull
      have hrel : GroupRepresentationUnitaryEquivalent G q.1 r.1 :=
        @Quotient.exact _ (groupRepresentationSetoid G) _ _ hq
      exact Quotient.sound hrel

private lemma groupAlgebraDualMapOfIrr_surjective (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (hirr : ∀ π : StronglyContinuousUnitaryRepresentation.{u, u} G,
      π.IsIrreducible ↔ (groupIntegratedRepresentation G π).IsIrreducible) :
    Function.Surjective (groupAlgebraDualMapOfIrr G hirr) := by
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  intro t
  induction t using Quotient.inductionOn with
  | h π =>
    let πfull : HilbertRepresentation (FullGroupCStarAlgebra G) := π.1
    let hrec := (blackadarFullGroupCStarRepresentationStatement.{u} G).1 πfull
    let op := Classical.choose hrec
    rcases (Classical.choose_spec hrec).1 with ⟨mapOne, mapMul, unitary, hCont, hInt⟩
    let σ : StronglyContinuousUnitaryRepresentation G :=
      { H := πfull.H, op := op, map_one := mapOne, map_mul := mapMul,
        isUnitary := unitary, stronglyContinuous := hCont }
    have hInt' : integratedForm G σ = πfull.ρ := by
      simpa [σ] using hInt
    have hIrrInt : (integratedHilbertRepresentation G σ).IsIrreducible := by
      simpa only [integratedHilbertRepresentation, hInt'] using π.2
    have hσ : σ.IsIrreducible := (hirr σ).mpr hIrrInt
    let σi : GroupIrreducibleRepresentation G := ⟨σ, hσ⟩
    have hinst : groupAlgebraCStar G =
        (by
          letI : MeasurableSpace G := borel G
          letI : BorelSpace G := ⟨rfl⟩
          exact fullGroupCStarAlgebra_inst G) := by rfl
    have hGrpInt : (groupIntegratedRepresentation G σ).UnitaryEquivalent π.1 := by
      refine ⟨LinearIsometryEquiv.refl ℂ π.1.H, ?_⟩
      intro a x
      change (integratedForm G σ) a x = π.1.ρ a x
      exact congrArg (fun f => f a x) hInt'
    refine ⟨Quotient.mk _ σi, ?_⟩
    rw [groupAlgebraDualMapOfIrr_mk]
    exact Quotient.sound hGrpInt

private lemma groupAlgebraDualMapOfIrr_preimage_kernelOpen (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (hirr : ∀ π : StronglyContinuousUnitaryRepresentation.{u, u} G,
      π.IsIrreducible ↔ (groupIntegratedRepresentation G π).IsIrreducible)
    (a : GroupAlgebra G) :
    groupAlgebraDualMapOfIrr G hirr ⁻¹' kernelOpen a =
      {q | (groupIntegratedRepresentation G (Quotient.out q).1).ρ a ≠ 0} := by
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  ext q
  simp only [Set.mem_preimage, kernelOpen, Set.mem_ofPred_eq]
  have hKout : (Quotient.out (groupAlgebraDualMapOfIrr G hirr q)).1.kernel =
      algebraKernel (groupAlgebraDualMapOfIrr G hirr q) :=
    groupAlgebraKernel_eq_kernel_out (GroupAlgebra G) (groupAlgebraDualMapOfIrr G hirr q)
  have hMap : groupAlgebraDualMapOfIrr G hirr q =
      Quotient.mk _ ⟨groupIntegratedRepresentation G (Quotient.out q).1,
        (hirr (Quotient.out q).1).mp (Quotient.out q).2⟩ := by
    calc
      groupAlgebraDualMapOfIrr G hirr q =
          groupAlgebraDualMapOfIrr G hirr (Quotient.mk _ (Quotient.out q)) :=
        congrArg (groupAlgebraDualMapOfIrr G hirr) (Quotient.out_eq q).symm
      _ = _ := groupAlgebraDualMapOfIrr_mk G hirr (Quotient.out q)
  have hOut : (Quotient.out (groupAlgebraDualMapOfIrr G hirr q)).1.UnitaryEquivalent
      (groupIntegratedRepresentation G (Quotient.out q).1) :=
    Quotient.exact (by
      calc
        Quotient.mk _ (Quotient.out (groupAlgebraDualMapOfIrr G hirr q)) =
            groupAlgebraDualMapOfIrr G hirr q := Quotient.out_eq _
        _ = Quotient.mk _ ⟨groupIntegratedRepresentation G (Quotient.out q).1,
          (hirr (Quotient.out q).1).mp (Quotient.out q).2⟩ := hMap)
  have hK : algebraKernel (groupAlgebraDualMapOfIrr G hirr q) =
      (groupIntegratedRepresentation G (Quotient.out q).1).kernel := by
    calc
      algebraKernel (groupAlgebraDualMapOfIrr G hirr q) =
          (Quotient.out (groupAlgebraDualMapOfIrr G hirr q)).1.kernel := hKout.symm
      _ = (groupIntegratedRepresentation G (Quotient.out q).1).kernel :=
        HilbertRepresentation.kernel_eq_of_unitaryEquivalent hOut
  rw [hK]
  simp [HilbertRepresentation.kernel]

private lemma groupAlgebraDualMapOfIrr_continuous (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (hirr : ∀ π : StronglyContinuousUnitaryRepresentation.{u, u} G,
      π.IsIrreducible ↔ (groupIntegratedRepresentation G π).IsIrreducible) :
    Continuous (groupAlgebraDualMapOfIrr G hirr) := by
  rw [continuous_generateFrom_iff]
  rintro s ⟨a, rfl⟩
  rw [groupAlgebraDualMapOfIrr_preimage_kernelOpen G hirr a]
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩

/-- For a locally compact Hausdorff topological group, [there is a homeomorphism from its
unitary dual to the dual of its full group C*-algebra that sends the class of each irreducible
unitary representation to the class of its irreducible integrated representation](goal). -/
lemma groupAlgebraDualEquivalence_exists
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] :
    ∃ e : UnitaryDual G ≃ₜ AlgebraDual.{u, u} (GroupAlgebra G),
      ∀ π : GroupIrreducibleRepresentation G,
        ∃ hπ : (groupIntegratedRepresentation G π.1).IsIrreducible,
          e (Quotient.mk _ π) = Quotient.mk _ ⟨groupIntegratedRepresentation G π.1, hπ⟩ :=
  by
    letI : MeasurableSpace G := borel G
    letI : BorelSpace G := ⟨rfl⟩
    let hirr : ∀ π : StronglyContinuousUnitaryRepresentation.{u, u} G,
        π.IsIrreducible ↔ (groupIntegratedRepresentation G π).IsIrreducible :=
      (blackadarFullGroupCStarRepresentationStatement.{u} G).2
    let f := groupAlgebraDualMapOfIrr G hirr
    have hbij : Function.Bijective f :=
      ⟨groupAlgebraDualMapOfIrr_injective G hirr,
        groupAlgebraDualMapOfIrr_surjective G hirr⟩
    let e := Equiv.ofBijective f hbij
    have hcont : Continuous f := groupAlgebraDualMapOfIrr_continuous G hirr
    have hinv : Continuous e.symm := by
      rw [continuous_generateFrom_iff]
      rintro s ⟨a, rfl⟩
      have hpre : f ⁻¹' kernelOpen a =
          {q | (groupIntegratedRepresentation G (Quotient.out q).1).ρ a ≠ 0} :=
        groupAlgebraDualMapOfIrr_preimage_kernelOpen G hirr a
      have heq : e.symm ⁻¹'
          {q | (groupIntegratedRepresentation G (Quotient.out q).1).ρ a ≠ 0} =
          kernelOpen a := by
        ext t
        rw [← hpre]
        simp only [Set.mem_preimage]
        change e (e.symm t) ∈ kernelOpen a ↔ t ∈ kernelOpen a
        simp
      rw [heq]
      exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩
    refine ⟨Homeomorph.mk e hcont hinv, ?_⟩
    intro π
    refine ⟨(hirr π.1).mp π.2, ?_⟩
    rfl

end Papers.PedersenFellMooreRanks
