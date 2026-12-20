module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.AbelianSequenceLeafExamples
public import Papers.ComplexityPolishSubgroups20261115.Helpers.PolishCompleteLength
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ClosedEmbeddingPolishSubgroup
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountablePowerClosedEmbedding
public import Papers.ComplexityPolishSubgroups20261115.Helpers.PowerBaseRealization
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRealizationIndices
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology SequenceGroups FractionalOrdinal CosetComplexity

private theorem transport_realization {A : Type*} [Group A] {t u : TopologicalSpace A}
    [htg : @IsTopologicalGroup A t _] [htp : @PolishSpace A t]
    [hug : @IsTopologicalGroup A u _] [hup : @PolishSpace A u]
    (e : u = t) (ξ : FractionalOrdinal) (N : @PolishSubgroup A _ u hug hup)
    (hNonopen : ¬ @IsOpen A u (@PolishSubgroup.subgroup A _ u hug hup N : Set A))
    (hCLI : @HasCompatibleCompleteLeftInvariantMetric
      (@PolishSubgroup.subgroup A _ u hug hup N) _ (@PolishSubgroup.topology A _ u hug hup N))
    (hIndex : @cosetBorelIndex A _ u hug hup N = ξ) :
    let M := @PolishSubgroup.transportAmbientTopology A _ t u htg htp hug hup e N
    (¬ @IsOpen A t (@PolishSubgroup.subgroup A _ t htg htp M : Set A)) ∧
      @HasCompatibleCompleteLeftInvariantMetric
        (@PolishSubgroup.subgroup A _ t htg htp M) _ (@PolishSubgroup.topology A _ t htg htp M) ∧
      @cosetBorelIndex A _ t htg htp M = ξ := by
  cases e
  exact ⟨hNonopen, hCLI, hIndex⟩

/-- Every index in `ℐ_Z` is realized in the countable power of every
nontrivial Polish group by a nonopen abelian CLI Polish subgroup. -/
-- @node: thm:theorem-main
theorem theorem_main {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [PolishSpace K] [Nontrivial K] (ξ : FractionalOrdinal) (hξ : ξ ∈ realizationIndexZ) :
    ∃ N : PolishSubgroup (ℕ → K), ¬ IsOpen (N.subgroup : Set (ℕ → K)) ∧
      (∀ x y : N.subgroup, x * y = y * x) ∧
      @HasCompatibleCompleteLeftInvariantMetric N.subgroup _ N.topology ∧
      cosetBorelIndex N = ξ := by
  by_cases hz : ξ = whole CountableOrdinal.zero
  · subst ξ
    obtain ⟨N, hBot, hNonopen, _, hCLI, hIndex⟩ := PowerRealization.exists_natPower_trivialExample
      (G := K)
    refine ⟨N, hNonopen, ?_, hCLI, hIndex⟩
    intro x y
    have hx : (x : ℕ → K) = 1 := Subgroup.mem_bot.mp (hBot ▸ x.property)
    have hy : (y : ℕ → K) = 1 := Subgroup.mem_bot.mp (hBot ▸ y.property)
    apply Subtype.ext
    change (x : ℕ → K) * (y : ℕ → K) = (y : ℕ → K) * (x : ℕ → K)
    rw [hx, hy]
  obtain ⟨g, hg⟩ := exists_ne (1 : K)
  let D := Subgroup.zpowers g
  let _ : CommGroup D := IsCyclic.commGroup
  let C := D.topologicalClosure
  let _ : CommGroup C := D.commGroupTopologicalClosure mul_comm
  let _ : PolishSpace C := D.isClosed_topologicalClosure.polishSpace
  let _ : Nontrivial C :=
    ⟨⟨⟨g, D.le_topologicalClosure (Subgroup.mem_zpowers g)⟩, 1,
      fun h ↦ hg (congrArg Subtype.val h)⟩⟩
  let H := ℕ → C
  let tH : TopologicalSpace H := inferInstance
  let cH : CommGroup H := inferInstance
  have pH : @PolishSpace H tH := inferInstance
  obtain ⟨L, hL⟩ := exists_compatibleCompleteGroupNorm_natPower C
  let m := @lengthNormedGroup H cH tH L hL
  let uH := m.toMetricSpace.toUniformSpace.toTopologicalSpace
  have hTop : uH = tH := @lengthNormedGroup_topology H cH tH L hL
  have hND : ¬ @DiscreteTopology H uH := by
    rw [hTop]
    exact PowerRealization.nondiscrete_natPower
  let s := chosenCofinalSystem
  obtain ⟨α, N, hNonopen, hCLI, hIndex⟩ :=
    @CofinalSystem.exists_abelianSequenceLeafExample s H m
      (@lengthNormedGroup_complete H cH tH L hL)
      (@lengthNormedGroup_polish H cH tH L hL pH).toSecondCountableTopology hND ξ hz hξ
  let A := s.Ambient α H
  let tProd := @Pi.topologicalSpace (s.Leaf α) (fun _ ↦ H) (fun _ ↦ tH)
  let uProd := @Pi.topologicalSpace (s.Leaf α) (fun _ ↦ H) (fun _ ↦ uH)
  have hProd : uProd = tProd := congrArg
    (fun t : TopologicalSpace H ↦ @Pi.topologicalSpace (s.Leaf α) (fun _ ↦ H) (fun _ ↦ t)) hTop
  have htG : @IsTopologicalGroup A tProd Pi.group := inferInstance
  have htP : @PolishSpace A tProd := inferInstance
  have huG : @IsTopologicalGroup A uProd Pi.group := hProd.symm ▸ htG
  have huP : @PolishSpace A uProd := hProd.symm ▸ htP
  letI : TopologicalSpace H := tH
  letI : TopologicalSpace A := tProd
  letI : @IsTopologicalGroup A tProd Pi.group := htG
  letI : @PolishSpace A tProd := htP
  let M := @PolishSubgroup.transportAmbientTopology A Pi.group tProd uProd htG htP huG huP hProd N
  have hM : (¬ IsOpen (M.subgroup : Set A)) ∧
      @HasCompatibleCompleteLeftInvariantMetric M.subgroup _ M.topology ∧
      cosetBorelIndex M = ξ :=
    @transport_realization A Pi.group tProd uProd htG htP huG huP hProd ξ N hNonopen hCLI hIndex
  let J := s.Leaf α × ℕ
  let _ : Encodable J := Encodable.ofCountable J
  let e : J ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
  let flat := (flattenPower (I := s.Leaf α) (J := ℕ) (G := C)).toMonoidHom
  let cast : (ℕ → C) →* (ℕ → K) := MonoidHom.piMap fun _ ↦ C.subtype
  let f := cast.comp ((padPower (G := C) e).comp flat)
  have hCast : IsClosedEmbedding cast :=
    isClosedEmbedding_piMap (K := ℕ) (IsClosedEmbedding.subtypeVal D.isClosed_topologicalClosure)
  have hf : IsClosedEmbedding f := hCast.comp
    ((isClosedEmbedding_padPower e).comp isClosedEmbedding_flattenPower)
  exact ⟨M.closedEmbeddingImage f hf, M.closedEmbeddingImage_not_open f hf hM.1,
    M.closedEmbeddingImage_commutes f hf mul_comm, M.closedEmbeddingImage_cli f hf hM.2.1,
    (M.closedEmbeddingImage_cosetBorelIndex f hf).trans hM.2.2⟩

end Papers.ComplexityPolishSubgroups20261115
