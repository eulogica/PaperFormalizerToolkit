module

public import Papers.NiemiecUniversalGroups260925151v1.T14
public import Papers.NiemiecUniversalGroups260925151v1.T8
public import Papers.NiemiecUniversalGroups260925151v1.T11
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.UrysohnIsometry

/-! Transport to the specified Urysohn spaces with their original invariant metrics. -/

public section

set_option linter.unusedVariables false
set_option linter.style.openClassical false
set_option warn.classDefReducibility false
open scoped Classical

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology

variable (U : ℝ≥0∞ → ℕ → Type u) [∀ r N, AddCommGroup (U r N)]
  (v : ∀ r N, AddGroupNorm (U r N))
variable (Ur : ℝ≥0∞ → Type u) [∀ r, MetricSpace (Ur r)]

-- @node: thm:group-structure-on-urysohn-sphere
/-- Assume [the Niemiec characterization](hyp:niemiecCharacterization_of_gate),
[the Niemiec extension property](hyp:niemiecExtensionProperty_of_gate),
[the isometry result identifying the exponent-zero family with the specified Urysohn
spaces](hyp:niemiecUrysohnIsometry_of_gate),
[existence of a nonzero pathological submeasure](hyp:pathologicalSubmeasureExists_of_gate),
[strong exoticness of submeasure groups](hyp:submeasureGroupStrongExoticity_of_gate), and
[concentration for finite discrete products](hyp:hconcentration).
For [a diameter parameter](hyp:r), if [it equals one or infinity](hyp:hr) and
[the designated metric space satisfies the corresponding Urysohn specification](hyp:hUr),
[that space admits an abelian topological group structure preserving its original metric under
translation, with a dense cyclic subgroup, the Lévy property, and strong exoticness](goal). -/
theorem urysohnMonotheticLevyStronglyExotic
    (niemiecCharacterization_of_gate : niemiecCharacterization U v)
    (niemiecExtensionProperty_of_gate :
      niemiecExtensionProperty U v niemiecCharacterization_of_gate)
    (niemiecUrysohnIsometry_of_gate :
      niemiecUrysohnIsometry U v Ur niemiecCharacterization_of_gate)
    (pathologicalSubmeasureExists_of_gate : pathologicalSubmeasureExists.{u})
    (submeasureGroupStrongExoticity_of_gate : submeasureGroupStrongExoticity.{u, v})
    (hconcentration : DiscreteProductConcentration.{u})
    (r : ℝ≥0∞) (hr : ExactHalvesDiameterParameter r)
    (hUr : UrysohnSpecification Ur r) :
    ∃ grp : AddCommGroup (Ur r),
      letI := grp
      IsTopologicalAddGroup (Ur r) ∧
      (∀ a x y : Ur r, dist (a + x) (a + y) = dist x y) ∧
      Monothetic (Ur r) ∧ LevyGroup (Ur r) ∧ StronglyExotic.{u, v} (Ur r) := by
  classical
  let G := WithValue (U r 0) (v r 0)
  obtain ⟨e⟩ := niemiecUrysohnIsometry_of_gate r hr hUr
  let grp : AddCommGroup (Ur r) := e.symm.toEquiv.addCommGroup
  let := grp
  let f : G ≃+ Ur r := e.symm.toEquiv.addEquiv.symm
  have hf : Isometry f := e.isometry
  have hfi : Isometry f.symm := e.symm.isometry
  have hfc : Continuous f := hf.continuous
  have hfic : Continuous f.symm := hfi.continuous
  have : IsTopologicalAddGroup G := SeminormedAddCommGroup.toIsTopologicalAddGroup
  have htop : IsTopologicalAddGroup (Ur r) := by
    refine { continuous_add := ?_, continuous_neg := ?_ }
    · have hc : Continuous (fun p : Ur r × Ur r ↦ f (f.symm p.1 + f.symm p.2)) := by
        exact hfc.comp ((hfic.comp continuous_fst).add (hfic.comp continuous_snd))
      exact hc.congr (fun p ↦ by simp)
    · have hc : Continuous (fun x : Ur r ↦ f (-f.symm x)) :=
        hfc.comp hfic.neg
      exact hc.congr (fun x ↦ by simp)
  have : IsTopologicalAddGroup (Ur r) := htop
  have hlevy := niemiecLevy U v niemiecCharacterization_of_gate
    niemiecExtensionProperty_of_gate hconcentration r hr 0 (Or.inl rfl)
  have hinv : ∀ a x y : Ur r, dist (a + x) (a + y) = dist x y := by
    intro a x y
    rw [← hfi.dist_eq, map_add, map_add]
    exact (hlevy.invariant (f.symm a) (f.symm x) (f.symm y)).trans (hfi.dist_eq x y)
  have : PolishSpace G := hlevy.polish
  have : CompleteSpace (Ur r) := hUr.2.1
  have : SeparableSpace (Ur r) := hUr.2.2.1
  have hgen := niemiecGenericallyMonothetic U v niemiecCharacterization_of_gate
    niemiecExtensionProperty_of_gate r hr
  obtain ⟨x, hx⟩ := (dense_of_mem_residual hgen).nonempty
  have hmono : Monothetic (Ur r) := by
    refine ⟨f x, ?_⟩
    apply (f.surjective.denseRange.dense_image hf.continuous hx).mono
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    rw [map_zsmul]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples (f x)) m
  have hex := niemiecStronglyExotic U v niemiecCharacterization_of_gate
    niemiecExtensionProperty_of_gate pathologicalSubmeasureExists_of_gate
    submeasureGroupStrongExoticity_of_gate r hr 0 (Or.inl rfl)
  have hex' : StronglyExotic.{u, v} (Ur r) := by
    constructor
    intro H _ _ _ ρ hρ g
    have hc := hρ.comp hf.continuous
    have hh := hex.trivial_weak H (ρ.comp f.toAddMonoidHom.toMultiplicative) hc
      (Multiplicative.ofAdd (f.symm (Multiplicative.toAdd g)))
    change ρ (Multiplicative.ofAdd (f (f.symm (Multiplicative.toAdd g)))) = 1 at hh
    rw [f.apply_symm_apply] at hh
    exact hh
  have hd : Dense {x : G | IsOfFinAddOrder x} :=
    universalFamily_denseFiniteOrder U v niemiecCharacterization_of_gate r hr 0 (Or.inl rfl)
  let T := {x : G // IsOfFinAddOrder x}
  have : Nonempty T := ⟨⟨0, by simp⟩⟩
  obtain ⟨a₀, ha₀⟩ := TopologicalSpace.exists_dense_seq T
  let a : ℕ → G := fun n ↦ (a₀ n).val
  have ha : ∀ n, IsOfFinAddOrder (a n) := fun n ↦ (a₀ n).property
  have hda : DenseRange a := hd.denseRange_val.comp ha₀ continuous_subtype_val
  have hb : r = 1 → ∀ x : G, v r 0 x ≤ 1 := by
    obtain ⟨A, _, p, hs, ⟨j, hj⟩, _⟩ :=
      niemiecCharacterization_of_gate r hr 0 (Or.inl rfl)
    have hz : ValuedGroupClassZero A p r := by
      simpa only [InValuedClass, show ¬ 2 ≤ (0 : ℕ) by omega, ↓reduceDIte] using hs.1.2
    intro hr₁ x
    obtain ⟨b, rfl⟩ := j.surjective x
    have hval : v r 0 (j b) = p b := by
      simpa only [map_zero, valueMetric_dist, sub_zero] using hj.dist_eq b 0
    rw [hval]
    exact hz.bounded hr₁ b
  obtain ⟨K, _, hKfin, hKmono, hKdense, hstep⟩ := exists_finite_levy_chain U v
    niemiecCharacterization_of_gate
    niemiecExtensionProperty_of_gate r hr 0 (Or.inl rfl) (by omega) hb a ha hda
  let L : ℕ → AddSubgroup (Ur r) := fun n ↦ (K n).map f.toAddMonoidHom
  let j (n : ℕ) : K n ≃+ L n :=
    { toFun := fun x ↦ ⟨f x, AddSubgroup.mem_map.mpr ⟨x, x.property, rfl⟩⟩
      invFun := fun y ↦ ⟨f.symm y, by
        obtain ⟨x, hx, hxy⟩ := AddSubgroup.mem_map.mp y.property
        simpa only [← hxy, AddEquiv.coe_toAddMonoidHom, f.symm_apply_apply] using hx⟩
      left_inv := fun x ↦ Subtype.ext (f.symm_apply_apply x)
      right_inv := fun y ↦ Subtype.ext (f.apply_symm_apply y)
      map_add' := fun x y ↦ Subtype.ext (f.map_add x y) }
  have hj (n : ℕ) : Isometry (j n) := by
    exact isometry_iff_dist_eq.mpr (fun x y ↦ hf.dist_eq x y)
  have hfin (n : ℕ) : Finite (L n) :=
    @Finite.of_surjective _ _ (hKfin n) (j n) (j n).surjective
  have hLdense : Dense (⋃ n, (L n : Set (Ur r))) := by
    apply (f.surjective.denseRange.dense_image hf.continuous hKdense).mono
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n, AddSubgroup.mem_map.mpr ⟨x, hn, rfl⟩⟩
  open MeasureTheory ProbabilityTheory in
  have hlevy' : LevyGroup (Ur r) := by
    let μ (n : ℕ) : @Measure (L n) (borel (L n)) :=
      @uniformOn (L n) (borel (L n)) Set.univ
    let : ∀ n, MeasurableSpace (L n) := fun n ↦ borel (L n)
    have hbor (n : ℕ) : BorelSpace (L n) := ⟨rfl⟩
    have hprob (n : ℕ) : IsProbabilityMeasure (μ n) :=
      instIsProbabilityMeasure_uniformOn_univ
    have hhaar (n : ℕ) : Measure.IsAddHaarMeasure (μ n) :=
      finiteUniform_isAddHaarMeasure (L n)
    have hgauss : ∀ ε : ℝ≥0, 0 < ε → ∀ n : ℕ,
        concentrationFunction (μ (n + 1)) ε ≤
          2 * Real.exp (-(ε : ℝ) ^ 2 * (n : ℝ)) := by
      intro ε hε n
      obtain ⟨_, m, D, hD, hdim, z, _, hdist⟩ := hstep n
      let A := K n ⊔ AddSubgroup.zmultiples (a n)
      have : Finite (K n) := hKfin n
      have : Finite A := finite_adjoin_finiteOrder (K n) (a n) (ha n)
      let z' := z.trans (j (n + 1))
      apply finiteUniform_hamming_gaussian hconcentration A m n z'.toEquiv D hD
        (fun x y ↦ ?_) hdim ε hε
      exact ((hj (n + 1)).dist_eq (z x) (z y)).le.trans (hdist x y)
    have hseq := levySequence_of_gaussian_bound (fun n ↦ L (n + 1))
      (fun n ↦ μ (n + 1)) hgauss
    refine ⟨inferInstance, htop, hinv, L, ?_, ?_, hLdense, μ, hprob, hhaar, ?_⟩
    · intro n
      exact (Set.toFinite _).isCompact
    · intro n m hnm
      exact AddSubgroup.map_mono (hKmono hnm)
    · intro E hE hhalf ε hε
      exact (tendsto_add_atTop_iff_nat 1).mp
        (hseq.neighborhood_limit (fun n ↦ E (n + 1))
          (fun n ↦ hE (n + 1)) (fun n ↦ hhalf (n + 1)) ε hε)
  exact ⟨grp, htop, hinv, hmono, hlevy', hex'⟩

end Papers.NiemiecUniversalGroups260925151v1
