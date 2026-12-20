module

public import Papers.ComplexityPolishSubgroups20261115.TTheoremPolishableComplexity
public import Papers.ComplexityPolishSubgroups20261115.Foundations.PotentialReductionBridge
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CosetOrbitAction
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OrbitClasswiseEmbedding

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology BorelHierarchy CosetComplexity

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [PolishSpace H]

/-- A Borel reduction that is surjective on left cosets admits a Borel inverse
on classes. The selection uses the right-translation action of the intrinsic group. -/
-- @node: lem:classwise-inverse-lift
lemma classwise_inverse_lift (N : PolishSubgroup G) (M : PolishSubgroup H) (f : G → H)
    (hf : @Measurable G H (borel G) (borel H) f)
    (hRed : ∀ x y, (x, y) ∈ relation N.subgroup ↔ (f x, f y) ∈ relation M.subgroup)
    (hSurj : ∀ y, ∃ x, (f x, y) ∈ relation M.subgroup) :
    ∃ g : H → G, @Measurable H G (borel H) (borel G) g ∧
      (∀ y, (f (g y), y) ∈ relation M.subgroup) ∧
      (∀ x, (g (f x), x) ∈ relation N.subgroup) ∧
      (∀ y z, (y, z) ∈ relation M.subgroup ↔ (g y, g z) ∈ relation N.subgroup) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let : TopologicalSpace N.subgroup := N.topology
  let : IsTopologicalGroup N.subgroup := N.topologicalGroup
  let : PolishSpace N.subgroup := N.polish
  let : MeasurableSpace N.subgroup := borel N.subgroup
  let : BorelSpace N.subgroup := ⟨rfl⟩
  let : MulAction N.subgroup G := rightCosetAction N.subgroup.subtype
  let : ContinuousSMul N.subgroup G :=
    ⟨continuous_rightCosetAction_smul N.subgroup.subtype N.continuous_inclusion⟩
  let F : Setoid H := ⟨fun y z ↦ (y, z) ∈ relation M.subgroup, relation_equivalence M.subgroup⟩
  have hF : MeasurableSet {p : H × H | F.r p.1 p.2} :=
    M.borel_carrier.preimage (continuous_fst.inv.mul continuous_snd).measurable
  have hAct (x y : G) : (∃ n : N.subgroup, n • x = y) ↔ F.r (f x) (f y) := by
    have hOrbit : (∃ n : N.subgroup, n • x = y) ↔ (x, y) ∈ relation N.subgroup := by
      simpa only [N.subgroup.range_subtype] using rightCosetAction_orbit_iff N.subgroup.subtype x y
    exact hOrbit.trans (hRed x y)
  obtain ⟨_, s, hs, hInv⟩ := measurable_saturation_and_select_orbit F hF f hf hAct
  let C : Set H := {y | ∃ x, F.r (f x) y}
  let i : H → C := fun y ↦ ⟨y, hSurj y⟩
  have hi : Measurable i := measurable_id.subtype_mk
  let g := s ∘ i
  have hLeft (y : H) : (f (g y), y) ∈ relation M.subgroup := hInv (i y)
  refine ⟨g, hs.comp hi, hLeft, fun x ↦ (hRed _ _).mpr (hLeft (f x)), ?_⟩
  intro y z
  rw [hRed]
  exact ⟨fun h ↦ F.iseqv.trans (hLeft y) (F.iseqv.trans h (F.iseqv.symm (hLeft z))),
    fun h ↦ F.iseqv.trans (F.iseqv.symm (hLeft y)) (F.iseqv.trans h (hLeft z))⟩

private theorem cosetPointclasses_of_reduction (N : PolishSubgroup G) (M : PolishSubgroup H)
    (f : G → H) (hf : @Measurable G H (borel G) (borel H) f)
    (hRed : ∀ x y, (x, y) ∈ relation N.subgroup ↔ (f x, f y) ∈ relation M.subgroup)
    (α : CountableOrdinal) (hα : 1 ≤ α.val) :
    (IsSigma H α.val (M.subgroup : Set H) → IsSigma G α.val (N.subgroup : Set G)) ∧
    (IsPi H α.val (M.subgroup : Set H) → IsPi G α.val (N.subgroup : Set G)) ∧
    (IsDifferencePi H α.val (M.subgroup : Set H) → IsDifferencePi G α.val (N.subgroup : Set G)) := by
  obtain ⟨hSigma, hPi, hDiff⟩ := (theorem_polishable_complexity N).2.2.1 α hα
  refine ⟨fun h ↦ hSigma.mp ?_, fun h ↦ hPi.mp ?_, fun h ↦ hDiff.mp ?_⟩
  · exact PotentialComplexity.sigma_of_measurable_reduction α.val _ _
      ((isSigma_relation_iff M.subgroup _).mpr h) f hf hRed
  · exact PotentialComplexity.pi_of_measurable_reduction α.val _ _
      ((isPi_relation_iff M.subgroup _).mpr h) f hf hRed
  · exact PotentialComplexity.differencePi_of_measurable_reduction α.val _ _
      ((isDifferencePi_relation_iff M.subgroup _).mpr h) f hf hRed

/-- Corollary 7.1 for additive, multiplicative and first-difference classes of
every positive countable index. Class-surjectivity gives the three converses. -/
-- @node: thm:cor-coset-bijection
theorem cor_coset_bijection (N : PolishSubgroup G) (M : PolishSubgroup H) (f : G → H)
    (hf : @Measurable G H (borel G) (borel H) f)
    (hRed : ∀ x y, (x, y) ∈ relation N.subgroup ↔ (f x, f y) ∈ relation M.subgroup)
    (α : CountableOrdinal) (hα : 1 ≤ α.val) :
    ((IsSigma H α.val (M.subgroup : Set H) → IsSigma G α.val (N.subgroup : Set G)) ∧
      (IsPi H α.val (M.subgroup : Set H) → IsPi G α.val (N.subgroup : Set G)) ∧
      (IsDifferencePi H α.val (M.subgroup : Set H) → IsDifferencePi G α.val (N.subgroup : Set G))) ∧
    ((∀ y, ∃ x, (f x, y) ∈ relation M.subgroup) →
      (IsSigma G α.val (N.subgroup : Set G) ↔ IsSigma H α.val (M.subgroup : Set H)) ∧
      (IsPi G α.val (N.subgroup : Set G) ↔ IsPi H α.val (M.subgroup : Set H)) ∧
      (IsDifferencePi G α.val (N.subgroup : Set G) ↔ IsDifferencePi H α.val (M.subgroup : Set H))) := by
  have hForward := cosetPointclasses_of_reduction N M f hf hRed α hα
  refine ⟨hForward, fun hSurj ↦ ?_⟩
  obtain ⟨g, hg, _, _, hgRed⟩ := classwise_inverse_lift N M f hf hRed hSurj
  obtain ⟨hSigma, hPi, hDiff⟩ := cosetPointclasses_of_reduction M N g hg hgRed α hα
  exact ⟨⟨hSigma, hForward.1⟩, ⟨hPi, hForward.2.1⟩, ⟨hDiff, hForward.2.2⟩⟩

end Papers.ComplexityPolishSubgroups20261115
