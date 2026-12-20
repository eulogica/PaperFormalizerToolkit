module

public import Papers.DixmierSpectra260926319v2.Certificate.CHQuotientStage
public import Papers.DixmierSpectra260926319v2.Certificate.CountableClasswiseCoreUnion
public import Papers.DixmierSpectra260926319v2.Certificate.CountableEssentiallyHyperfiniteUnion

/-!
# The two union cores of a countable history

The coherent classwise maps glue on the actual countable unions.
Pullbacks of each earlier section event to the union cores match,
because each point already lies in a stage at which that match holds.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  {T : ℕ → Type*} [∀ n, MeasurableSpace (T n)] [∀ n, StandardBorelSpace (T n)]

/-- The essentially hyperfinite union cores, their classwise equivalence,
and the matching identity for the restriction of every earlier section
event to the union cores. -/
theorem exists_CHLimitUnionCores
    (stages : ∀ n, CHQuotientStage (T := T n) P R)
    (compatible : ∀ m n, m ≤ n → CHStageExtension (stages m) (stages n)) :
    let H := fun n => (stages n).left.core
    let K := fun n => (stages n).right.core
    MeasurableSet (⋃ n, H n) ∧ MeasurableSet (⋃ n, K n) ∧
    EssentiallyHyperfinitePiece P (⋃ n, H n) ∧ EssentiallyHyperfinitePiece R (⋃ n, K n) ∧
    ∃ E : ClasswiseBorelPieceEquivalence P R (⋃ n, H n) (⋃ n, K n),
      (∀ n (x : H n), E.quotientEquiv (Set.inclusion (subset_iUnion H n) x) =
        Set.inclusion (subset_iUnion K n) ((stages n).coreEquiv.quotientEquiv x)) ∧
      (∀ n (y : K n), E.quotientEquiv.symm (Set.inclusion (subset_iUnion K n) y) =
        Set.inclusion (subset_iUnion H n) ((stages n).coreEquiv.quotientEquiv.symm y)) ∧
      ∀ n (B : Set (H n)), MeasurableSet B →
        E.quotientEquiv '' ((Subtype.val : (⋃ n, H n : Set (Quotient P.relation)) → _) ⁻¹'
          (stages n).left.sectionEvent B) =
        (Subtype.val : (⋃ n, K n : Set (Quotient R.relation)) → _) ⁻¹'
          (stages n).right.sectionEvent ((stages n).coreEquiv.quotientEquiv '' B) := by
  let H := fun n => (stages n).left.core
  let K := fun n => (stages n).right.core
  have hH (n : ℕ) : MeasurableSet (H n) := (stages n).left.measurable_core
  have hK (n : ℕ) : MeasurableSet (K n) := (stages n).right.measurable_core
  have hMonoH : Monotone H := by
    intro m n h
    exact (compatible m n h).left_le
  have hMonoK : Monotone K := by
    intro m n h
    exact (compatible m n h).right_le
  obtain ⟨E, hForward, hInverse⟩ := ClasswiseBorelPieceEquivalence.exists_iUnion
    hMonoH hMonoK hH hK (fun n => (stages n).coreEquiv)
    (fun m n hmn => (compatible m n hmn).coreExtends)
  refine ⟨MeasurableSet.iUnion hH, MeasurableSet.iUnion hK,
    EssentiallyHyperfinitePiece.iUnion_nat H hH (fun n => (stages n).left.essentiallyHyperfinite_core),
    EssentiallyHyperfinitePiece.iUnion_nat K hK (fun n => (stages n).right.essentiallyHyperfinite_core),
    E, hForward, hInverse, ?_⟩
  intro n B hB
  let D₀ := (stages n).left.sectionEvent B
  let D₁ := (stages n).right.sectionEvent ((stages n).coreEquiv.quotientEquiv '' B)
  have hCorrespondence (x : (⋃ n, H n : Set (Quotient P.relation))) :
      x.val ∈ D₀ ↔ (E.quotientEquiv x).val ∈ D₁ := by
    obtain ⟨m, hm⟩ := mem_iUnion.mp x.property
    let k := max n m
    let z : H k := ⟨x.val, hMonoH (Nat.le_max_right n m) hm⟩
    have he : E.quotientEquiv x =
        Set.inclusion (subset_iUnion K k) ((stages k).coreEquiv.quotientEquiv z) :=
      hForward k z
    have hCore := (compatible n k (Nat.le_max_left n m)).core_matching B hB
    change (stages k).coreEquiv.quotientEquiv '' ((Subtype.val : H k → _) ⁻¹' D₀) =
      (Subtype.val : K k → _) ⁻¹' D₁ at hCore
    rw [he]
    change z.val ∈ D₀ ↔ ((stages k).coreEquiv.quotientEquiv z).val ∈ D₁
    constructor
    · intro hz
      have hImg : (stages k).coreEquiv.quotientEquiv z ∈
          (stages k).coreEquiv.quotientEquiv '' ((Subtype.val : H k → _) ⁻¹' D₀) :=
        ⟨z, hz, rfl⟩
      change (stages k).coreEquiv.quotientEquiv z ∈ ((Subtype.val : K k → _) ⁻¹' D₁)
      rw [← hCore]
      exact hImg
    · intro hy
      change (stages k).coreEquiv.quotientEquiv z ∈ ((Subtype.val : K k → _) ⁻¹' D₁) at hy
      have hImg : (stages k).coreEquiv.quotientEquiv z ∈
          (stages k).coreEquiv.quotientEquiv '' ((Subtype.val : H k → _) ⁻¹' D₀) :=
        hCore.symm ▸ hy
      obtain ⟨u, hu, heq⟩ := hImg
      exact (stages k).coreEquiv.quotientEquiv.injective heq ▸ hu
  change E.quotientEquiv '' ((Subtype.val : (⋃ n, H n : Set (Quotient P.relation)) → _) ⁻¹' D₀) =
    (Subtype.val : (⋃ n, K n : Set (Quotient R.relation)) → _) ⁻¹' D₁
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hCorrespondence x).mp hx
  · intro hy
    refine ⟨E.quotientEquiv.symm y, (hCorrespondence (E.quotientEquiv.symm y)).mpr ?_,
      E.quotientEquiv.apply_symm_apply y⟩
    change y.val ∈ D₁ at hy
    simpa only [MeasurableEquiv.apply_symm_apply] using hy

end Papers.DixmierSpectra260926319v2.Certificate
