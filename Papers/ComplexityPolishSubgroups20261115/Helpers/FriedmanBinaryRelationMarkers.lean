module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.FriedmanBoundednessStatement
public import Mathlib.Logic.Equiv.Set

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.FriedmanBinaryRelation

open Set Function

universe u v

/-- A permutation isomorphism of Boolean binary relations on a fixed vertex type. -/
def Isomorphic {V : Type u} (R S : V → V → Bool) : Prop :=
  ∃ e : Equiv.Perm V, ∀ x y, R x y = S (e x) (e y)

/-- Rename the vertices by an enumeration which is fixed for the whole code space. -/
def reindex {V : Type u} (e : V ≃ ℕ) (R : V → V → Bool) : BinaryRelationCode :=
  fun p ↦ R (e.symm p.1) (e.symm p.2)

theorem binaryRelationIsomorphic_reindex_iff {V : Type u} (e : V ≃ ℕ)
    (R S : V → V → Bool) :
    BinaryRelationIsomorphic (reindex e R) (reindex e S) ↔ Isomorphic R S := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨(e.trans σ).trans e.symm, fun x y ↦ ?_⟩
    simpa only [reindex, Equiv.trans_apply, Equiv.symm_apply_apply] using hσ (e x) (e y)
  · rintro ⟨σ, hσ⟩
    refine ⟨(e.symm.trans σ).trans e, fun i j ↦ ?_⟩
    simpa only [reindex, Equiv.trans_apply, Equiv.symm_apply_apply] using hσ (e.symm i) (e.symm j)

theorem continuous_reindex {X : Type v} [TopologicalSpace X] {V : Type u}
    (e : V ≃ ℕ) (R : X → V → V → Bool)
    (hR : ∀ x y : V, Continuous (fun z ↦ R z x y)) :
    Continuous (fun z ↦ reindex e (R z)) :=
  continuous_pi fun p ↦ hR (e.symm p.1) (e.symm p.2)

/-- An invariant image of an injection inherits the given permutation. -/
noncomputable def restrictRange {A : Type v} {V : Type u} (f : A → V) (hf : Injective f)
    (e : Equiv.Perm V) (h : ∀ v, v ∈ range f ↔ e v ∈ range f) : Equiv.Perm A :=
  ((Equiv.ofInjective f hf).trans (e.subtypeEquiv h)).trans (Equiv.ofInjective f hf).symm

theorem restrictRange_apply {A : Type v} {V : Type u} (f : A → V) (hf : Injective f)
    (e : Equiv.Perm V) (h : ∀ v, v ∈ range f ↔ e v ∈ range f) (a : A) :
    f (restrictRange f hf e h a) = e (f a) := by
  let g := Equiv.ofInjective f hf
  exact congrArg Subtype.val (g.apply_symm_apply (e.subtypeEquiv h (g a)))

/-- Loops identify the ordered markers. A proper vertex points to its color marker,
and the original Boolean relation is retained on the proper vertices. -/
def withMarkers {V : Type u} (color : V → ℕ) (R : V → V → Bool) :
    (ℕ ⊕ V) → (ℕ ⊕ V) → Bool
  | .inl i, .inl j => decide (i ≤ j)
  | .inl _, .inr _ => false
  | .inr v, .inl j => decide (color v = j)
  | .inr v, .inr w => R v w

private theorem mem_range_inl_iff_loop {V : Type u} (color : V → ℕ) (R : V → V → Bool)
    (hR : ∀ v, R v v = false) (z : ℕ ⊕ V) :
    z ∈ range (Sum.inl : ℕ → ℕ ⊕ V) ↔ withMarkers color R z z = true := by
  cases z <;> simp [withMarkers, hR]

private theorem mem_range_inr_iff_no_loop {V : Type u} (color : V → ℕ) (R : V → V → Bool)
    (hR : ∀ v, R v v = false) (z : ℕ ⊕ V) :
    z ∈ range (Sum.inr : V → ℕ ⊕ V) ↔ withMarkers color R z z = false := by
  cases z <;> simp [withMarkers, hR]

private theorem natPerm_eq_of_preserves_le (e : Equiv.Perm ℕ)
    (h : ∀ i j, i ≤ j ↔ e i ≤ e j) (i : ℕ) : e i = i := by
  have hMono : StrictMono e := fun i j hij ↦
    lt_of_le_of_ne ((h i j).mp hij.le) (e.injective.ne hij.ne)
  have hInv : StrictMono e.symm := by
    intro i j hij
    have hle : e.symm i ≤ e.symm j := (h (e.symm i) (e.symm j)).mpr
      (by simpa only [Equiv.apply_symm_apply] using hij.le)
    exact lt_of_le_of_ne hle (e.symm.injective.ne hij.ne)
  have hlower : i ≤ e i := by
    have hstep := hMono.add_le_nat i 0
    rw [Nat.add_zero] at hstep
    omega
  have hupper : e i ≤ i := by
    have hstep := hInv.add_le_nat (e i) 0
    rw [Nat.add_zero, Equiv.symm_apply_apply] at hstep
    omega
  exact hupper.antisymm hlower

/-- The markers remove the color labels from the signature while retaining
exactly color-preserving isomorphism on the proper vertices. -/
theorem withMarkers_isomorphic_iff {V : Type u} (color : V → ℕ) (R S : V → V → Bool)
    (hR : ∀ v, R v v = false) (hS : ∀ v, S v v = false) :
    Isomorphic (withMarkers color R) (withMarkers color S) ↔
      ∃ e : Equiv.Perm V, (∀ v, color v = color (e v)) ∧ ∀ v w, R v w = S (e v) (e w) := by
  constructor
  · rintro ⟨e, he⟩
    have hL (z : ℕ ⊕ V) : z ∈ range (Sum.inl : ℕ → ℕ ⊕ V) ↔
        e z ∈ range (Sum.inl : ℕ → ℕ ⊕ V) := by
      rw [mem_range_inl_iff_loop color R hR, mem_range_inl_iff_loop color S hS, he z z]
    have hN (z : ℕ ⊕ V) : z ∈ range (Sum.inr : V → ℕ ⊕ V) ↔
        e z ∈ range (Sum.inr : V → ℕ ⊕ V) := by
      rw [mem_range_inr_iff_no_loop color R hR, mem_range_inr_iff_no_loop color S hS, he z z]
    let eL := restrictRange Sum.inl Sum.inl_injective e hL
    let eV := restrictRange Sum.inr Sum.inr_injective e hN
    have hEL (i : ℕ) : e (.inl i) = .inl (eL i) :=
      (restrictRange_apply Sum.inl Sum.inl_injective e hL i).symm
    have hEV (v : V) : e (.inr v) = .inr (eV v) :=
      (restrictRange_apply Sum.inr Sum.inr_injective e hN v).symm
    have hLE (i j : ℕ) : i ≤ j ↔ eL i ≤ eL j := by
      have h := he (.inl i) (.inl j)
      rw [hEL, hEL] at h
      change decide (i ≤ j) = decide (eL i ≤ eL j) at h
      simp only [decide_eq_decide] at h
      exact h
    have hFixed (i : ℕ) : e (.inl i) = .inl i :=
      (hEL i).trans (congrArg Sum.inl (natPerm_eq_of_preserves_le eL hLE i))
    refine ⟨eV, ?_, ?_⟩
    · intro v
      have h := he (.inr v) (.inl (color v))
      rw [hEV, hFixed] at h
      change decide (color v = color v) = decide (color (eV v) = color v) at h
      simpa only [decide_true, true_eq_decide_iff, eq_comm] using h
    · intro v w
      have h := he (.inr v) (.inr w)
      rw [hEV, hEV] at h
      exact h
  · rintro ⟨e, hColor, hEdge⟩
    refine ⟨Equiv.sumCongr (Equiv.refl ℕ) e, fun x y ↦ ?_⟩
    rcases x with i | v <;> rcases y with j | w
    · rfl
    · rfl
    · exact congrArg (fun a : ℕ ↦ decide (a = j)) (hColor v)
    · exact hEdge v w

theorem continuous_withMarkers_of_coordinates {X : Type v} [TopologicalSpace X] {V : Type u}
    (color : V → ℕ) (R : X → V → V → Bool)
    (hR : ∀ v w, Continuous (fun x ↦ R x v w)) (i j : ℕ ⊕ V) :
    Continuous (fun x ↦ withMarkers color (R x) i j) := by
  rcases i with i | v <;> rcases j with j | w
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact hR v w

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.FriedmanBinaryRelation
