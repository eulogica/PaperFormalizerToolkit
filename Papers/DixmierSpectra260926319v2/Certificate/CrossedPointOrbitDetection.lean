module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Topology.UrysohnsLemma

/-!
# Orbit detection from the regular point diagonal formulas

The reverse implication of Proposition `prop:point-representations` uses
the restriction of an intertwiner to the continuous-function operators.
The operators enter through the regular diagonal formula in Hilbert-basis
coordinates.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

variable {Γ X H : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Coordinate form of the regular action of the continuous functions at the point `x`. -/
def RegularPointDiagonalFormula (b : HilbertBasis Γ ℂ H) (x : X)
    (D : C(X, ℂ) → (H →L[ℂ] H)) : Prop :=
  ∀ (f : C(X, ℂ)) (v : H) (t : Γ), b.repr (D f v) t = f (t • x) * b.repr v t

private theorem regularPointDiagonal_identity_eigenvector
    (b : HilbertBasis Γ ℂ H) (x : X) (D : C(X, ℂ) → (H →L[ℂ] H))
    (hD : RegularPointDiagonalFormula b x D) (f : C(X, ℂ)) :
    D f (b (1 : Γ)) = f x • b (1 : Γ) := by
  classical
  apply b.repr.injective
  apply lp.ext
  funext t
  change b.repr (D f (b (1 : Γ))) t = b.repr (f x • b (1 : Γ)) t
  calc
    b.repr (D f (b (1 : Γ))) t = f (t • x) * b.repr (b (1 : Γ)) t :=
      hD f (b (1 : Γ)) t
    _ = f x * b.repr (b (1 : Γ)) t := by
      by_cases ht : t = 1
      · subst t
        rw [one_smul]
      · have hzero : b.repr (b (1 : Γ)) t = 0 := by
          rw [b.repr_self]
          exact lp.single_apply_ne (E := fun _ : Γ => ℂ) 2 (1 : Γ) (1 : ℂ) ht
        simp only [hzero, mul_zero]
    _ = b.repr (f x • b (1 : Γ)) t := by
      have h := congrArg (fun w : lp (fun _ : Γ => ℂ) 2 => w t)
        (map_smul b.repr (f x) (b (1 : Γ)))
      exact h.symm

/-- A unitary intertwiner of the regular continuous-function operators detects the point orbit. -/
theorem mem_orbit_of_regularPointDiagonalIntertwiner
    (b : HilbertBasis Γ ℂ H) (x y : X)
    (Dₓ Dᵧ : C(X, ℂ) → (H →L[ℂ] H))
    (hDₓ : RegularPointDiagonalFormula b x Dₓ) (hDᵧ : RegularPointDiagonalFormula b y Dᵧ)
    (W : H ≃ₗᵢ[ℂ] H)
    (hW : ∀ (f : C(X, ℂ)) (v : H), W (Dₓ f v) = Dᵧ f (W v))
    (hsep : ∀ a b : X, (∀ f : C(X, ℂ), f a = f b) → a = b) :
    y ∈ MulAction.orbit Γ x := by
  classical
  let v : H := W (b (1 : Γ))
  have hv : v ≠ 0 := by
    intro hz
    exact b.orthonormal.ne_zero (1 : Γ) (W.map_eq_zero_iff.mp hz)
  have hEigen (f : C(X, ℂ)) : Dᵧ f v = f x • v := calc
    Dᵧ f v = W (Dₓ f (b (1 : Γ))) := (hW f (b (1 : Γ))).symm
    _ = f x • v := by rw [regularPointDiagonal_identity_eigenvector b x Dₓ hDₓ f, map_smul]
  have hCoord : ∃ t : Γ, b.repr v t ≠ 0 := by
    by_contra hall
    have hzero : b.repr v = 0 := by
      apply lp.ext
      funext t
      have hz : b.repr v t = 0 := by
        by_contra hne
        exact hall ⟨t, hne⟩
      simpa only [lp.coeFn_zero, Pi.zero_apply] using hz
    exact hv (b.repr.map_eq_zero_iff.mp hzero)
  obtain ⟨t, ht⟩ := hCoord
  have hOrbit : t • y = x := by
    apply hsep
    intro f
    apply mul_right_cancel₀ ht
    calc
      f (t • y) * b.repr v t = b.repr (Dᵧ f v) t := (hDᵧ f v t).symm
      _ = f x * b.repr v t := by
        rw [hEigen f, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  refine MulAction.mem_orbit_iff.mpr ⟨t⁻¹, ?_⟩
  rw [← hOrbit, inv_smul_smul]

/-- The point-separation premise follows from Urysohn separation on the base space. -/
theorem eq_of_all_complexContinuousMap_apply_eq [T1Space X] [NormalSpace X]
    (a b : X) (heq : ∀ f : C(X, ℂ), f a = f b) : a = b := by
  classical
  by_contra hne
  have hd : Disjoint ({a} : Set X) {b} := by
    apply Set.disjoint_left.mpr
    intro z hza hzb
    exact hne ((Set.mem_singleton_iff.mp hza).symm.trans (Set.mem_singleton_iff.mp hzb))
  obtain ⟨f, hf0, hf1, _⟩ :=
    exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_singleton hd
  let fℂ : C(X, ℂ) := ⟨fun z ↦ (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hfA : f a = 0 := hf0 (Set.mem_singleton a)
  have hfB : f b = 1 := hf1 (Set.mem_singleton b)
  have hfℂ : (f a : ℂ) = (f b : ℂ) := heq fℂ
  have h := Complex.ofReal_injective hfℂ
  rw [hfA, hfB] at h
  exact zero_ne_one h

/-- The reverse orbit implication on a normal T₁ base, including the compact model. -/
theorem mem_orbit_of_regularPointDiagonalIntertwiner_of_normalSpace
    [T1Space X] [NormalSpace X] (b : HilbertBasis Γ ℂ H) (x y : X)
    (Dₓ Dᵧ : C(X, ℂ) → (H →L[ℂ] H))
    (hDₓ : RegularPointDiagonalFormula b x Dₓ) (hDᵧ : RegularPointDiagonalFormula b y Dᵧ)
    (W : H ≃ₗᵢ[ℂ] H)
    (hW : ∀ (f : C(X, ℂ)) (v : H), W (Dₓ f v) = Dᵧ f (W v)) :
    y ∈ MulAction.orbit Γ x :=
  mem_orbit_of_regularPointDiagonalIntertwiner b x y Dₓ Dᵧ hDₓ hDᵧ W hW
    eq_of_all_complexContinuousMap_apply_eq

end Papers.DixmierSpectra260926319v2.Certificate
