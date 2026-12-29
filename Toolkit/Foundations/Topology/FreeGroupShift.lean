module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.GroupTheory.SemidirectProduct
public import Toolkit.Foundations.Topology.FeldmanMoore

/-!
# The shift of the free group on two generators is universal

Every Borel equivalence relation with countable classes on a standard Borel space admits an
injective Borel reduction to the orbit relation of the shift action of the free group F₂ on the
functions from F₂ to {0, 1} (R. Dougherty, S. Jackson and A. S. Kechris, *The structure of
hyperfinite Borel equivalence relations*, Trans. Amer. Math. Soc. 341 (1994), Proposition 1.8).

By the Feldman–Moore theorem, the relation is the orbit relation of a Borel action of a countable
group Γ. Let L = Γ × ℤ. A point x is coded by a function on L: in the row of γ, write at the
positions 0, 1, 2, … the digit 1 and then the digits of a code of γ⁻¹x, and write 0 at the negative
positions. A translation of L that maps one code to another does not move ℤ, because every row
begins with its first digit 1 at the position 0. So such a translation comes from Γ. Finally, the
group F₂ has a homomorphism to a semidirect product of a free group of infinite rank and ℤ whose
image contains the free factor, and L is a quotient of this factor. This transfers the code to F₂.
-/

@[expose] public section

open Set

namespace Toolkit.Foundations.Topology

namespace FreeGroupShift

/-- The automorphisms of the free group on ℤ that [translate the generators](goal). -/
def translation : Multiplicative ℤ →* MulAut (FreeGroup ℤ) where
  toFun n := FreeGroup.freeGroupCongr (Equiv.addLeft n.toAdd)
  map_one' := by
    ext x
    simp
  map_mul' m n := by
    ext x
    simp [FreeGroup.map.comp, Function.comp_def]

/-- The semidirect product of the free group on ℤ and the group of translations. -/
abbrev Extension := SemidirectProduct (FreeGroup ℤ) (Multiplicative ℤ) translation

/-- The homomorphism from the free group on two generators that maps the first generator to the
generator 0 of the free group on ℤ and the second one to the translation by 1. -/
def toExtension : FreeGroup (Fin 2) →* Extension :=
  FreeGroup.lift ![SemidirectProduct.inl (FreeGroup.of 0),
    SemidirectProduct.inr (Multiplicative.ofAdd 1)]

/-- [Every element of the free group on ℤ is in the image of F₂](goal). -/
lemma exists_toExtension_eq_inl (w : FreeGroup ℤ) :
    ∃ g, toExtension g = SemidirectProduct.inl w := by
  have h0 : toExtension (FreeGroup.of 0) = SemidirectProduct.inl (FreeGroup.of 0) := by
    simp [toExtension]
  have h1 : toExtension (FreeGroup.of 1) = SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
    simp [toExtension]
  have hgen (n : ℤ) : ∃ g, toExtension g = SemidirectProduct.inl (FreeGroup.of n) := by
    refine ⟨FreeGroup.of 1 ^ n * FreeGroup.of 0 * (FreeGroup.of 1 ^ n)⁻¹, ?_⟩
    rw [map_mul, map_mul, map_inv, map_zpow, h0, h1, ← map_zpow, ← map_inv,
      ← SemidirectProduct.inl_aut]
    congr 1
    simp [translation, ← ofAdd_zsmul]
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨1, by simp⟩
  | of n => exact hgen n
  | inv_of n _ =>
    obtain ⟨g, hg⟩ := hgen n
    exact ⟨g⁻¹, by rw [map_inv, hg, map_inv]⟩
  | mul v w hv hw =>
    obtain ⟨g, hg⟩ := hv
    obtain ⟨h, hh⟩ := hw
    exact ⟨g * h, by rw [map_mul, hg, hh, map_mul]⟩

/-- The sequence u, preceded by the digit 1 at the position 0 and by the digit 0 at all negative
positions. -/
def row (u : ℕ → Bool) : ℤ → Bool
  | Int.ofNat 0 => true
  | Int.ofNat (n + 1) => u n
  | Int.negSucc _ => false

/-- [A translation that maps one row to another](hyp:h) [is trivial](goal). -/
lemma eq_zero_of_row_translate {u v : ℕ → Bool} {n : ℤ} (h : ∀ m, row u (m - n) = row v m) :
    n = 0 := by
  have hneg (w : ℕ → Bool) (m : ℤ) (hm : row w m = true) : 0 ≤ m := by
    cases m with
    | ofNat m => exact Int.natCast_nonneg m
    | negSucc m => exact absurd hm (by simp [row])
  have h1 := hneg v n (by rw [← h n, sub_self]; rfl)
  have h2 := hneg u (0 - n) (by rw [h 0]; rfl)
  omega

/-- [The row determines the sequence](goal). -/
lemma row_injective : Function.Injective row := by
  intro u v h
  funext n
  exact congrFun h (Int.ofNat (n + 1))

end FreeGroupShift

open FreeGroupShift

universe u

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

/-- **The shift of the free group on two generators is universal**: [every Borel equivalence
relation with countable classes](hyp:hE,hc) on a standard Borel space [has an injective Borel
reduction to the orbit relation of the shift of F₂ on two symbols](goal). -/
theorem exists_injective_reduction_freeGroup_shift (E : Setoid X)
    (hE : MeasurableSet {p : X × X | E p.1 p.2}) (hc : ∀ x, {y | E x y}.Countable) :
    ∃ θ : X → FreeGroup (Fin 2) → Bool, Measurable θ ∧ Function.Injective θ ∧
      ∀ x y, E x y ↔ ∃ g, (fun h ↦ θ x (g⁻¹ * h)) = θ y := by
  classical
  obtain ⟨φ, hφ, hφE⟩ := exists_freeGroup_action_of_countable_classes E hE hc
  obtain ⟨f, hf, hfinj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  have hcount : Countable (FreeGroup ℕ) :=
    Function.Surjective.countable (f := FreeGroup.mk (α := ℕ)) Quot.mk_surjective
  have hcount' : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  -- A homomorphism from the free group on ℤ onto the product.
  obtain ⟨e, he⟩ := exists_surjective_nat (FreeGroup ℕ × Multiplicative ℤ)
  let q : FreeGroup ℤ →* FreeGroup ℕ × Multiplicative ℤ := FreeGroup.lift fun n ↦ e n.toNat
  have hq : Function.Surjective q := by
    intro l
    obtain ⟨n, hn⟩ := he l
    refine ⟨FreeGroup.of (n : ℤ), ?_⟩
    simp only [q, FreeGroup.lift_apply_of, Int.toNat_natCast, hn]
  -- The code on the product, and the code on the free group on two generators.
  let c (x : X) (l : FreeGroup ℕ × Multiplicative ℤ) : Bool := row (f (φ l.1⁻¹ x)) l.2.toAdd
  let θ (x : X) (g : FreeGroup (Fin 2)) : Bool :=
    if (toExtension g).right = 1 then c x (q (toExtension g).left) else false
  have hθ (x : X) (g : FreeGroup (Fin 2)) (w : FreeGroup ℤ)
      (hg : toExtension g = SemidirectProduct.inl w) : θ x g = c x (q w) := by
    simp [θ, hg]
  have hshift (x y : X) (g : FreeGroup (Fin 2)) (w : FreeGroup ℤ)
      (hg : toExtension g = SemidirectProduct.inl w) :
      (fun h ↦ θ x (g⁻¹ * h)) = θ y ↔ ∀ l, c x ((q w)⁻¹ * l) = c y l := by
    constructor
    · intro h l
      obtain ⟨v, rfl⟩ := hq l
      obtain ⟨k, hk⟩ := exists_toExtension_eq_inl v
      have h1 := congrFun h k
      rw [hθ y k v hk, hθ x (g⁻¹ * k) (w⁻¹ * v) (by simp [hg, hk])] at h1
      simpa using h1
    · intro h
      funext k
      have h1 : toExtension (g⁻¹ * k) = SemidirectProduct.inl w⁻¹ * toExtension k := by
        rw [map_mul, map_inv, hg, map_inv]
      have hr : (toExtension (g⁻¹ * k)).right = (toExtension k).right := by
        rw [h1, SemidirectProduct.mul_right, SemidirectProduct.right_inl, one_mul]
      have hl : (toExtension (g⁻¹ * k)).left = w⁻¹ * (toExtension k).left := by
        rw [h1, SemidirectProduct.mul_left, SemidirectProduct.right_inl, SemidirectProduct.left_inl,
          map_one, MulAut.one_apply]
      by_cases hk : (toExtension k).right = 1
      · have h2 := h (q (toExtension k).left)
        have h3 : θ x (g⁻¹ * k) = c x (q (w⁻¹ * (toExtension k).left)) := by
          rw [← hl]
          exact if_pos (hr.trans hk)
        have h4 : θ y k = c y (q (toExtension k).left) := if_pos hk
        rw [h3, h4, map_mul, map_inv]
        exact h2
      · exact (if_neg fun h2 ↦ hk (hr.symm.trans h2)).trans (if_neg hk).symm
  -- A translation of the product that maps one code to another comes from the first factor.
  have hback (x y : X) (l : FreeGroup ℕ × Multiplicative ℤ)
      (h : ∀ k, c x (l⁻¹ * k) = c y k) : φ l.1 x = y := by
    have h1 (m : ℤ) : row (f (φ l.1 x)) (m - l.2.toAdd) = row (f y) m := by
      have h2 := h (1, Multiplicative.ofAdd m)
      simp only [c, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, mul_one, inv_inv,
        inv_one, map_one, Equiv.Perm.one_apply, toAdd_mul, toAdd_inv, toAdd_ofAdd] at h2
      rw [← h2]
      congr 1
      ring
    have h2 := eq_zero_of_row_translate h1
    refine hfinj (row_injective (funext fun m ↦ ?_))
    rw [← h1 m, h2, sub_zero]
  have hE' (x y : X) : E x y ↔ ∃ g, (fun h ↦ θ x (g⁻¹ * h)) = θ y := by
    constructor
    · intro h
      obtain ⟨γ, rfl⟩ := (hφE x y).mp h
      obtain ⟨w, hw⟩ := hq (γ, 1)
      obtain ⟨g, hg⟩ := exists_toExtension_eq_inl w
      refine ⟨g, (hshift _ _ g w hg).mpr fun l ↦ ?_⟩
      have h1 : ((γ, (1 : Multiplicative ℤ))⁻¹ * l).1⁻¹ = l.1⁻¹ * γ := by simp
      have h2 : ((γ, (1 : Multiplicative ℤ))⁻¹ * l).2 = l.2 := by simp
      simp only [hw, c, h1, h2, map_mul, Equiv.Perm.mul_apply]
    · rintro ⟨g, hg⟩
      have h1 : θ y 1 = true := by
        rw [hθ y 1 1 (by simp)]
        simp [c, row]
      have h2 : θ x g⁻¹ = true := by
        rw [← h1, ← hg]
        change θ x g⁻¹ = θ x (g⁻¹ * 1)
        rw [mul_one]
      have h3 : (toExtension g).right = 1 := by
        by_contra hne
        have h4 : (toExtension g⁻¹).right ≠ 1 := by simpa using hne
        rw [show θ x g⁻¹ = false from if_neg h4] at h2
        exact Bool.false_ne_true h2
      have h4 : toExtension g = SemidirectProduct.inl (toExtension g).left := by
        ext
        · simp
        · simp [h3]
      exact (hφE x y).mpr ⟨_, hback x y _ ((hshift x y g _ h4).mp hg)⟩
  refine ⟨θ, measurable_pi_iff.mpr fun g ↦ ?_, fun x y hxy ↦ ?_, hE'⟩
  · by_cases hg : (toExtension g).right = 1
    · simp only [θ, hg, if_true, c]
      have h1 : Measurable fun x ↦ f (φ (q (toExtension g).left).1⁻¹ x) := hf.comp (hφ _)
      cases (q (toExtension g).left).2.toAdd with
      | ofNat m =>
        cases m with
        | zero => exact measurable_const
        | succ m => exact (measurable_pi_apply m).comp h1
      | negSucc m => exact measurable_const
    · simp only [θ, hg, if_false]
      exact measurable_const
  · have h1 := hback x y 1 (by
      have h2 := (hshift x y 1 1 (by simp)).mp (by simpa using hxy)
      simpa using h2)
    simpa using h1

end Toolkit.Foundations.Topology
