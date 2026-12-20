module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Algebra
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Logic.Equiv.Nat
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Finsupp.SMul

/-! The algebraic hypotheses for the explicit Fraisse carriers. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.openClassical false
set_option warn.classDefReducibility false
open scoped Classical

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology

-- @node: layerQuotient_addCommGroup
/-- For [an Abelian group A](hyp:A), [a natural number p](hyp:p), and
[a layer index n](hyp:n), the successive torsion-layer quotient has
[an Abelian group structure](goal). -/
instance layerQuotient_addCommGroup (A : Type*) [AddCommGroup A] (p n : ℕ) :
    AddCommGroup (layerQuotient A p n) :=
  inferInstanceAs (AddCommGroup ((torsionLayer A p n) ⧸
    (torsionLayer A p (n + 1)).comap (torsionLayer A p n).subtype))

-- @node: torsionLayer_mem_iff
/-- [An element x belongs to the n-th p-torsion layer exactly when p times x is zero
and x is p to the power n minus one times some group element](goal). -/
lemma torsionLayer_mem_iff {A : Type*} [AddCommGroup A] (p n : ℕ) (x : A) :
    x ∈ torsionLayer A p n ↔ p • x = 0 ∧ ∃ y : A, p ^ (n - 1) • y = x := by
  rfl

-- @node: torsionLayer_mem_equiv
/-- For [an additive isomorphism e](hyp:e), [the image of x belongs to the n-th
p-torsion layer if and only if x does](goal). -/
lemma torsionLayer_mem_equiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (p n : ℕ) (x : A) :
    e x ∈ torsionLayer B p n ↔ x ∈ torsionLayer A p n := by
  simp only [torsionLayer_mem_iff]
  constructor
  · rintro ⟨hx, y, hy⟩
    refine ⟨e.injective (by simpa using hx), e.symm y, ?_⟩
    apply e.injective
    simpa using hy
  · rintro ⟨hx, y, rfl⟩
    exact ⟨by simp only [← map_nsmul, hx, map_zero],
      e y, by simp⟩

-- @node: torsionLayerEquiv
/-- [An additive isomorphism e between two Abelian groups](hyp:e), for
[a natural number p](hyp:p) and [a layer index n](hyp:n), restricts to
[an additive isomorphism between their n-th p-torsion layers](goal). -/
def torsionLayerEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (p n : ℕ) : torsionLayer A p n ≃+ torsionLayer B p n where
  toFun x := ⟨e x, (torsionLayer_mem_equiv e p n x).mpr x.property⟩
  invFun y := ⟨e.symm y, (torsionLayer_mem_equiv e.symm p n y).mpr y.property⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_add' x y := by ext; simp

-- @node: layerQuotientEquiv
/-- [An additive isomorphism e between two Abelian groups](hyp:e), for
[a natural number p](hyp:p) and [a layer index n](hyp:n), induces
[an additive isomorphism between their successive p-torsion-layer quotients](goal). -/
def layerQuotientEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (p n : ℕ) : layerQuotient A p n ≃+ layerQuotient B p n := by
  apply QuotientAddGroup.congr _ _ (torsionLayerEquiv e p n)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (torsionLayer_mem_equiv e p (n + 1) x).mpr hx
  · intro hy
    refine ⟨(torsionLayerEquiv e p n).symm y, ?_, by simp⟩
    exact (torsionLayer_mem_equiv e.symm p (n + 1) y).mpr hy

-- @node: torsionLayer_mem_prod
/-- [A pair belongs to the n-th p-torsion layer of a product group exactly when
each coordinate belongs to the corresponding layer of its own group](goal). -/
lemma torsionLayer_mem_prod {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (p n : ℕ) (x : A × B) :
    x ∈ torsionLayer (A × B) p n ↔
      x.1 ∈ torsionLayer A p n ∧ x.2 ∈ torsionLayer B p n := by
  simp only [torsionLayer_mem_iff]
  constructor
  · rintro ⟨hx, y, hy⟩
    exact ⟨⟨congrArg Prod.fst hx, y.1, congrArg Prod.fst hy⟩,
      ⟨congrArg Prod.snd hx, y.2, congrArg Prod.snd hy⟩⟩
  · rintro ⟨⟨h₁, y, hy⟩, ⟨h₂, z, hz⟩⟩
    exact ⟨Prod.ext h₁ h₂, (y, z), Prod.ext hy hz⟩

-- @node: torsionLayerProdEquiv
/-- For [an Abelian group A](hyp:A), [an Abelian group B](hyp:B),
[a natural number p](hyp:p), and [a layer index n](hyp:n), coordinate extraction gives
[an additive isomorphism from the n-th p-torsion layer of their product to the product
of their n-th p-torsion layers](goal). -/
def torsionLayerProdEquiv (A B : Type*) [AddCommGroup A] [AddCommGroup B]
    (p n : ℕ) :
    torsionLayer (A × B) p n ≃+ (torsionLayer A p n × torsionLayer B p n) where
  toFun x := (⟨x.val.1, ((torsionLayer_mem_prod p n x.val).mp x.property).1⟩,
    ⟨x.val.2, ((torsionLayer_mem_prod p n x.val).mp x.property).2⟩)
  invFun y := ⟨(y.1, y.2), (torsionLayer_mem_prod p n _).mpr ⟨y.1.property, y.2.property⟩⟩
  left_inv x := rfl
  right_inv y := rfl
  map_add' x y := rfl

-- @node: layerQuotientProdEquiv
/-- For [an Abelian group A](hyp:A), [an Abelian group B](hyp:B),
[a natural number p](hyp:p), and [a layer index n](hyp:n), there is
[an additive isomorphism from the successive torsion-layer quotient of their product
to the product of their successive torsion-layer quotients](goal). -/
def layerQuotientProdEquiv (A B : Type*) [AddCommGroup A] [AddCommGroup B]
    (p n : ℕ) :
    layerQuotient (A × B) p n ≃+ (layerQuotient A p n × layerQuotient B p n) := by
  let S := (torsionLayer A p (n + 1)).comap (torsionLayer A p n).subtype
  let T := (torsionLayer B p (n + 1)).comap (torsionLayer B p n).subtype
  refine (QuotientAddGroup.congr _ (S.prod T) (torsionLayerProdEquiv A B p n) ?_).trans
    (QuotientAddGroup.prodAddEquiv S T)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (torsionLayer_mem_prod p (n + 1) x.val).mp hx
  · intro hy
    refine ⟨(torsionLayerProdEquiv A B p n).symm y, ?_, by simp⟩
    exact (torsionLayer_mem_prod p (n + 1) _).mpr hy

-- @node: gammaProdEquiv
/-- For [an exponent parameter N](hyp:N), this is
[an additive isomorphism from the explicit group Gamma N to its square](goal). -/
noncomputable def gammaProdEquiv (N : ℕ) :
    gammaFraisse N ≃+ (gammaFraisse N × gammaFraisse N) := by
  cases N with
  | zero =>
    exact (Finsupp.domCongr (Equiv.natSumNatEquivNat.symm)).trans
      Finsupp.sumFinsuppAddEquivProdFinsupp
  | succ N =>
    exact (Finsupp.domCongr (Equiv.natSumNatEquivNat.symm)).trans
      Finsupp.sumFinsuppAddEquivProdFinsupp

-- @node: pruferMultiplicity_zero_or_top_of_prodEquiv
/-- If [an Abelian group is additively isomorphic to its square via e](hyp:e), then
[its Prüfer multiplicity at every pair of indices p and n is either zero or infinite](goal). -/
lemma pruferMultiplicity_zero_or_top_of_prodEquiv {A : Type*} [AddCommGroup A]
    (e : A ≃+ (A × A)) (p n : ℕ) :
    pruferMultiplicity A p n = 0 ∨ pruferMultiplicity A p n = ⊤ := by
  classical
  by_cases hpn : p.Prime ∧ 1 ≤ n
  · rw [pruferMultiplicity, if_pos hpn]
    by_cases hf : Finite (layerQuotient A p n)
    · have : Finite (layerQuotient A p n) := hf
      let E := (layerQuotientEquiv e p n).trans (layerQuotientProdEquiv A A p n)
      have hc : Nat.card (layerQuotient A p n) =
          Nat.card (layerQuotient A p n) * Nat.card (layerQuotient A p n) :=
        (Nat.card_congr E.toEquiv).trans (Nat.card_prod _ _)
      have hp : 0 < Nat.card (layerQuotient A p n) := Nat.card_pos
      have hcard : Nat.card (layerQuotient A p n) = 1 := by nlinarith
      exact Or.inl (by simp [hf, hcard])
    · exact Or.inr (by simp [hf])
  · exact Or.inl (by simp [pruferMultiplicity, hpn])

-- @node: gamma_unboundedExponent
/-- [No positive integer annihilates every element of Gamma zero](goal). -/
lemma gamma_unboundedExponent : ¬AddMonoid.ExponentExists (gammaFraisse 0) := by
  rintro ⟨n, hn, h⟩
  change ∀ f : ℕ →₀ AddCircle (1 : ℚ), n • f = 0 at h
  let q : ℚ := ((n + 1 : ℕ) : ℚ)⁻¹
  let a : AddCircle (1 : ℚ) := (q : AddCircle (1 : ℚ))
  have ha : n • a = 0 := by
    have hx := congrArg (fun f : ℕ →₀ AddCircle (1 : ℚ) ↦ f 0)
      (h (Finsupp.single 0 a))
    simpa using hx
  have ho : addOrderOf a = n + 1 := by
    calc
      addOrderOf a = q.den := by
        simpa only [Rat.cast_id, mul_one] using
          (AddCircle.addOrderOf_coe_rat (p := (1 : ℚ)) (q := q))
      _ = n + 1 := Rat.inv_natCast_den_of_pos (Nat.succ_pos n)
  have hd : n + 1 ∣ n := by
    rw [← ho]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr ha
  have := Nat.le_of_dvd hn hd
  omega

-- @node: gamma_boundedExponent
/-- If [N is at least two](hyp:hN), then [Gamma N has bounded exponent: some positive
integer annihilates all its elements](goal). -/
lemma gamma_boundedExponent (N : ℕ) (hN : 2 ≤ N) : BoundedExponent (gammaFraisse N) := by
  cases N with
  | zero => omega
  | succ N =>
    refine ⟨⟨N + 1, Nat.succ_pos _, ?_⟩⟩
    change ∀ f : ℕ →₀ ZMod (N + 1), (N + 1) • f = 0
    intro f
    apply Finsupp.ext
    intro i
    change (N + 1) • f i = 0
    simp [nsmul_eq_mul]

/-- [Gamma zero has no positive annihilator, while every Gamma N with N at least two
has bounded exponent and satisfies the exponent condition: every positive Prüfer
multiplicity is followed, at the same prime and an index at least as large, by an
infinite multiplicity](goal). -/
lemma gammaExponentHypotheses :
    (¬AddMonoid.ExponentExists (gammaFraisse 0)) ∧
    ∀ N : ℕ, 2 ≤ N → BoundedExponent (gammaFraisse N) ∧ exponentCondition (gammaFraisse N) :=
  by
    refine ⟨gamma_unboundedExponent, fun N hN ↦ ⟨gamma_boundedExponent N hN, ?_⟩⟩
    intro p hp n hn hpos
    refine ⟨n, le_rfl, ?_⟩
    rcases pruferMultiplicity_zero_or_top_of_prodEquiv (gammaProdEquiv N) p n with h | h
    · rw [h] at hpos
      exact False.elim (lt_irrefl _ hpos)
    · exact h

end Papers.NiemiecUniversalGroups260925151v1
