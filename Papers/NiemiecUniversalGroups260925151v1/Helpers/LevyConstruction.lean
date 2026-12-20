module

public import Papers.NiemiecUniversalGroups260925151v1.T2
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.CodeAmalgamation
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.LevyLimits
public import Mathlib.Data.ZMod.QuotientGroup

/-! Finite isometric realizations of the averaged powers in the Levy construction. -/

public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u

open scoped ENNReal

variable (U : ℝ≥0∞ → ℕ → Type u) [∀ r N, AddCommGroup (U r N)]
  (v : ∀ r N, AddGroupNorm (U r N))

/-- Assume [the family is identified by Niemiec's characterization](hyp:hchar) and [has Niemiec's
extension property](hyp:hext).
For [a diameter parameter r](hyp:r) [equal to one or infinity](hyp:hr) and an exponent N
[equal to zero or at least two](hyp:hN), if [a finite normed group belongs to the
corresponding valued class](hyp:hB) and [a homomorphism from one of its subgroups
preserves distances](hyp:hf), [that homomorphism extends to a distance-preserving
homomorphism from the whole finite group into the corresponding member of the family](goal). -/
-- @node: finite_isometric_extension
lemma finite_isometric_extension
    (hchar : niemiecCharacterization U v)
    (hext : niemiecExtensionProperty U v hchar)
    (r : ℝ≥0∞) (hr : ValidDiameterParameter r)
    (N : ℕ) (hN : ValidExponentParameter N)
    (B : Type u) [AddCommGroup B] [Finite B] (q : AddGroupNorm B)
    (hB : InValuedClass B q r N) (K : AddSubgroup (WithValue B q))
    (f : K →+ WithValue (U r N) (v r N)) (hf : Isometry f) :
    ∃ ψ : WithValue B q →+ WithValue (U r N) (v r N),
      Isometry ψ ∧ ∀ k : K, ψ k = f k := by
  have : Finite (WithValue B q) := inferInstanceAs (Finite B)
  have hclosed : ExtensionClosedSubgroup q K := (Set.toFinite _).isClosed
  have hcompact : ExtensionCompactRangeHom q (v r N) K f :=
    ⟨hf.continuous, (Set.finite_range f).isCompact.closure⟩
  obtain ⟨ψ, _, hfix, hψ⟩ :=
    (hext r hr N hN B q hB K f hclosed hcompact).2.2 hf
  exact ⟨ψ, hψ, hfix⟩

/-- If [an additive commutative group is finite and is annihilated by N whenever N is
at least two](hyp:hA), and [its norm is bounded by one whenever r equals one](hyp:hb),
[every finite positive-dimensional power with the averaged norm belongs to the valued
class with diameter parameter r and exponent parameter N](goal). -/
-- @node: averagedPowerNorm_inValuedClass
lemma averagedPowerNorm_inValuedClass
    {A : Type u} [AddCommGroup A] (hA : FiniteAbelianClass A N)
    (p : AddGroupNorm A) (m : ℕ+) (hb : r = 1 → ∀ a, p a ≤ 1) :
    InValuedClass (Fin (m : ℕ) → A) (averagedPowerNorm p m) r N := by
  have : Finite A := hA.finite
  apply finite_inValuedClass
    (show FiniteAbelianClass (Fin (m : ℕ) → A) N from
      ⟨inferInstance, fun hN x ↦ funext fun i ↦ hA.annihilates hN (x i)⟩)
  intro hr x
  exact averagedPowerNorm_bounded p m (hb hr) x

/-- Assume [the family is identified by Niemiec's characterization](hyp:hchar) and [has Niemiec's
extension property](hyp:hext),
[a diameter parameter r](hyp:r) [equal to one or infinity](hyp:hr), and an exponent N
[equal to zero or at least two](hyp:hN). If [A is finite and annihilated by N when N
is at least two](hyp:hA), [its norm is bounded by one when r equals one](hyp:hb), and
[a homomorphism from A into the corresponding family member preserves distances](hyp:hf),
[there is a distance-preserving homomorphism from the averaged m-fold power into that
member which agrees with the original homomorphism on every constant vector](goal). -/
-- @node: averagedPower_isometric_realization
lemma averagedPower_isometric_realization
    (hchar : niemiecCharacterization U v)
    (hext : niemiecExtensionProperty U v hchar)
    (r : ℝ≥0∞) (hr : ValidDiameterParameter r)
    (N : ℕ) (hN : ValidExponentParameter N)
    {A : Type u} [AddCommGroup A] (hA : FiniteAbelianClass A N)
    (p : AddGroupNorm A) (m : ℕ+) (hb : r = 1 → ∀ a, p a ≤ 1)
    (f : WithValue A p →+ WithValue (U r N) (v r N)) (hf : Isometry f) :
    ∃ ψ : WithValue (Fin (m : ℕ) → A) (averagedPowerNorm p m) →+
        WithValue (U r N) (v r N),
      Isometry ψ ∧ ∀ a, ψ (fun _ ↦ a) = f a := by
  classical
  have : Finite A := hA.finite
  let B := WithValue (Fin (m : ℕ) → A) (averagedPowerNorm p m)
  let Δ : WithValue A p →+ B :=
    { toFun := fun a _ ↦ a
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hΔ : Isometry Δ := averagedPowerNorm_diagonal_isometry p m
  let e := AddMonoidHom.ofInjective hΔ.injective
  let fK : Δ.range →+ WithValue (U r N) (v r N) := f.comp e.symm.toAddMonoidHom
  have hfK : Isometry fK := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    calc
      dist (fK x) (fK y) = dist (e.symm x) (e.symm y) := hf.dist_eq _ _
      _ = dist (Δ (e.symm x)) (Δ (e.symm y)) := (hΔ.dist_eq _ _).symm
      _ = dist x y := by
        rw [show Δ (e.symm x) = x.val from congrArg Subtype.val (e.apply_symm_apply x),
          show Δ (e.symm y) = y.val from congrArg Subtype.val (e.apply_symm_apply y)]
        rfl
  obtain ⟨ψ, hψ, hfix⟩ := finite_isometric_extension U v hchar hext r hr N hN
    (Fin (m : ℕ) → A) (averagedPowerNorm p m)
    (averagedPowerNorm_inValuedClass hA p m hb) Δ.range fK hfK
  refine ⟨ψ, hψ, fun a ↦ ?_⟩
  have ha := hfix (e a)
  change ψ (Δ a) = f (e.symm (e a)) at ha
  exact ha.trans (congrArg f (e.symm_apply_apply a))

/-- Assume [the family is identified by Niemiec's characterization](hyp:hchar) and [has Niemiec's
extension property](hyp:hext),
[a diameter parameter r](hyp:r) [equal to one or infinity](hyp:hr), and an exponent N
[equal to zero or at least two](hyp:hN). If [A is finite and annihilated by N when N
is at least two](hyp:hA), [its norm is bounded by one when r equals one](hyp:hb), and
[the given homomorphism from A preserves distances](hyp:hf), [the corresponding family
member contains a finite subgroup additively and isometrically equivalent to the averaged
m-fold power, with every constant vector mapped to its prescribed image](goal). -/
-- @node: averagedPower_finite_subgroup_realization
lemma averagedPower_finite_subgroup_realization
    (hchar : niemiecCharacterization U v)
    (hext : niemiecExtensionProperty U v hchar)
    (r : ℝ≥0∞) (hr : ValidDiameterParameter r)
    (N : ℕ) (hN : ValidExponentParameter N)
    {A : Type u} [AddCommGroup A] (hA : FiniteAbelianClass A N)
    (p : AddGroupNorm A) (m : ℕ+) (hb : r = 1 → ∀ a, p a ≤ 1)
    (f : WithValue A p →+ WithValue (U r N) (v r N)) (hf : Isometry f) :
    ∃ K : AddSubgroup (WithValue (U r N) (v r N)), Finite K ∧
      ∃ e : WithValue (Fin (m : ℕ) → A) (averagedPowerNorm p m) ≃+ K,
        Isometry e ∧ ∀ a, (e (fun _ ↦ a) : WithValue (U r N) (v r N)) = f a := by
  classical
  have : Finite A := hA.finite
  obtain ⟨ψ, hψ, hfix⟩ := averagedPower_isometric_realization U v hchar hext r hr N hN
    hA p m hb f hf
  let e := AddMonoidHom.ofInjective hψ.injective
  have : Finite (WithValue (Fin (m : ℕ) → A) (averagedPowerNorm p m)) :=
    inferInstanceAs (Finite (Fin (m : ℕ) → A))
  refine ⟨ψ.range, Finite.of_surjective e e.surjective, e, ?_, hfix⟩
  exact isometry_iff_dist_eq.mpr fun x y ↦ hψ.dist_eq x y

/-- [Every group norm on a finite additive commutative group has a strictly positive
uniform upper bound](goal). -/
-- @node: finite_value_positive_bound
lemma finite_value_positive_bound {A : Type u} [AddCommGroup A] [Finite A]
    (p : AddGroupNorm A) : ∃ D : ℝ, 0 < D ∧ ∀ a, p a ≤ D := by
  obtain ⟨M, hM⟩ := (Set.finite_range p).bddAbove
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun a ↦ ?_⟩
  exact (hM (Set.mem_range_self a)).trans (le_max_right _ _)

/-- Assume [the family is identified by Niemiec's characterization](hyp:hchar) and [has Niemiec's
extension property](hyp:hext),
[a diameter parameter r](hyp:r) [equal to one or infinity](hyp:hr), and an exponent N
[equal to zero or at least two](hyp:hN). If [A is finite and annihilated by N when N
is at least two](hyp:hA), [its norm is bounded by one when r equals one](hyp:hb), and
[the prescribed homomorphism from A preserves distances](hyp:hf), [there exist a finite
subgroup K, a positive integer m, and a positive real D with m divided by D squared at
least n, together with an additive isometry from the averaged m-fold power onto K which
agrees with the prescribed map on constant vectors and bounds distances by D times
normalized Hamming distance](goal). -/
-- @node: exists_finite_levy_step
lemma exists_finite_levy_step
    (hchar : niemiecCharacterization U v)
    (hext : niemiecExtensionProperty U v hchar)
    (r : ℝ≥0∞) (hr : ValidDiameterParameter r)
    (N : ℕ) (hN : ValidExponentParameter N)
    {A : Type u} [AddCommGroup A] (hA : FiniteAbelianClass A N)
    (p : AddGroupNorm A) (hb : r = 1 → ∀ a, p a ≤ 1)
    (f : WithValue A p →+ WithValue (U r N) (v r N)) (hf : Isometry f) (n : ℕ) :
    ∃ (K : AddSubgroup (WithValue (U r N) (v r N))) (m : ℕ+) (D : ℝ),
      Finite K ∧ 0 < D ∧ (n : ℝ) ≤ (m : ℕ) / D ^ 2 ∧
      ∃ e : WithValue (Fin (m : ℕ) → A) (averagedPowerNorm p m) ≃+ K,
        Isometry e ∧ (∀ a, (e (fun _ ↦ a) : WithValue (U r N) (v r N)) = f a) ∧
          ∀ x y, dist (e x) (e y) ≤ D * normalizedHammingDist A m x y := by
  have : Finite A := hA.finite
  obtain ⟨D, hD, hpD⟩ := finite_value_positive_bound p
  obtain ⟨m, hm⟩ := exists_levy_power_dimension D hD n
  obtain ⟨K, hK, e, he, hfix⟩ :=
    averagedPower_finite_subgroup_realization U v hchar hext r hr N hN hA p m hb f hf
  refine ⟨K, m, D, hK, hD, hm, e, he, hfix, fun x y ↦ ?_⟩
  rw [he.dist_eq, valueMetric_dist]
  exact averagedPowerNorm_hamming_bound p m D hpD x y

/-- If [a has finite additive order](hyp:ha), [the subgroup generated by a finite
additive subgroup H together with a is finite](goal). -/
-- @node: finite_adjoin_finiteOrder
lemma finite_adjoin_finiteOrder {G : Type u} [AddCommGroup G]
    (H : AddSubgroup G) [Finite H] (a : G) (ha : IsOfFinAddOrder a) :
    Finite ↥(H ⊔ AddSubgroup.zmultiples a) := by
  have : Finite (AddSubgroup.zmultiples a) := ha.finite_zmultiples.to_subtype
  let f : H × AddSubgroup.zmultiples a → ↥(H ⊔ AddSubgroup.zmultiples a) :=
    fun x ↦ ⟨x.1.val + x.2.val, AddSubgroup.add_mem_sup x.1.property x.2.property⟩
  apply Finite.of_surjective f
  intro x
  obtain ⟨y, hy, z, hz, hsum⟩ := AddSubgroup.mem_sup.mp x.property
  exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), Subtype.ext hsum⟩

/-- Assume [the family is identified by Niemiec's characterization](hyp:hchar) and [has Niemiec's
extension property](hyp:hext),
[a diameter parameter r](hyp:r) [equal to one or infinity](hyp:hr), and an exponent N
[equal to zero or at least two](hyp:hN). If [N annihilates the ambient group whenever N
is at least two](hyp:hann), [the ambient norm is bounded by one when r equals one](hyp:hb),
and [a has finite additive order](hyp:ha), [every finite subgroup H is contained in a
finite subgroup K also containing a, with positive m and D satisfying m divided by
D squared at least n, and an additive equivalence from the m-fold power of the subgroup
generated by H and a onto K that fixes constant vectors and bounds distances by D times
normalized Hamming distance](goal). -/
-- @node: exists_finite_levy_enlargement
lemma exists_finite_levy_enlargement
    (hchar : niemiecCharacterization U v)
    (hext : niemiecExtensionProperty U v hchar)
    (r : ℝ≥0∞) (hr : ValidDiameterParameter r)
    (N : ℕ) (hN : ValidExponentParameter N)
    (hann : 2 ≤ N → ∀ x : WithValue (U r N) (v r N), N • x = 0)
    (hb : r = 1 → ∀ x, v r N x ≤ 1)
    (H : AddSubgroup (WithValue (U r N) (v r N))) [Finite H]
    (a : WithValue (U r N) (v r N)) (ha : IsOfFinAddOrder a) (n : ℕ) :
    let A := H ⊔ AddSubgroup.zmultiples a
    ∃ (K : AddSubgroup (WithValue (U r N) (v r N))) (m : ℕ+) (D : ℝ),
      Finite K ∧ H ≤ K ∧ a ∈ K ∧ 0 < D ∧ (n : ℝ) ≤ (m : ℕ) / D ^ 2 ∧
      ∃ e : (Fin (m : ℕ) → A) ≃+ K,
        (∀ b : A, (e (fun _ ↦ b) : WithValue (U r N) (v r N)) = b) ∧
        ∀ x y, dist (e x) (e y) ≤ D * normalizedHammingDist A m x y := by
  classical
  let A := H ⊔ AddSubgroup.zmultiples a
  have : Finite A := finite_adjoin_finiteOrder H a ha
  let p : AddGroupNorm A := injectivePullbackValue (v r N) A.subtype A.subtype_injective
  have hA : FiniteAbelianClass A N := by
    refine ⟨inferInstance, fun hNN x ↦ ?_⟩
    apply A.subtype_injective
    change N • x.val = 0
    exact hann hNN x.val
  let f : WithValue A p →+ WithValue (U r N) (v r N) := A.subtype
  have hf : Isometry f := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    rw [valueMetric_dist, valueMetric_dist]
    rfl
  obtain ⟨K, m, D, hK, hD, hm, e, _, hfix, hdist⟩ :=
    exists_finite_levy_step U v hchar hext r hr N hN hA p
      (fun hr x ↦ hb hr x.val) f hf n
  have hAK : A ≤ K := by
    intro x hx
    have hh := hfix ⟨x, hx⟩
    change (e (fun _ ↦ ⟨x, hx⟩) : WithValue (U r N) (v r N)) = x at hh
    rw [← hh]
    exact (e (fun _ ↦ ⟨x, hx⟩)).property
  exact ⟨K, m, D, hK, le_sup_left.trans hAK,
    hAK (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples a)), hD, hm, e, hfix, hdist⟩

/-- Assume [the family is identified by Niemiec's characterization](hyp:hchar) and [has Niemiec's
extension property](hyp:hext),
[a diameter parameter r](hyp:r) [equal to one or infinity](hyp:hr), and an exponent N
[equal to zero or at least two](hyp:hN). Suppose [N annihilates the ambient group when
N is at least two](hyp:hann), [the norm is bounded by one when r equals one](hyp:hb),
and a sequence [consists of elements of finite additive order](hyp:ha) and
[has dense range](hyp:hdense). Then [there is an increasing sequence of finite subgroups
starting at zero with dense union, whose next subgroup contains the next prescribed
element and is additively equivalent to an m-fold power of the subgroup generated by
the preceding subgroup and that element; the equivalence fixes constant vectors and
bounds distances by D times normalized Hamming distance, with D positive and m divided
by D squared at least the stage index](goal). -/
-- @node: exists_finite_levy_chain
lemma exists_finite_levy_chain
    (hchar : niemiecCharacterization U v)
    (hext : niemiecExtensionProperty U v hchar)
    (r : ℝ≥0∞) (hr : ValidDiameterParameter r)
    (N : ℕ) (hN : ValidExponentParameter N)
    (hann : 2 ≤ N → ∀ x : WithValue (U r N) (v r N), N • x = 0)
    (hb : r = 1 → ∀ x, v r N x ≤ 1)
    (a : ℕ → WithValue (U r N) (v r N)) (ha : ∀ n, IsOfFinAddOrder (a n))
    (hdense : DenseRange a) :
    ∃ K : ℕ → AddSubgroup (WithValue (U r N) (v r N)),
      K 0 = ⊥ ∧ (∀ n, Finite (K n)) ∧ Monotone K ∧
      Dense (⋃ n, (K n : Set (WithValue (U r N) (v r N)))) ∧
      ∀ n, a n ∈ K (n + 1) ∧
        let A := K n ⊔ AddSubgroup.zmultiples (a n)
        ∃ (m : ℕ+) (D : ℝ), 0 < D ∧ (n : ℝ) ≤ (m : ℕ) / D ^ 2 ∧
          ∃ e : (Fin (m : ℕ) → A) ≃+ K (n + 1),
            (∀ b : A, (e (fun _ ↦ b) : WithValue (U r N) (v r N)) = b) ∧
            ∀ x y, dist (e x) (e y) ≤ D * normalizedHammingDist A m x y := by
  classical
  let S := {H : AddSubgroup (WithValue (U r N) (v r N)) // Finite H}
  have hstep (n : ℕ) (H : S) :
      ∃ K : S, H.val ≤ K.val ∧ a n ∈ K.val ∧
        ∃ (m : ℕ+) (D : ℝ), 0 < D ∧ (n : ℝ) ≤ (m : ℕ) / D ^ 2 ∧
          ∃ e : (Fin (m : ℕ) → ↥(H.val ⊔ AddSubgroup.zmultiples (a n))) ≃+ K.val,
            (∀ b, (e (fun _ ↦ b) : WithValue (U r N) (v r N)) = b) ∧
            ∀ x y, dist (e x) (e y) ≤
              D * normalizedHammingDist ↥(H.val ⊔ AddSubgroup.zmultiples (a n)) m x y := by
    have : Finite H.val := H.property
    obtain ⟨K, m, D, hK, hHK, haK, hD, hm, e, hfix, hdist⟩ :=
      exists_finite_levy_enlargement U v hchar hext r hr N hN hann hb H.val (a n) (ha n) n
    exact ⟨⟨K, hK⟩, hHK, haK, m, D, hD, hm, e, hfix, hdist⟩
  let step (n : ℕ) (H : S) : S := Classical.choose (hstep n H)
  have hspec (n : ℕ) (H : S) := Classical.choose_spec (hstep n H)
  let s : ℕ → S := Nat.rec ⟨⊥, inferInstance⟩ step
  let K (n : ℕ) := (s n).val
  have hsucc (n : ℕ) : K n ≤ K (n + 1) := (hspec n (s n)).1
  refine ⟨K, rfl, fun n ↦ (s n).property, monotone_nat_of_le_succ hsucc, ?_, ?_⟩
  · apply hdense.mono
    rintro x ⟨n, rfl⟩
    exact Set.mem_iUnion.mpr ⟨n + 1, (hspec n (s n)).2.1⟩
  · intro n
    exact (hspec n (s n)).2

end Papers.NiemiecUniversalGroups260925151v1
