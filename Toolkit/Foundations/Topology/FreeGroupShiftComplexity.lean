module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Instances.ZMod
public import Toolkit.Foundations.Topology.FreeGroupShift

/-!
# The shift of the free group on two generators does not reduce to eventual equality

The orbit relation of the shift of the free group F₂ on the functions from F₂ to {0, 1} is not
Borel reducible to the relation of eventual equality of binary sequences (R. Dougherty, S. Jackson
and A. S. Kechris, *The structure of hyperfinite Borel equivalence relations*, Trans. Amer. Math.
Soc. 341 (1994), Section 1). Eventual equality has an injective reduction to this orbit relation.

By universality it suffices to consider the shift of F₂ on the compact group K of the functions from
F₂ to ℤ/3. This action preserves the Haar measure, and almost every point has a trivial stabilizer.
A Borel reduction f of the orbit relation to eventual equality gives, for every n, a Borel choice of
a point in the orbit of x that depends only on the terms of f x with index at least n. Let γₙ(x) be
the element of F₂ that moves x to the chosen point. For g in F₂ and almost all x, the equality
γₙ(g x) g = γₙ(x) holds for all large n. So the distributions of γₙ are asymptotically invariant
under right translations. This contradicts the paradoxical decomposition of F₂.
-/

@[expose] public section

open Set MeasureTheory
open scoped Topology ENNReal

namespace Toolkit.Foundations.Topology

namespace FreeGroupShift

/-- The generator of the first letter of the reduced word of an element. -/
def firstLetter (w : FreeGroup (Fin 2)) : Option (Fin 2) := w.toWord.head?.map Prod.fst

/-- [If the reduced word of u does not begin with the letter a](hyp:h), then [the reduced word of
a⁻¹u is the word of u preceded by a⁻¹](goal). -/
lemma toWord_inv_of_mul {a : Fin 2} {u : FreeGroup (Fin 2)} (h : u.toWord.head? ≠ some (a, true)) :
    ((FreeGroup.of a)⁻¹ * u).toWord = (a, false) :: u.toWord := by
  have h1 : ((FreeGroup.of a)⁻¹ * u).toWord = FreeGroup.reduce ((a, false) :: u.toWord) := by
    rw [FreeGroup.toWord_mul, FreeGroup.toWord_inv, FreeGroup.toWord_of]
    rfl
  rw [h1, FreeGroup.reduce.cons, FreeGroup.reduce_toWord]
  cases hu : u.toWord with
  | nil => rfl
  | cons x l =>
    refine if_neg fun hx ↦ h ?_
    rw [hu, List.head?_cons]
    refine congrArg some (Prod.ext hx.1.symm ?_)
    have h2 : false = !x.2 := hx.2
    revert h2
    cases x.2 <;> simp

/-- The elements w of F₂ such that the reduced word of w⁻¹ does not begin with a power of the
generator a. -/
def wandering (a : Fin 2) : Set (FreeGroup (Fin 2)) := {w | firstLetter w⁻¹ ≠ some a}

/-- [The two sets of this form cover the group](goal). -/
lemma mem_wandering_or (w : FreeGroup (Fin 2)) : w ∈ wandering 0 ∨ w ∈ wandering 1 := by
  by_cases h : firstLetter w⁻¹ = some 0
  · refine Or.inr fun h1 ↦ ?_
    rw [h] at h1
    simp at h1
  · exact Or.inl h

/-- [The right translates of such a set by a and by a² are disjoint from the set](goal). -/
lemma mul_notMem_wandering {a : Fin 2} {w : FreeGroup (Fin 2)} (hw : w ∈ wandering a) :
    w * FreeGroup.of a ∉ wandering a ∧ w * FreeGroup.of a * FreeGroup.of a ∉ wandering a := by
  have h1 : w⁻¹.toWord.head? ≠ some (a, true) := by
    intro h
    refine hw ?_
    rw [firstLetter, h]
    rfl
  have h2 := toWord_inv_of_mul h1
  have h3 := toWord_inv_of_mul (a := a) (u := (FreeGroup.of a)⁻¹ * w⁻¹) (by rw [h2]; simp)
  refine ⟨fun h ↦ h ?_, fun h ↦ h ?_⟩
  · rw [firstLetter, mul_inv_rev, h2]
    rfl
  · rw [firstLetter, mul_inv_rev, mul_inv_rev, h3]
    rfl

instance : Countable (FreeGroup (Fin 2)) :=
  Function.Surjective.countable (f := FreeGroup.mk (α := Fin 2)) Quot.mk_surjective

section Mean

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Let [measurable maps γₙ from X to F₂](hyp:hγ) satisfy [γₙ(T x) g = γₙ(x) for almost all x and
all large n](hyp:h), where [T preserves the probability measure](hyp:hT). Then [the probability that
γₙ lies in a set S exceeds the probability that it lies in S g only by a sequence that tends to
zero](goal). -/
lemma tendsto_measure_sub {γ : ℕ → X → FreeGroup (Fin 2)}
    (hγ : ∀ n (S : Set (FreeGroup (Fin 2))), MeasurableSet {x | γ n x ∈ S}) {T : X → X}
    (hT : MeasurePreserving T μ μ) (g : FreeGroup (Fin 2))
    (h : ∀ᵐ x ∂μ, ∀ᶠ n in Filter.atTop, γ n (T x) * g = γ n x) :
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (𝓝 0) ∧
      ∀ n (S : Set (FreeGroup (Fin 2))), μ.real {x | γ n x ∈ S} ≤
        μ.real {x | γ n x * g⁻¹ ∈ S} + δ n := by
  let D (n : ℕ) : Set X := {x | γ n (T x) * g ≠ γ n x}
  have hD (n : ℕ) : MeasurableSet (D n) := by
    have h1 : D n = ⋃ w : FreeGroup (Fin 2),
        T ⁻¹' {x | γ n x ∈ ({w} : Set _)} ∩ {x | γ n x ∈ ({w * g} : Set _)}ᶜ := by
      ext x
      simp only [D, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_compl_iff,
        mem_singleton_iff, exists_eq_left']
      exact ne_comm
    rw [h1]
    exact MeasurableSet.iUnion fun w ↦ (hT.measurable (hγ n _)).inter (hγ n _).compl
  let U (n : ℕ) : Set X := ⋃ m ≥ n, D m
  have hU (n : ℕ) : MeasurableSet (U n) :=
    MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ hD m
  have hanti : Antitone U := fun m n hmn ↦ by
    refine iUnion₂_subset fun k hk ↦ ?_
    exact subset_iUnion₂_of_subset k (hmn.trans hk) subset_rfl
  have hlim : Filter.Tendsto (μ ∘ U) Filter.atTop (𝓝 (μ (⋂ n, U n))) :=
    tendsto_measure_iInter_atTop (fun n ↦ (hU n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have hzero : μ (⋂ n, U n) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp h)
    intro hx'
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp hx'
    obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.mp (mem_iInter.mp hx n)
    exact hxm (hn m hm)
  rw [hzero] at hlim
  refine ⟨fun n ↦ μ.real (U n), ?_, fun n S ↦ ?_⟩
  · have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    exact h2
  · have h1 : μ.real {x | γ n x ∈ S} = μ.real (T ⁻¹' {x | γ n x ∈ S}) :=
      (hT.measureReal_preimage (hγ n S).nullMeasurableSet).symm
    rw [h1]
    refine (measureReal_mono (s₂ := {x | γ n x * g⁻¹ ∈ S} ∪ U n) (fun x hx ↦ ?_)).trans
      (measureReal_union_le _ _)
    by_cases hxD : x ∈ D n
    · exact Or.inr (mem_iUnion₂.mpr ⟨n, le_rfl, hxD⟩)
    · refine Or.inl ?_
      have h3 : γ n (T x) * g = γ n x := not_not.mp hxD
      change γ n x * g⁻¹ ∈ S
      rw [← h3, mul_inv_cancel_right]
      exact hx

/-- [Measurable maps to F₂](hyp:hγ) cannot be [asymptotically equivariant](hyp:h) for [measure
preserving maps](hyp:hT) of a probability space, because F₂ is paradoxical. -/
theorem false_of_asymptotically_equivariant {γ : ℕ → X → FreeGroup (Fin 2)}
    (hγ : ∀ n (S : Set (FreeGroup (Fin 2))), MeasurableSet {x | γ n x ∈ S})
    {T : FreeGroup (Fin 2) → X → X} (hT : ∀ g, MeasurePreserving (T g) μ μ)
    (h : ∀ g, ∀ᵐ x ∂μ, ∀ᶠ n in Filter.atTop, γ n (T g x) * g = γ n x) : False := by
  -- Each wandering set has probability at most 1/3 in the limit.
  have hkey (a : Fin 2) : ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (𝓝 0) ∧
      ∀ n, 3 * μ.real {x | γ n x ∈ wandering a} ≤ 1 + δ n := by
    obtain ⟨δ₁, hδ₁, h1⟩ := tendsto_measure_sub hγ (hT (FreeGroup.of a)) _ (h (FreeGroup.of a))
    obtain ⟨δ₂, hδ₂, h2⟩ := tendsto_measure_sub hγ (hT (FreeGroup.of a * FreeGroup.of a)) _
      (h (FreeGroup.of a * FreeGroup.of a))
    refine ⟨fun n ↦ δ₁ n + δ₂ n, by simpa using hδ₁.add hδ₂, fun n ↦ ?_⟩
    let A : Set X := {x | γ n x ∈ wandering a}
    let B : Set X := {x | γ n x * (FreeGroup.of a)⁻¹ ∈ wandering a}
    let C : Set X := {x | γ n x * (FreeGroup.of a * FreeGroup.of a)⁻¹ ∈ wandering a}
    have hB : MeasurableSet B := hγ n {w | w * (FreeGroup.of a)⁻¹ ∈ wandering a}
    have hC : MeasurableSet C := hγ n {w | w * (FreeGroup.of a * FreeGroup.of a)⁻¹ ∈ wandering a}
    have hAB : Disjoint A B := disjoint_left.mpr fun x hA hB ↦ by
      have h3 := (mul_notMem_wandering hB).1
      rw [inv_mul_cancel_right] at h3
      exact h3 hA
    have hAC : Disjoint A C := disjoint_left.mpr fun x hA hC ↦ by
      have h3 := (mul_notMem_wandering hC).2
      rw [mul_assoc, inv_mul_cancel_right] at h3
      exact h3 hA
    have hBC : Disjoint B C := disjoint_left.mpr fun x hB hC ↦ by
      have h3 := (mul_notMem_wandering hC).1
      rw [mul_inv_rev, ← mul_assoc, inv_mul_cancel_right] at h3
      exact h3 hB
    have h3 : μ.real (A ∪ B ∪ C) = μ.real A + μ.real B + μ.real C := by
      rw [measureReal_union (disjoint_union_left.mpr ⟨hAC, hBC⟩) hC, measureReal_union hAB hB]
    have h4 : μ.real (A ∪ B ∪ C) ≤ 1 := measureReal_le_one
    have h5 : μ.real A ≤ μ.real B + δ₁ n := h1 n (wandering a)
    have h6 : μ.real A ≤ μ.real C + δ₂ n := h2 n (wandering a)
    change 3 * μ.real A ≤ 1 + (δ₁ n + δ₂ n)
    linarith
  obtain ⟨δ, hδ, h0⟩ := hkey 0
  obtain ⟨ε, hε, h1⟩ := hkey 1
  obtain ⟨n, hn1, hn2⟩ := ((hδ.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))).and
    (hε.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)))).exists
  have h2 : (1 : ℝ) ≤ μ.real {x | γ n x ∈ wandering 0} + μ.real {x | γ n x ∈ wandering 1} := by
    have h3 : {x | γ n x ∈ wandering 0} ∪ {x | γ n x ∈ wandering 1} = univ :=
      eq_univ_of_forall fun x ↦ mem_wandering_or (γ n x)
    have h4 := measureReal_union_le (μ := μ) {x | γ n x ∈ wandering 0} {x | γ n x ∈ wandering 1}
    rwa [h3, probReal_univ] at h4
  linarith [h0 n, h1 n]

end Mean

/-! ### The shift on the functions with values in ℤ/3 -/

/-- The compact group of the functions from F₂ to ℤ/3. -/
abbrev TernaryShift := FreeGroup (Fin 2) → ZMod 3

/-- The shift by an element of F₂, as an endomorphism of the group of functions. -/
def ternaryShift (g : FreeGroup (Fin 2)) : TernaryShift →+ TernaryShift where
  toFun p h := p (g⁻¹ * h)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- [The shift is an action](goal). -/
lemma ternaryShift_mul (g h : FreeGroup (Fin 2)) (p : TernaryShift) :
    ternaryShift (g * h) p = ternaryShift g (ternaryShift h p) := by
  funext k
  change p ((g * h)⁻¹ * k) = p (h⁻¹ * (g⁻¹ * k))
  rw [mul_inv_rev, mul_assoc]

/-- [The neutral element acts trivially](goal). -/
lemma ternaryShift_one (p : TernaryShift) : ternaryShift 1 p = p := by
  funext k
  change p (1⁻¹ * k) = p k
  rw [inv_one, one_mul]

/-- [The shift is continuous](goal). -/
lemma continuous_ternaryShift (g : FreeGroup (Fin 2)) : Continuous (ternaryShift g) :=
  continuous_pi fun h ↦ continuous_apply (g⁻¹ * h)

/-- The Haar probability measure of the group of functions. -/
noncomputable def ternaryMeasure : Measure TernaryShift := Measure.addHaarMeasure ⊤

instance : BorelSpace (ZMod 3) := ⟨borel_eq_top_of_discrete.symm⟩

instance : ternaryMeasure.IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure _

instance : IsProbabilityMeasure ternaryMeasure := ⟨Measure.addHaarMeasure_self⟩

/-- [The shift preserves the Haar measure](goal). -/
lemma measurePreserving_ternaryShift (g : FreeGroup (Fin 2)) :
    MeasurePreserving (ternaryShift g) ternaryMeasure ternaryMeasure :=
  (ternaryShift g).measurePreserving (continuous_ternaryShift g) (fun p ↦ ⟨ternaryShift g⁻¹ p, by
    rw [← ternaryShift_mul, mul_inv_cancel, ternaryShift_one]⟩) rfl

/-- [A nontrivial element](hyp:hg) [fixes only a null set of points](goal). -/
lemma measure_fixedPoints_ternaryShift {g : FreeGroup (Fin 2)} (hg : g ≠ 1) :
    ternaryMeasure {p | ternaryShift g p = p} = 0 := by
  classical
  let H : Set TernaryShift := {p | ternaryShift g p = p}
  have hH : MeasurableSet H :=
    (isClosed_eq (continuous_ternaryShift g) continuous_id).measurableSet
  let d (w : FreeGroup (Fin 2)) : TernaryShift := Pi.single w 1
  let A (w : FreeGroup (Fin 2)) : Set TernaryShift := (fun p ↦ p + -d w) ⁻¹' H
  have hA (w : FreeGroup (Fin 2)) : ternaryMeasure (A w) = ternaryMeasure H :=
    measure_preimage_add_right _ _ _
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro v w hvw
    refine disjoint_left.mpr fun p hv hw ↦ hg ?_
    have hv : ternaryShift g (p + -d v) = p + -d v := hv
    have hw : ternaryShift g (p + -d w) = p + -d w := hw
    have h1 : ternaryShift g (d w - d v) = d w - d v := by
      have h2 : d w - d v = (p + -d v) - (p + -d w) := by abel
      rw [h2, map_sub, hv, hw]
    have h2 : (d w - d v) (g⁻¹ * w) = (d w - d v) w := congrFun h1 w
    have h3 : (d w - d v) w = 1 := by simp [d, hvw.symm]
    have h4 (u : FreeGroup (Fin 2)) (hu : (d w - d v) u = 1) : u = w := by
      by_contra hne
      rw [Pi.sub_apply, show d w u = 0 from Pi.single_eq_of_ne hne _] at hu
      by_cases huv : u = v
      · rw [huv, show d v v = 1 from Pi.single_eq_same _ _] at hu
        exact absurd hu (by decide)
      · rw [show d v u = 0 from Pi.single_eq_of_ne huv _] at hu
        exact absurd hu (by decide)
    have h5 := h4 _ (h2.trans h3)
    exact inv_eq_one.mp (mul_eq_right.mp h5)
  by_contra hne
  have hfin := Measure.finite_const_le_meas_of_disjoint_iUnion ternaryMeasure
    (pos_iff_ne_zero.mpr hne) (fun w ↦ measurable_add_const (-d w) hH) hdisj (measure_ne_top _ _)
  have huniv : {w | ternaryMeasure {p | ternaryShift g p = p} ≤ ternaryMeasure (A w)} = univ :=
    eq_univ_of_forall fun w ↦ (hA w).ge
  rw [huniv] at hfin
  exact infinite_univ hfin

/-- [The orbit relation of the shift on the functions with values in ℤ/3](goal). -/
def ternaryOrbit : Setoid TernaryShift where
  r p q := ∃ g, ternaryShift g p = q
  iseqv :=
    { refl := fun p ↦ ⟨1, ternaryShift_one p⟩
      symm := by
        rintro p _ ⟨g, rfl⟩
        exact ⟨g⁻¹, by rw [← ternaryShift_mul, inv_mul_cancel, ternaryShift_one]⟩
      trans := by
        rintro p _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
        exact ⟨h * g, ternaryShift_mul h g p⟩ }

/-- [The orbit relation of the ternary shift has no Borel reduction to eventual equality](goal). -/
theorem not_exists_reduction_ternaryOrbit :
    ¬ ∃ k : TernaryShift → ℕ → Bool, Measurable k ∧
      ∀ p q, ternaryOrbit p q ↔ ∃ N, ∀ n, N ≤ n → k p n = k q n := by
  classical
  rintro ⟨k, hk, hkE⟩
  -- The terms of the sequence from the index `n` on.
  let t (n : ℕ) (p : TernaryShift) : ℕ → Bool := fun m ↦ k p (n + m)
  have ht (n : ℕ) : Measurable (t n) :=
    measurable_pi_iff.mpr fun m ↦ (measurable_pi_apply (n + m)).comp hk
  have htE (n : ℕ) (p q : TernaryShift) (h : t n p = t n q) : ternaryOrbit p q :=
    (hkE p q).mpr ⟨n, fun m hm ↦ by
      have h1 := congrFun h (m - n)
      simpa only [t, Nat.add_sub_cancel' hm] using h1⟩
  -- A Borel choice of a point with these terms.
  have hsel (n : ℕ) : ∃ s : TernaryShift → TernaryShift, Measurable s ∧
      (∀ p, t n (s p) = t n p) ∧ ∀ p q, t n p = t n q → s p = s q := by
    obtain ⟨-, ⟨r, hr, hrA⟩, -⟩ := lusin_novikov
      (A := {q : (ℕ → Bool) × TernaryShift | t n q.2 = q.1})
      (measurableSet_eq_fun ((ht n).comp measurable_snd) measurable_fst) fun u ↦ by
        rcases eq_empty_or_nonempty {p : TernaryShift | t n p = u} with h | ⟨p, hp⟩
        · change {p : TernaryShift | t n p = u}.Countable
          rw [h]
          exact countable_empty
        · refine (countable_range fun g ↦ ternaryShift g p).mono fun q hq ↦ ?_
          exact htE n p q (Eq.trans hp (Eq.symm hq))
    have hmem (p : TernaryShift) :
        ∃ q, (t n p, q) ∈ {q : (ℕ → Bool) × TernaryShift | t n q.2 = q.1} :=
      ⟨p, rfl⟩
    refine ⟨fun p ↦ r ⟨t n p, hmem p⟩, hr.comp (ht n).subtype_mk, fun p ↦ hrA ⟨t n p, hmem p⟩,
      fun p q h ↦ ?_⟩
    exact congrArg r (Subtype.ext h)
  choose s hsm hst hss using hsel
  obtain ⟨e, he⟩ := exists_surjective_nat (FreeGroup (Fin 2))
  have hex (n : ℕ) (p : TernaryShift) : ∃ m, ternaryShift (e m) p = s n p := by
    obtain ⟨g, hg⟩ := htE n p (s n p) (hst n p).symm
    obtain ⟨m, rfl⟩ := he g
    exact ⟨m, hg⟩
  let γ (n : ℕ) (p : TernaryShift) : FreeGroup (Fin 2) := e (Nat.find (hex n p))
  have hγs (n : ℕ) (p : TernaryShift) : ternaryShift (γ n p) p = s n p := Nat.find_spec (hex n p)
  refine false_of_asymptotically_equivariant (μ := ternaryMeasure) (γ := γ) (fun n S ↦ ?_)
    measurePreserving_ternaryShift fun g ↦ ?_
  · have h1 : Measurable fun p ↦ Nat.find (hex n p) := measurable_find (hex n) fun m ↦
      measurableSet_eq_fun (continuous_ternaryShift (e m)).measurable (hsm n)
    exact h1 (MeasurableSpace.measurableSet_top (s := e ⁻¹' S))
  · -- Almost every point has a trivial stabilizer.
    have h1 : ∀ᵐ p ∂ternaryMeasure, ∀ w : FreeGroup (Fin 2), w ≠ 1 → ternaryShift w p ≠ p := by
      refine ae_all_iff.mpr fun w ↦ ?_
      by_cases hw : w = 1
      · exact Filter.Eventually.of_forall fun p h ↦ (h hw).elim
      · refine (ae_iff (p := fun p ↦ ternaryShift w p ≠ p)).mpr ?_ |>.mono fun p hp _ ↦ hp
        simpa using measure_fixedPoints_ternaryShift hw
    filter_upwards [h1] with p hp
    obtain ⟨N, hN⟩ := (hkE p (ternaryShift g p)).mp ⟨g, rfl⟩
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have h2 : s n (ternaryShift g p) = s n p :=
      (hss n _ _ (funext fun m ↦ hN (n + m) (hn.trans (Nat.le_add_right n m)))).symm
    rw [← hγs, ← hγs, ← ternaryShift_mul] at h2
    by_contra hne
    refine hp ((γ n p)⁻¹ * (γ n (ternaryShift g p) * g)) (fun h3 ↦ hne ?_) ?_
    · exact (inv_mul_eq_one.mp h3).symm
    · rw [ternaryShift_mul, h2, ← ternaryShift_mul, inv_mul_cancel, ternaryShift_one]

end FreeGroupShift

open FreeGroupShift

/-- The orbit relation of the shift of the free group on two generators on binary functions [is not
Borel reducible to eventual equality of binary sequences](goal). -/
theorem not_exists_reduction_freeGroup_shift_eventuallyEq :
    ¬ ∃ f : (FreeGroup (Fin 2) → Bool) → ℕ → Bool, Measurable f ∧
      ∀ p q, (∃ g, (fun h ↦ p (g⁻¹ * h)) = q) ↔ ∃ N, ∀ n, N ≤ n → f p n = f q n := by
  rintro ⟨f, hf, h⟩
  obtain ⟨θ, hθ, -, hθE⟩ := exists_injective_reduction_freeGroup_shift ternaryOrbit (by
    have h1 : {p : TernaryShift × TernaryShift | ternaryOrbit p.1 p.2} =
        ⋃ g, {p | ternaryShift g p.1 = p.2} := by
      ext p
      rw [mem_iUnion]
      rfl
    rw [h1]
    exact MeasurableSet.iUnion fun g ↦ measurableSet_eq_fun
      ((continuous_ternaryShift g).measurable.comp measurable_fst) measurable_snd)
    fun p ↦ countable_range fun g ↦ ternaryShift g p
  exact not_exists_reduction_ternaryOrbit
    ⟨f ∘ θ, hf.comp hθ, fun p q ↦ (hθE p q).trans (h (θ p) (θ q))⟩

/-- Eventual equality of binary sequences [has an injective Borel reduction to the orbit relation of
the shift of the free group on two generators](goal). -/
theorem exists_reduction_eventuallyEq_freeGroup_shift :
    ∃ θ : (ℕ → Bool) → FreeGroup (Fin 2) → Bool, Measurable θ ∧ Function.Injective θ ∧
      ∀ x y, (∃ N, ∀ n, N ≤ n → x n = y n) ↔ ∃ g, (fun h ↦ θ x (g⁻¹ * h)) = θ y := by
  let E : Setoid (ℕ → Bool) :=
    { r := fun x y ↦ ∃ N, ∀ n, N ≤ n → x n = y n
      iseqv :=
        { refl := fun x ↦ ⟨0, fun _ _ ↦ rfl⟩
          symm := fun ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦ (hN n hn).symm⟩
          trans := fun ⟨N, hN⟩ ⟨M, hM⟩ ↦ ⟨max N M, fun n hn ↦
            (hN n ((le_max_left _ _).trans hn)).trans (hM n ((le_max_right _ _).trans hn))⟩ } }
  refine exists_injective_reduction_freeGroup_shift E ?_ fun x ↦ ?_
  · have h1 : {p : (ℕ → Bool) × (ℕ → Bool) | E p.1 p.2} =
        ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N ≤ n, {p | p.1 n = p.2 n} := by
      ext p
      simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
      rfl
    rw [h1]
    exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_eq_fun ((measurable_pi_apply n).comp measurable_fst)
        ((measurable_pi_apply n).comp measurable_snd)
  · have h1 : {y | E x y} = ⋃ N : ℕ, {y : ℕ → Bool | ∀ n, N ≤ n → x n = y n} := by
      ext y
      rw [mem_iUnion]
      rfl
    rw [h1]
    refine countable_iUnion fun N ↦ ?_
    have h2 : InjOn (fun (y : ℕ → Bool) (i : Fin N) ↦ y i) {y | ∀ n, N ≤ n → x n = y n} := by
      intro y hy z hz hyz
      funext n
      by_cases hn : n < N
      · exact congrFun hyz ⟨n, hn⟩
      · exact (hy n (not_lt.mp hn)).symm.trans (hz n (not_lt.mp hn))
    exact countable_of_injective_of_countable_image h2 (to_countable _)

end Toolkit.Foundations.Topology
