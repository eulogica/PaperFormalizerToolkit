module

public import Toolkit.Foundations.Topology.ProjectionKeepingCanonization
public import Toolkit.Foundations.Topology.ProjectionKeepingRestriction
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas

/-!
# The reading principle of the iterated Sacks model

Let C be the Cantor space. The *reading principle* says that each function d from C to C, definable
or not, has the following continuous approximation. There are a countable well-order I with least
element ⊥, a continuous injection e from C to C, and a continuous map f from C^I to C such that the
range of each projection-keeping map of C^I contains a point u with d(e(u(⊥))) = f(u).

This principle holds in the iterated Sacks model. There e is given by the next Sacks real over an
intermediate model, and f is a name of the value of d at this real. The point of the principle is
that arguments in that model that use forcing become arguments about continuous functions and
analytic sets, with no reference to forcing. The principle contradicts the continuum hypothesis
(`SacksReading.aleph_one_lt_continuum`). It implies that a Polish space with an equivalence relation
that is a union of countably many closed sets is covered by the saturations of fewer than 𝔠 compact
sets of inequivalent points (`SacksReading.exists_cover`). -/

@[expose] public section

open Set Topology MeasureTheory Cardinal

namespace Toolkit.Foundations.Topology

universe u

/-- The pair (e, f) of [a continuous injection](hyp:e) and [a continuous map](hyp:f) *reads* the
relation P if [the range of each projection-keeping map contains a point u such that e(u(⊥)) and
f(u) are related](goal). -/
structure Reads (I : Type) [LinearOrder I] {Z : Type u} [TopologicalSpace Z]
    (P : (ℕ → Bool) → Z → Prop) (e : (ℕ → Bool) → ℕ → Bool) (f : CantorPower (WithBot I) → Z) :
    Prop where
  continuous_root : Continuous e
  injective_root : Function.Injective e
  continuous_value : Continuous f
  exists_rel : ∀ q : ProjectionKeeping (WithBot I), ∃ u, P (e (q u ⊥)) (f (q u))

/-- **The reading principle**: [each function from the Cantor space to itself is read by a pair of
continuous maps on some countable power of the Cantor space](goal). -/
def SacksReading : Prop :=
  ∀ d : (ℕ → Bool) → ℕ → Bool, ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I)
    (_ : Countable I) (e : (ℕ → Bool) → ℕ → Bool) (f : CantorPower (WithBot I) → ℕ → Bool),
    Reads I (fun t z ↦ d t = z) e f

instance (I : Type) [Countable I] : Countable (WithBot I) := inferInstanceAs (Countable (Option I))

/-- [The Cantor space is a Polish space](goal). -/
instance polishSpace_cantorSpace : PolishSpace (ℕ → Bool) := by
  have h1 : TopologicalSpace.SeparableSpace (ℕ → Bool) := inferInstance
  have h2 : TopologicalSpace.IsCompletelyMetrizableSpace (ℕ → Bool) := inferInstance
  exact @instPolishSpaceOfSeparableSpaceOfIsCompletelyMetrizableSpace _ _ h1 h2

/-- [Countable powers of the Cantor space are Polish spaces](goal). -/
instance polishSpace_cantorPower (I : Type u) [Countable I] : PolishSpace (CantorPower I) := by
  have h1 : TopologicalSpace.SeparableSpace (CantorPower I) := inferInstance
  have h2 : TopologicalSpace.IsCompletelyMetrizableSpace (CantorPower I) := inferInstance
  exact @instPolishSpaceOfSeparableSpaceOfIsCompletelyMetrizableSpace _ _ h1 h2

section Reads

variable {I : Type} [LinearOrder I] {Z : Type u} [TopologicalSpace Z] {P : (ℕ → Bool) → Z → Prop}
  {e : (ℕ → Bool) → ℕ → Bool} {f : CantorPower (WithBot I) → Z}

/-- [Reading](hyp:h) [passes to the range of a projection-keeping map](goal). -/
theorem Reads.comp (h : Reads I P e f) (p : ProjectionKeeping (WithBot I)) :
    Reads I P (e ∘ p.root) (f ∘ p) where
  continuous_root := h.continuous_root.comp p.continuous_root
  injective_root := h.injective_root.comp p.injective_root
  continuous_value := h.continuous_value.comp p.continuous
  exists_rel q := by
    obtain ⟨u, hu⟩ := h.exists_rel (p.comp q)
    refine ⟨u, ?_⟩
    rw [ProjectionKeeping.comp_apply, ProjectionKeeping.root_apply] at hu
    exact hu

/-- For [a continuous injection j](hyp:hj,hj') of the Cantor space [there is a point u whose
coordinate at ⊥ is in the range of j with e(u(⊥)) and f(u) related](goal). -/
theorem Reads.exists_rel_range (h : Reads I P e f) (p : ProjectionKeeping (WithBot I))
    {j : (ℕ → Bool) → ℕ → Bool} (hj : Continuous j) (hj' : Function.Injective j) :
    ∃ u τ, u ⊥ = j τ ∧ P (e (p u ⊥)) (f (p u)) := by
  obtain ⟨u, hu⟩ := h.exists_rel (p.comp (.ofPointwise (fun _ ↦ j) (fun _ ↦ hj) fun _ ↦ hj'))
  exact ⟨_, u ⊥, rfl, hu⟩

end Reads

/-- [A set of fewer than 𝔠 points of the Cantor space](hyp:hN) [is disjoint from the range of some
continuous injection](goal). -/
theorem exists_continuous_injective_notMem {N : Set (ℕ → Bool)} (hN : #N < 𝔠) :
    ∃ j : (ℕ → Bool) → ℕ → Bool, Continuous j ∧ Function.Injective j ∧ ∀ τ, j τ ∉ N := by
  let j (σ τ : ℕ → Bool) : ℕ → Bool := fun n ↦ if n % 2 = 0 then σ (n / 2) else τ (n / 2)
  have h0 (σ τ : ℕ → Bool) (n : ℕ) : j σ τ (2 * n) = σ n := by simp [j]
  have h1 (σ τ : ℕ → Bool) (n : ℕ) : j σ τ (2 * n + 1) = τ n := by
    have h2 : (2 * n + 1) / 2 = n := by omega
    simp [j, Nat.add_mod, h2]
  by_contra! hcon
  have h (σ : ℕ → Bool) : ∃ τ, j σ τ ∈ N := by
    refine hcon (j σ) (continuous_pi fun n ↦ ?_) fun τ τ' hτ ↦ funext fun n ↦ ?_
    · by_cases hn : n % 2 = 0
      · simp only [j, hn, if_true]
        exact continuous_const
      · simp only [j, hn, if_false]
        exact continuous_apply _
    · rw [← h1 σ τ n, ← h1 σ τ' n, hτ]
  choose τ hτ using h
  have hinj : Function.Injective fun σ ↦ (⟨j σ (τ σ), hτ σ⟩ : N) := fun σ σ' hσ ↦
    funext fun n ↦ by
      have h2 : j σ (τ σ) = j σ' (τ σ') := Subtype.ext_iff.1 hσ
      rw [← h0 σ (τ σ) n, ← h0 σ' (τ σ') n, h2]
  have h2 := Cardinal.mk_le_of_injective hinj
  have h3 : #(ℕ → Bool) = 𝔠 := by simp
  exact hN.not_ge (h3 ▸ h2)

/-- [The reading principle](hyp:h) [holds for functions into any Polish space](goal). -/
theorem SacksReading.exists_reads (h : SacksReading) {Z : Type u} [TopologicalSpace Z]
    [PolishSpace Z] (d : (ℕ → Bool) → Z) :
    ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (_ : Countable I)
      (e : (ℕ → Bool) → ℕ → Bool) (f : CantorPower (WithBot I) → Z),
      Reads I (fun t z ↦ d t = z) e f := by
  let _ : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  obtain ⟨φ, hφ, hφ'⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Z
  obtain ⟨I, _, _, _, e, f, hef⟩ := h (φ ∘ d)
  have hB : MeasurableSet {p : CantorPower (WithBot I) × Z | f p.1 = φ p.2} :=
    measurableSet_eq_fun (hef.continuous_value.measurable.comp measurable_fst)
      (hφ.comp measurable_snd)
  obtain ⟨q, hq | ⟨z, hz, hq⟩⟩ :=
    ProjectionKeeping.exists_forall_notMem_or_uniformization hB.analyticSet (.id _)
  · obtain ⟨u, hu⟩ := hef.exists_rel q
    exact absurd hu.symm (hq u _)
  · refine ⟨I, inferInstance, inferInstance, inferInstance, e ∘ q.root, z,
      hef.continuous_root.comp q.continuous_root, hef.injective_root.comp q.injective_root, hz,
      fun q' ↦ ?_⟩
    obtain ⟨u, hu⟩ := hef.exists_rel (q.comp q')
    refine ⟨u, hφ' ?_⟩
    rw [Function.comp_apply, ← ProjectionKeeping.root_apply]
    exact hu.trans (hq _)

/-- [Countable well-orders with a least element have the property that is used in
canonization](goal). -/
theorem finitelyCut_withBot (I : Type u) [LinearOrder I] [WellFoundedLT I] :
    FinitelyCut (WithBot I) := (finitelyCut_of_linearOrder I).withBot

/-- **The covering theorem**: assume [the reading principle](hyp:h), and let E be an equivalence
relation on a Polish space Y that is [the union of countably many](hyp:hE) [closed sets](hyp:hD).
[Then there are fewer than 𝔠 compact sets of inequivalent points such that each point of Y is
equivalent to a point of one of them](goal). -/
theorem SacksReading.exists_cover (h : SacksReading) {Y : Type u} [TopologicalSpace Y]
    [PolishSpace Y] {E : Setoid Y} {D : ℕ → Set (Y × Y)} (hD : ∀ m, IsClosed (D m))
    (hE : ∀ y y', E.r y y' ↔ ∃ m, (y, y') ∈ D m) :
    ∃ (ι : Type) (P : ι → Set Y), #ι < 𝔠 ∧ (∀ i, IsCompact (P i)) ∧
      (∀ i, ∀ y ∈ P i, ∀ y' ∈ P i, E.r y y' → y = y') ∧ ∀ y, ∃ i, ∃ p ∈ P i, E.r y p := by
  classical
  let κ : Type := (𝔠 : Cardinal.{0}).ord.ToType
  have hκ : #κ = 𝔠 := Cardinal.mk_ord_toType _
  obtain ⟨π⟩ : Nonempty ((ℕ → Bool) ≃ κ) := Cardinal.eq.1 (by rw [hκ]; simp)
  -- an enumeration of the compact sets of inequivalent points
  let T (K : Set Y) : Prop := IsCompact K ∧ ∀ y ∈ K, ∀ y' ∈ K, E.r y y' → y = y'
  have hT0 : T ∅ := ⟨isCompact_empty, fun _ h ↦ absurd h (notMem_empty _)⟩
  obtain ⟨P, hP, hP'⟩ : ∃ P : κ → Set Y, (∀ ξ, T (P ξ)) ∧ ∀ K, T K → ∃ ξ, P ξ = K := by
    let b := TopologicalSpace.countableBasis Y
    have hb := TopologicalSpace.isBasis_countableBasis Y
    have : Countable b := (TopologicalSpace.countable_countableBasis Y).to_subtype
    obtain ⟨ν, hν⟩ := exists_injective_nat b
    let c (K : Set Y) : ℕ → Bool := fun n ↦ decide (∃ U : b, ν U = n ∧ Disjoint U.1 K)
    have hc (K L : Set Y) (hK : IsClosed K) (hL : IsClosed L) (hKL : c K = c L) : K ⊆ L := by
      intro y hy
      by_contra hyL
      obtain ⟨U, hU, hyU, hUL⟩ := hb.exists_subset_of_mem_open
        (show y ∈ Lᶜ from hyL) hL.isOpen_compl
      have h1 : c L (ν ⟨U, hU⟩) = true :=
        decide_eq_true ⟨⟨U, hU⟩, rfl, disjoint_left.2 fun x hx ↦ hUL hx⟩
      rw [← hKL] at h1
      obtain ⟨V, hV, hd⟩ := of_decide_eq_true h1
      rw [hν hV] at hd
      exact disjoint_left.1 hd hyU hy
    refine ⟨fun ξ ↦ if h : ∃ K, T K ∧ c K = π.symm ξ then h.choose else ∅, fun ξ ↦ ?_,
      fun K hK ↦ ⟨π (c K), ?_⟩⟩
    · by_cases h : ∃ K, T K ∧ c K = π.symm ξ
      · simp only [dif_pos h]
        exact h.choose_spec.1
      · simp only [dif_neg h]
        exact hT0
    · have h : ∃ L, T L ∧ c L = π.symm (π (c K)) := ⟨K, hK, by simp⟩
      simp only [dif_pos h]
      have h1 := h.choose_spec
      have h2 : c h.choose = c K := h1.2.trans (π.symm_apply_apply _)
      exact (hc _ _ h1.1.1.isClosed hK.1.isClosed h2).antisymm
        (hc _ _ hK.1.isClosed h1.1.1.isClosed h2.symm)
  have hIic (η : κ) : #(Iic η) < 𝔠 :=
    (Cardinal.mk_Iic_lt η (by simp [κ]) (hκ ▸ Cardinal.aleph0_le_continuum)).trans_eq hκ
  by_contra hcon
  have hy (η : κ) : ∃ y, ∀ ξ ≤ η, ∀ p ∈ P ξ, ¬ E.r y p := by
    by_contra! hη
    refine hcon ⟨Iic η, fun ξ ↦ P ξ.1, hIic η, fun ξ ↦ (hP _).1, fun ξ ↦ (hP _).2, fun y ↦ ?_⟩
    obtain ⟨ξ, hξ, p, hp, h⟩ := hη y
    exact ⟨⟨ξ, hξ⟩, p, hp, h⟩
  choose y hy using hy
  obtain ⟨I, _, _, _, e, f, hef⟩ := h.exists_reads fun t ↦ y (π t)
  obtain ⟨q, K, hK, hK', hq⟩ := ProjectionKeeping.exists_transversal (finitelyCut_withBot I) hD hE
    hef.continuous_value (.id _)
  obtain ⟨η, rfl⟩ := hP' K ⟨hK, hK'⟩
  let N : Set (ℕ → Bool) := {τ | π (e (q.root τ)) ∈ Iio η}
  have hIio : #(Iio η) < 𝔠 := (Cardinal.mk_Iio_lt η (by simp [κ])).trans_eq hκ
  have hN : #N < 𝔠 := by
    have hinj : Function.Injective fun τ : N ↦ (⟨π (e (q.root τ.1)), τ.2⟩ : Iio η) :=
      fun τ τ' hτ ↦ Subtype.ext (q.injective_root (hef.injective_root (π.injective
        (Subtype.ext_iff.1 hτ))))
    exact (Cardinal.mk_le_of_injective hinj).trans_lt hIio
  obtain ⟨j, hj, hj', hjN⟩ := exists_continuous_injective_notMem hN
  obtain ⟨u, τ, hu, h1⟩ := hef.exists_rel_range q hj hj'
  obtain ⟨p, hp, h2⟩ := hq u
  refine hjN τ (?_ : _ < _)
  rw [← hu, ← ProjectionKeeping.root_apply]
  refine lt_of_not_ge fun hle ↦ hy _ η hle p hp ?_
  exact h1 ▸ h2

/-- [The reading principle](hyp:h) [contradicts the continuum hypothesis](goal). -/
theorem SacksReading.aleph_one_lt_continuum (h : SacksReading) : ℵ₁ < (𝔠 : Cardinal.{0}) := by
  classical
  refine lt_of_le_of_ne Cardinal.aleph_one_le_continuum fun hCH ↦ ?_
  let E : Setoid (ℕ → Bool) :=
    { r := fun x y ↦ ∃ m, ∀ k ≥ m, x k = y k
      iseqv := ⟨fun x ↦ ⟨0, fun _ _ ↦ rfl⟩, fun ⟨m, h⟩ ↦ ⟨m, fun k hk ↦ (h k hk).symm⟩,
        fun ⟨m, h⟩ ⟨m', h'⟩ ↦ ⟨max m m', fun k hk ↦
          (h k ((le_max_left _ _).trans hk)).trans (h' k ((le_max_right _ _).trans hk))⟩⟩ }
  obtain ⟨ι, P, hι, hP, hP', hcov⟩ := h.exists_cover (E := E)
    (D := fun m ↦ {p | ∀ k ≥ m, p.1 k = p.2 k}) (fun m ↦ by
      simp only [ofPred_forall]
      exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_eq
        ((continuous_apply k).comp continuous_fst) ((continuous_apply k).comp continuous_snd))
    fun x y ↦ Iff.rfl
  have : Countable ι := by
    rw [← Cardinal.mk_le_aleph0_iff, ← Order.lt_succ_iff, Cardinal.succ_aleph0, hCH]
    exact hι
  let c (s : Finset ℕ) (x : ℕ → Bool) : ℕ → Bool := fun k ↦ xor (x k) (decide (k ∈ s))
  have hc (s : Finset ℕ) : Continuous (c s) := continuous_pi fun k ↦
    (continuous_of_discreteTopology (f := fun b : Bool ↦ xor b (decide (k ∈ s)))).comp
      (continuous_apply k)
  obtain ⟨⟨i, s⟩, x, hx⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun a : ι × Finset ℕ ↦ c a.2 ⁻¹' P a.1)
    (fun a ↦ (hP a.1).isClosed.preimage (hc a.2)) <| by
      refine eq_univ_of_forall fun x ↦ ?_
      obtain ⟨i, p, hp, m, hm⟩ := hcov x
      refine mem_iUnion.2 ⟨(i, (Finset.range m).filter fun k ↦ x k ≠ p k), ?_⟩
      have h1 : c ((Finset.range m).filter fun k ↦ x k ≠ p k) x = p := funext fun k ↦ by
        by_cases hk : k < m
        · by_cases hxp : x k = p k
          · simp [c, hxp]
          · cases hx : x k <;> cases hp : p k <;> simp_all [c]
        · simp [c, hk, hm k (not_lt.1 hk)]
      rw [mem_preimage, h1]
      exact hp
  obtain ⟨F, V, hV, hVU⟩ := isOpen_pi_iff.1 isOpen_interior x hx
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset F
  let x' := Function.update x n (!x n)
  have hx' : x' ∈ interior (c s ⁻¹' P i) := hVU fun k hk ↦ by
    have hkn : k ≠ n := fun h ↦ hn (h ▸ hk)
    simp only [x', Function.update_of_ne hkn]
    exact (hV k hk).2
  have h3 : x ∈ c s ⁻¹' P i := interior_subset hx
  have h4 : x' ∈ c s ⁻¹' P i := interior_subset hx'
  have h1 : c s x = c s x' := hP' i _ h3 _ h4 ⟨n + 1, fun k hk ↦ by
    have hkn : k ≠ n := by omega
    simp only [c, x', Function.update_of_ne hkn]⟩
  have h2 := congrFun h1 n
  simp [c, x'] at h2

end Toolkit.Foundations.Topology
