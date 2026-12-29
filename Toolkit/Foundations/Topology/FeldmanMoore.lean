module

public import Toolkit.Foundations.Topology.LusinNovikov
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The Feldman–Moore theorem

Let E be a Borel equivalence relation with countable classes on a standard Borel space X. Then there
are countably many Borel involutions of X such that two points are equivalent if and only if one of
the involutions maps the first to the second. In particular, E is the orbit relation of a Borel
action of a countable group (J. Feldman and C. C. Moore, *Ergodic equivalence relations, cohomology,
and von Neumann algebras I*, Trans. Amer. Math. Soc. 234 (1977), 289–324, Theorem 1).

By the Lusin–Novikov theorem, E is a countable union of graphs of injective partial Borel functions.
Off the diagonal, each graph can be cut into countably many pieces whose domain and range are
disjoint. Each piece gives an involution, which exchanges the domain and the range and fixes all
other points.
-/

@[expose] public section

open Set

namespace Toolkit.Foundations.Topology

universe u v

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

/-- [A function between standard Borel spaces whose graph is Borel](hyp:h) [is Borel](goal). -/
theorem measurable_of_measurableSet_graph {Y : Type v} [MeasurableSpace Y] [StandardBorelSpace Y]
    {f : X → Y} (h : MeasurableSet {p : X × Y | f p.1 = p.2}) : Measurable f := by
  intro C hC
  have h1 : f ⁻¹' C = Prod.fst '' ({p : X × Y | f p.1 = p.2} ∩ Prod.snd ⁻¹' C) := by
    ext x
    constructor
    · exact fun hx ↦ ⟨(x, f x), ⟨rfl, hx⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hpC⟩, rfl⟩
      have hp : f p.1 = p.2 := hp
      rw [mem_preimage, hp]
      exact hpC
  rw [h1]
  refine (h.inter (measurable_snd hC)).image_of_measurable_injOn measurable_fst ?_
  rintro p ⟨hp, _⟩ q ⟨hq, _⟩ hpq
  have hp : f p.1 = p.2 := hp
  have hq : f q.1 = q.2 := hq
  exact Prod.ext hpq (by rw [← hp, ← hq, hpq])

/-- [A Borel set T of pairs](hyp:hT) that is [the graph of an injective partial function](hyp:hl,hr)
with [disjoint domain and range](hyp:hd) [is contained in the graph of a Borel involution that moves
points only along T](goal). -/
theorem exists_measurable_involution {T : Set (X × X)} (hT : MeasurableSet T)
    (hl : ∀ x y z, (x, y) ∈ T → (x, z) ∈ T → y = z) (hr : ∀ x y z, (x, z) ∈ T → (y, z) ∈ T → x = y)
    (hd : ∀ x y z, (x, y) ∈ T → (z, x) ∉ T) :
    ∃ g : X → X, Measurable g ∧ (∀ x, g (g x) = x) ∧ (∀ x y, (x, y) ∈ T → g x = y) ∧
      ∀ x, (x, g x) ∈ T ∨ (g x, x) ∈ T ∨ g x = x := by
  classical
  let W : Set (X × X) := T ∪ Prod.swap ⁻¹' T ∪
    {p | p.1 = p.2 ∧ p.1 ∉ Prod.fst '' T ∧ p.1 ∉ Prod.snd '' T}
  have hfst : MeasurableSet (Prod.fst '' T) :=
    hT.image_of_measurable_injOn measurable_fst fun p hp q hq hpq ↦ by
      have hpq : p.1 = q.1 := hpq
      refine Prod.ext hpq (hl p.1 _ _ hp ?_)
      rw [hpq]
      exact hq
  have hsnd : MeasurableSet (Prod.snd '' T) :=
    hT.image_of_measurable_injOn measurable_snd fun p hp q hq hpq ↦ by
      have hpq : p.2 = q.2 := hpq
      refine Prod.ext (hr _ _ p.2 hp ?_) hpq
      rw [hpq]
      exact hq
  have hW : MeasurableSet W :=
    (hT.union (measurable_swap hT)).union
      ((measurableSet_eq_fun measurable_fst measurable_snd).inter
        ((measurable_fst hfst).compl.inter (measurable_fst hsnd).compl))
  have hWsymm (x y : X) (h : (x, y) ∈ W) : (y, x) ∈ W := by
    rcases h with (h | h) | ⟨h, h1, h2⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · have h : x = y := h
      subst h
      exact Or.inr ⟨rfl, h1, h2⟩
  have hWuniq (x y z : X) (h : (x, y) ∈ W) (h' : (x, z) ∈ W) : y = z := by
    rcases h with (h | h) | ⟨h, h1, h2⟩ <;> rcases h' with (h' | h') | ⟨h', h1', h2'⟩
    · exact hl _ _ _ h h'
    · exact (hd _ _ _ h h').elim
    · exact (h1' ⟨_, h, rfl⟩).elim
    · exact (hd _ _ _ h' h).elim
    · exact hr _ _ _ h h'
    · exact (h2' ⟨_, h, rfl⟩).elim
    · exact (h1 ⟨_, h', rfl⟩).elim
    · exact (h2 ⟨_, h', rfl⟩).elim
    · exact (show x = y from h).symm.trans h'
  have hWex (x : X) : ∃ y, (x, y) ∈ W := by
    by_cases h1 : x ∈ Prod.fst '' T
    · obtain ⟨p, hp, rfl⟩ := h1
      exact ⟨p.2, Or.inl (Or.inl hp)⟩
    · by_cases h2 : x ∈ Prod.snd '' T
      · obtain ⟨p, hp, rfl⟩ := h2
        exact ⟨p.1, Or.inl (Or.inr hp)⟩
      · exact ⟨x, Or.inr ⟨rfl, h1, h2⟩⟩
  choose g hg using hWex
  refine ⟨g, measurable_of_measurableSet_graph ?_, fun x ↦ hWuniq _ _ _ (hg (g x))
    (hWsymm _ _ (hg x)), fun x y h ↦ hWuniq _ _ _ (hg x) (Or.inl (Or.inl h)), fun x ↦ ?_⟩
  · have h1 : {p : X × X | g p.1 = p.2} = W := by
      ext p
      constructor
      · intro hp
        have hp : g p.1 = p.2 := hp
        have h2 := hg p.1
        rw [hp] at h2
        exact h2
      · exact fun hp ↦ hWuniq _ _ _ (hg p.1) hp
    rw [h1]
    exact hW
  · rcases hg x with (h | h) | ⟨h, _, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (show x = g x from h).symm)

/-- **The Feldman–Moore theorem**: for [a Borel equivalence relation](hyp:hE) with [countable
classes](hyp:hc) on a standard Borel space, [there are countably many Borel involutions such that
two points are equivalent if and only if one of the involutions maps the first to the second](goal).
-/
theorem feldman_moore (E : Setoid X) (hE : MeasurableSet {p : X × X | E p.1 p.2})
    (hc : ∀ x, {y | E x y}.Countable) :
    ∃ g : ℕ → X → X, (∀ n, Measurable (g n)) ∧ (∀ n x, g n (g n x) = x) ∧
      ∀ x y, E x y ↔ ∃ n, g n x = y := by
  obtain ⟨-, -, R, hR, hRinj, hRU⟩ := lusin_novikov (X := X) (Y := X) hE hc
  have hRE (n : ℕ) (x y : X) (h : (x, y) ∈ R n) : E x y := by
    have h1 : (x, y) ∈ {p : X × X | E p.1 p.2} := by
      rw [hRU]
      exact mem_iUnion.mpr ⟨n, h⟩
    exact h1
  have hER (x y : X) (h : E x y) : ∃ n, (x, y) ∈ R n := by
    have h1 : (x, y) ∈ {p : X × X | E p.1 p.2} := h
    rw [hRU] at h1
    exact mem_iUnion.mp h1
  obtain ⟨f, hf, hfinj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  -- The pieces of the relation.
  let T (i : ℕ × ℕ × ℕ × Bool) : Set (X × X) :=
    (R i.1 ∩ Prod.swap ⁻¹' R i.2.1) ∩
      {p | f p.1 i.2.2.1 = i.2.2.2 ∧ f p.2 i.2.2.1 = !i.2.2.2}
  have hfk (k : ℕ) : Measurable fun x ↦ f x k := (measurable_pi_apply k).comp hf
  have hT (i : ℕ × ℕ × ℕ × Bool) : MeasurableSet (T i) :=
    ((hR _).inter (measurable_swap (hR _))).inter
      ((measurableSet_eq_fun ((hfk _).comp measurable_fst) measurable_const).inter
        (measurableSet_eq_fun ((hfk _).comp measurable_snd) measurable_const))
  have hg (i : ℕ × ℕ × ℕ × Bool) := exists_measurable_involution (hT i)
    (fun x y z h h' ↦ hRinj _ _ _ _ h.1.1 h'.1.1) (fun x y z h h' ↦ hRinj _ _ _ _ h.1.2 h'.1.2)
    (fun x y z h h' ↦ by
      have h1 : f x i.2.2.1 = i.2.2.2 := h.2.1
      have h2 : f x i.2.2.1 = !i.2.2.2 := h'.2.2
      rw [h1] at h2
      revert h2
      cases i.2.2.2 <;> simp)
  choose g hgm hgi hgT hgE using hg
  let k : Option (ℕ × ℕ × ℕ × Bool) → X → X := fun i ↦ i.elim id g
  obtain ⟨e, he⟩ := exists_surjective_nat (Option (ℕ × ℕ × ℕ × Bool))
  refine ⟨fun n ↦ k (e n), fun n ↦ ?_, fun n x ↦ ?_, fun x y ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · change Measurable (k (e n))
    cases e n with
    | none => exact measurable_id
    | some i => exact hgm i
  · change k (e n) (k (e n) x) = x
    cases e n with
    | none => rfl
    | some i => exact hgi i x
  · by_cases hxy : x = y
    · obtain ⟨n, hn⟩ := he none
      refine ⟨n, ?_⟩
      change k (e n) x = y
      rw [hn]
      exact hxy
    · obtain ⟨j, hj⟩ : ∃ j, f x j ≠ f y j := by
        by_contra hcon
        push Not at hcon
        exact hxy (hfinj (funext hcon))
      obtain ⟨n, hn⟩ := hER x y h
      obtain ⟨m, hm⟩ := hER y x (E.symm h)
      obtain ⟨l, hl⟩ := he (some (n, m, j, f x j))
      refine ⟨l, ?_⟩
      change k (e l) x = y
      rw [hl]
      refine hgT (n, m, j, f x j) x y ⟨⟨hn, hm⟩, rfl, ?_⟩
      change f y j = !f x j
      revert hj
      cases f x j <;> cases f y j <;> simp
  · rintro ⟨n, hn⟩
    have hn : k (e n) x = y := hn
    rw [← hn]
    cases e n with
    | none => exact E.refl x
    | some i =>
      change E x (g i x)
      rcases hgE i x with h | h | h
      · exact hRE _ _ _ h.1.1
      · exact hRE _ _ _ h.1.2
      · rw [h]

/-- The Feldman–Moore theorem in terms of group actions: [a Borel equivalence relation](hyp:hE) with
[countable classes](hyp:hc) on a standard Borel space [is the orbit relation of an action of the
free group on countably many generators by Borel maps](goal). -/
theorem exists_freeGroup_action_of_countable_classes (E : Setoid X)
    (hE : MeasurableSet {p : X × X | E p.1 p.2}) (hc : ∀ x, {y | E x y}.Countable) :
    ∃ φ : FreeGroup ℕ →* Equiv.Perm X, (∀ w, Measurable (φ w)) ∧
      ∀ x y, E x y ↔ ∃ w, φ w x = y := by
  obtain ⟨g, hgm, hgi, hgE⟩ := feldman_moore E hE hc
  let p (n : ℕ) : Equiv.Perm X := ⟨g n, g n, hgi n, hgi n⟩
  let φ : FreeGroup ℕ →* Equiv.Perm X := FreeGroup.lift p
  have hof (n : ℕ) : φ (FreeGroup.of n) = p n := FreeGroup.lift_apply_of
  have hinv (n : ℕ) : φ (FreeGroup.of n)⁻¹ = p n := by
    rw [map_inv, hof]
    rfl
  have hEx (n : ℕ) (x : X) : E x (p n x) := (hgE x _).mpr ⟨n, rfl⟩
  have hall (w : FreeGroup ℕ) : Measurable (φ w) ∧ ∀ x, E x (φ w x) := by
    induction w using FreeGroup.induction_on with
    | C1 =>
      rw [map_one]
      exact ⟨measurable_id, E.refl⟩
    | of n =>
      rw [hof]
      exact ⟨hgm n, hEx n⟩
    | inv_of n _ =>
      rw [hinv]
      exact ⟨hgm n, hEx n⟩
    | mul v w hv hw =>
      rw [map_mul]
      exact ⟨hv.1.comp hw.1, fun x ↦ E.trans (hw.2 x) (hv.2 (φ w x))⟩
  refine ⟨φ, fun w ↦ (hall w).1, fun x y ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · obtain ⟨n, hn⟩ := (hgE x y).mp h
    refine ⟨FreeGroup.of n, ?_⟩
    rw [hof]
    exact hn
  · rintro ⟨w, rfl⟩
    exact (hall w).2 x

end Toolkit.Foundations.Topology
