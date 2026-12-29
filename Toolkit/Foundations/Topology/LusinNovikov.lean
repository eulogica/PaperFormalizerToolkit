module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Toolkit.Foundations.External.TauCeti.SetTheory.Descriptive.GZeroDichotomy
public import Toolkit.Foundations.Topology.CategoryQuantifier
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# The Lusin–Novikov theorem

Let X and Y be standard Borel spaces and let A ⊆ X × Y be a Borel set whose vertical sections are
countable. Then A is the union of countably many Borel sets, each of which contains at most one
point above every x; the projection of A to X is Borel; and there is a Borel function on the
projection whose graph lies in A (A. S. Kechris, *Classical Descriptive Set Theory*, Springer 1995,
Theorem 18.10).

The proof uses the G₀ dichotomy (A. S. Kechris, S. Solecki and S. Todorcevic, *Borel chromatic
numbers*, Adv. Math. 141 (1999), 1–44), which is copied from the Tau Ceti library. Join two points
of A if they lie above the same x and are different. If this graph has a Borel colouring by natural
numbers, then the colours give the decomposition. If not, then the dichotomy gives a continuous map
from Cantor space that sends the edges of G₀ to edges. The first coordinate of this map is constant
along G₀, hence constant on a comeagre set, because a Borel set that is invariant under finite
changes of coordinates is meagre or comeagre. The points of this comeagre set are mapped to one
countable section. So one value is taken on a nonmeagre Borel set, and this set contains an edge of
G₀; but the two ends of an edge have different values. -/

@[expose] public section

open Set TauCeti PiNat
open scoped Topology

namespace Toolkit.Foundations.Topology

section ZeroOne

/-- [A set D of Cantor space that contains either both ends or none of every edge of G₀](hyp:hD)
[does not distinguish two points that agree from the coordinate n on](goal). -/
lemma mem_iff_of_agree_of_forall_orientedGS {D : Set (ℕ → Bool)}
    (hD : ∀ a b, (a, b) ∈ orientedGS canonicalWords → (a ∈ D ↔ b ∈ D)) (n : ℕ) :
    ∀ x y : ℕ → Bool, (∀ i, n ≤ i → x i = y i) → (x ∈ D ↔ y ∈ D) := by
  induction n with
  | zero => exact fun x y h ↦ by rw [funext fun i ↦ h i (Nat.zero_le i)]
  | succ n ih =>
    intro x y h
    let t : ℕ → Bool := fun i ↦ x (n + 1 + i)
    let e (c : Bool) : ℕ → Bool := prependWord (canonicalWord n ++ [c]) t
    have hlen (c : Bool) : (canonicalWord n ++ [c]).length = n + 1 := by simp
    have he (c : Bool) (z : ℕ → Bool) (hz : z n = c) (hz' : ∀ i, n + 1 ≤ i → z i = x i) :
        z ∈ D ↔ e c ∈ D := by
      refine ih z (e c) fun i hi ↦ ?_
      rcases hi.eq_or_lt with rfl | hi
      · rw [hz]
        change c = prependWord (canonicalWord n ++ [c]) t n
        rw [prependWord_apply_of_lt (by simp)]
        simp
      · change z i = prependWord (canonicalWord n ++ [c]) t i
        rw [prependWord_apply_of_le (by rw [hlen]; exact hi), hlen, hz' i hi]
        change x i = x (n + 1 + (i - (n + 1)))
        rw [Nat.add_sub_cancel' hi]
    have hedge : e false ∈ D ↔ e true ∈ D :=
      hD _ _ (prependWord_mem_orientedGS (canonicalWord_mem_canonicalWords n) t)
    have hall (c : Bool) : e c ∈ D ↔ e false ∈ D := by
      cases c
      · rfl
      · exact hedge.symm
    rw [he (x n) x rfl fun _ _ ↦ rfl, he (y n) y rfl fun i hi ↦ (h i hi).symm, hall, hall (y n)]

/-- **Zero–one law for G₀**: [a set with the Baire property](hyp:hm) that [contains either both ends
or none of every edge of G₀](hyp:hD) is [meagre or comeagre](goal). -/
theorem isMeagre_or_mem_residual_of_forall_orientedGS {D : Set (ℕ → Bool)}
    (hm : BaireMeasurableSet D)
    (hD : ∀ a b, (a, b) ∈ orientedGS canonicalWords → (a ∈ D ↔ b ∈ D)) :
    IsMeagre D ∨ D ∈ residual (ℕ → Bool) := by
  -- The group of all homeomorphisms that preserve `D` contains the coordinate flips.
  let _ : MulAction ((ℕ → Bool) ≃ₜ (ℕ → Bool)) (ℕ → Bool) :=
    { smul := fun h x ↦ h x
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  let G : Subgroup ((ℕ → Bool) ≃ₜ (ℕ → Bool)) :=
    { carrier := {h | ∀ z, h z ∈ D ↔ z ∈ D}
      one_mem' := fun _ ↦ Iff.rfl
      mul_mem' := fun {h k} hh hk z ↦ (hh (k z)).trans (hk z)
      inv_mem' := fun {h} hh z ↦ by
        have h1 := hh (h.symm z)
        rw [h.apply_symm_apply] at h1
        exact h1.symm }
  have : ContinuousConstSMul G (ℕ → Bool) := ⟨fun g ↦ (g : (ℕ → Bool) ≃ₜ (ℕ → Bool)).continuous⟩
  have hflip (n : ℕ) : flipAt n ∈ G := fun z ↦
    mem_iff_of_agree_of_forall_orientedGS hD (n + 1) _ _ fun i hi ↦
      flipAt_apply_of_ne (Nat.lt_of_succ_le hi).ne' z
  refine isMeagre_or_mem_residual_of_invariant (G := G) (fun U V hU hV hUne hVne ↦ ?_) hm
    fun g z ↦ g.2 z
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨y, hy⟩ := hVne
  obtain ⟨_, ⟨z, n, rfl⟩, hyz, hzV⟩ :=
    (PiNat.isTopologicalBasis_cylinders fun _ ↦ Bool).exists_subset_of_mem_open hy hV
  have hmatch (m : ℕ) : ∃ g ∈ G, ∀ i < m, g x i = y i := by
    induction m with
    | zero => exact ⟨1, G.one_mem, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
    | succ m ih =>
      obtain ⟨g, hg, h1⟩ := ih
      by_cases h2 : g x m = y m
      · refine ⟨g, hg, fun i hi ↦ ?_⟩
        rcases (Nat.lt_succ_iff_lt_or_eq.mp hi) with h | rfl
        exacts [h1 i h, h2]
      · refine ⟨flipAt m * g, G.mul_mem (hflip m) hg, fun i hi ↦ ?_⟩
        change flipAt m (g x) i = y i
        rcases (Nat.lt_succ_iff_lt_or_eq.mp hi) with h | rfl
        · rw [flipAt_apply_of_ne h.ne]
          exact h1 i h
        · rw [flipAt_apply_self]
          revert h2
          cases g x i <;> cases y i <;> simp
  obtain ⟨g, hg, h1⟩ := hmatch n
  refine ⟨⟨g, hg⟩, g x, ⟨x, hx, rfl⟩, hzV ?_⟩
  exact fun i hi ↦ (h1 i hi).trans (hyz i hi)

end ZeroOne

universe u v

variable {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
  [StandardBorelSpace Y]

/-- [A Borel set A with countable vertical sections](hyp:hA,hs) [has a Borel colouring by natural
numbers such that two different points above the same x have different colours](goal). -/
theorem exists_measurable_coloring_of_countable_sections {A : Set (X × Y)} (hA : MeasurableSet A)
    (hs : ∀ x, {y | (x, y) ∈ A}.Countable) :
    ∃ c : A → ℕ, Measurable c ∧ ∀ p q : A, p.1.1 = q.1.1 → c p = c q → p = q := by
  have hZ : StandardBorelSpace A := hA.standardBorel
  let _ := upgradeStandardBorel A
  let G : SetRel A A := {p | p.1.1.1 = p.2.1.1 ∧ p.1 ≠ p.2}
  have hfst : Measurable fun p : A ↦ p.1.1 := measurable_fst.comp measurable_subtype_coe
  have hsnd : Measurable fun p : A ↦ p.1.2 := measurable_snd.comp measurable_subtype_coe
  have hG : MeasurableSet (G : Set (A × A)) :=
    (measurableSet_eq_fun (hfst.comp measurable_fst) (hfst.comp measurable_snd)).inter
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
  by_cases hcol : G.HasCountableBorelColoring
  · obtain ⟨c, hc, h1⟩ := SetRel.hasCountableBorelColoring_iff.mp hcol
    refine ⟨c, hc, fun p q hpq hcpq ↦ ?_⟩
    by_contra hne
    exact h1 (x := p) (y := q) ⟨hpq, hne⟩ hcpq
  · exfalso
    obtain ⟨φ, hφ, hedge⟩ :=
      exists_continuous_orientedGS_hom hG.analyticSet sparseWords_canonicalWords hcol
    let g : (ℕ → Bool) → X := fun a ↦ (φ a).1.1
    have hg : Measurable g := hfst.comp hφ.measurable
    have hginv (a b : ℕ → Bool) (hab : (a, b) ∈ orientedGS canonicalWords) : g a = g b :=
      (hedge hab).1
    -- The first coordinate is constant on a comeagre set.
    obtain ⟨S, hSc, hSm, hS⟩ := exists_countable_separating X MeasurableSet univ
    have hconst (s : Set X) (hs : s ∈ S) :
        ∃ c : Prop, ∀ᶠ a in residual (ℕ → Bool), (g a ∈ s ↔ c) := by
      rcases isMeagre_or_mem_residual_of_forall_orientedGS (hg (hSm s hs)).baireMeasurableSet
        fun a b hab ↦ by rw [mem_preimage, mem_preimage, hginv a b hab] with h | h
      · exact ⟨False, Filter.mem_of_superset h fun a ha ↦ iff_false_intro ha⟩
      · exact ⟨True, Filter.mem_of_superset h fun a ha ↦ iff_true_intro ha⟩
    choose! c hc using hconst
    have hall := (eventually_countable_ball hSc).2 hc
    obtain ⟨a₀, ha₀⟩ := (dense_of_mem_residual hall).nonempty
    have hall' : {a | g a = g a₀} ∈ residual (ℕ → Bool) := by
      refine Filter.mem_of_superset hall fun a ha ↦ ?_
      exact hS _ (mem_univ _) _ (mem_univ _) fun s hs ↦ (ha s hs).trans (ha₀ s hs).symm
    -- Every value of the second coordinate is taken on a meagre set, and countably many values are
    -- taken on this comeagre set.
    have hpt (y : Y) : IsMeagre {a | g a = g a₀ ∧ (φ a).1.2 = y} := by
      by_contra hn
      obtain ⟨a, ha, b, hb, hab⟩ := exists_mem_orientedGS_of_not_isMeagre
        denseWords_canonicalWords ((measurableSet_eq_fun hg measurable_const).inter
          (measurableSet_eq_fun (hsnd.comp hφ.measurable) measurable_const)).baireMeasurableSet hn
      exact (hedge hab).2 (Subtype.ext (Prod.ext (hedge hab).1 (ha.2.trans hb.2.symm)))
    have hun : IsMeagre (⋃ y ∈ {y | (g a₀, y) ∈ A}, {a | g a = g a₀ ∧ (φ a).1.2 = y}) := by
      have := (hs (g a₀)).to_subtype
      rw [biUnion_eq_iUnion]
      exact isMeagre_iUnion fun y ↦ hpt y
    refine not_isMeagre_of_isOpen_of_nonempty (H := ℕ → Bool) isOpen_univ univ_nonempty ?_
    refine ((hun.union (show IsMeagre {a | g a = g a₀}ᶜ from ?_)).mono fun a _ ↦ ?_)
    · rw [IsMeagre, compl_compl]
      exact hall'
    · by_cases ha : g a = g a₀
      · refine Or.inl (mem_iUnion₂.mpr ⟨(φ a).1.2, ?_, ha, rfl⟩)
        have h1 : ((φ a).1.1, (φ a).1.2) ∈ A := (φ a).2
        rw [mem_ofPred_eq, ← ha]
        exact h1
      · exact Or.inr ha

/-- **The Lusin–Novikov theorem**: let A be [a Borel subset of a product of two standard Borel
spaces](hyp:hA) with [countable vertical sections](hyp:hs). Then [its projection is Borel](goal:1),
[there is a Borel function on the projection whose graph lies in A](goal:2), and [A is the union of
countably many Borel sets that contain at most one point above every x](goal:3). -/
theorem lusin_novikov {A : Set (X × Y)} (hA : MeasurableSet A)
    (hs : ∀ x, {y | (x, y) ∈ A}.Countable) :
    MeasurableSet {x | ∃ y, (x, y) ∈ A} ∧
      (∃ f : {x | ∃ y, (x, y) ∈ A} → Y, Measurable f ∧ ∀ x, (x.1, f x) ∈ A) ∧
      ∃ R : ℕ → Set (X × Y), (∀ n, MeasurableSet (R n)) ∧
        (∀ n x y z, (x, y) ∈ R n → (x, z) ∈ R n → y = z) ∧ A = ⋃ n, R n := by
  classical
  obtain ⟨c, hc, hinj⟩ := exists_measurable_coloring_of_countable_sections hA hs
  have hZ : StandardBorelSpace A := hA.standardBorel
  let R (n : ℕ) : Set (X × Y) := Subtype.val '' (c ⁻¹' {n})
  have hR (n : ℕ) : MeasurableSet (R n) :=
    hA.subtype_image (hc (measurableSet_singleton n))
  have hRA (n : ℕ) : R n ⊆ A := by
    rintro _ ⟨p, _, rfl⟩
    exact p.2
  have hRinj (n : ℕ) (x : X) (y z : Y) (hy : (x, y) ∈ R n) (hz : (x, z) ∈ R n) : y = z := by
    obtain ⟨p, hp, hpe⟩ := hy
    obtain ⟨q, hq, hqe⟩ := hz
    have h1 : p = q := hinj p q (by rw [hpe, hqe]) (hp.trans hq.symm)
    rw [h1, hqe] at hpe
    exact (congrArg Prod.snd hpe).symm
  have hRU : A = ⋃ n, R n :=
    Subset.antisymm (fun p hp ↦ mem_iUnion.mpr ⟨c ⟨p, hp⟩, ⟨p, hp⟩, rfl, rfl⟩) (iUnion_subset hRA)
  -- The projection is injective on every piece.
  have hstd (n : ℕ) : StandardBorelSpace (R n) := (hR n).standardBorel
  have hemb (n : ℕ) : MeasurableEmbedding fun p : R n ↦ p.1.1 := by
    refine (measurable_fst.comp measurable_subtype_coe).measurableEmbedding fun p q hpq ↦ ?_
    have hpq : p.1.1 = q.1.1 := hpq
    refine Subtype.ext (Prod.ext hpq (hRinj n p.1.1 _ _ p.2 ?_))
    rw [hpq]
    exact q.2
  have hproj : {x | ∃ y, (x, y) ∈ A} = ⋃ n, range fun p : R n ↦ p.1.1 := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_range]
    constructor
    · rintro ⟨y, hy⟩
      rw [hRU] at hy
      obtain ⟨n, hn⟩ := mem_iUnion.mp hy
      exact ⟨n, ⟨(x, y), hn⟩, rfl⟩
    · rintro ⟨n, p, rfl⟩
      exact ⟨p.1.2, hRA n p.2⟩
  have hprojm : MeasurableSet {x | ∃ y, (x, y) ∈ A} := by
    rw [hproj]
    exact MeasurableSet.iUnion fun n ↦ (hemb n).measurableSet_range
  refine ⟨hprojm, ?_, R, hR, hRinj, hRU⟩
  rcases isEmpty_or_nonempty Y with hY | hY
  · have : IsEmpty {x | ∃ y, (x, y) ∈ A} := ⟨fun x ↦ x.2.elim fun y _ ↦ hY.elim y⟩
    exact ⟨isEmptyElim, measurable_of_empty _, isEmptyElim⟩
  have hext (n : ℕ) : ∃ h : X → Y, Measurable h ∧ ∀ x y, (x, y) ∈ R n → h x = y := by
    obtain ⟨h, hh, h1⟩ := (hemb n).exists_measurable_extend
      (measurable_snd.comp measurable_subtype_coe) fun _ ↦ hY
    exact ⟨h, hh, fun x y hxy ↦ congrFun h1 ⟨(x, y), hxy⟩⟩
  choose h hh h1 using hext
  have hex (x : {x | ∃ y, (x, y) ∈ A}) : ∃ n, x.1 ∈ range fun p : R n ↦ p.1.1 :=
    mem_iUnion.mp (hproj ▸ x.2 : x.1 ∈ ⋃ n, range fun p : R n ↦ p.1.1)
  refine ⟨fun x ↦ h (Nat.find (hex x)) x.1, ?_, fun x ↦ ?_⟩
  · exact Measurable.find (f := fun n (x : {x | ∃ y, (x, y) ∈ A}) ↦ h n x.1)
      (fun n ↦ (hh n).comp measurable_subtype_coe)
      (fun n ↦ measurable_subtype_coe (hemb n).measurableSet_range) hex
  · have h3 (n : ℕ) (hn : x.1 ∈ range fun p : R n ↦ p.1.1) : (x.1, h n x.1) ∈ A := by
      obtain ⟨p, hp⟩ := hn
      have hp : p.1.1 = x.1 := hp
      have h2 : (x.1, p.1.2) ∈ R n := by
        rw [← hp]
        exact p.2
      rw [h1 _ _ _ h2]
      exact hRA _ h2
    exact h3 _ (Nat.find_spec (hex x))

end Toolkit.Foundations.Topology
