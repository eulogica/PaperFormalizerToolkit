module

public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic.Group
public import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Groups in which boundedly many translates cover each conjugacy class

Let G be a topological group in which every conjugacy class is relatively compact and the identity
has a relatively compact neighbourhood that is invariant under conjugation. Suppose that there are
a compact set K₀ and natural numbers L and r such that among any r elements of G there are two
different ones, x and y, for which no L conjugates of x⁻¹y are pairwise separated by K₀. Then G has
a subgroup H of finite index such that the commutators of the elements of H with those of G lie in
a compact set.

For discrete groups the argument is due to B. H. Neumann. An element is chosen for which the
largest number of separated conjugates is attained; the elements that nearly commute with finitely
many given elements then have uniformly bounded commutators.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

open Set Topology
open scoped Pointwise

section Combinatorics

/-- [Let R be a symmetric and reflexive relation](hyp:hR,hr). [If a finite set s of pairwise
unrelated elements](hyp:hs) [cannot be enlarged by one element](hyp:hmax), then [every element is
related to one of s](goal). -/
lemma exists_mem_related_of_maximal {X : Type*} {R : X → X → Prop} (hR : ∀ x y, R x y → R y x)
    (hr : ∀ x, R x x) {s : Finset X} (hs : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → ¬ R c d)
    (hmax : ∀ t : Finset X, t.card = s.card + 1 → ¬ ∀ c ∈ t, ∀ d ∈ t, c ≠ d → ¬ R c d) (x : X) :
    ∃ c ∈ s, R x c := by
  classical
  by_contra hcon
  push Not at hcon
  have hx : x ∉ s := fun h ↦ hcon x h (hr x)
  refine hmax (insert x s) (Finset.card_insert_of_notMem hx) fun c hc d hd hcd ↦ ?_
  rcases Finset.mem_insert.mp hc with rfl | hc
  · rcases Finset.mem_insert.mp hd with rfl | hd
    · exact (hcd rfl).elim
    · exact hcon d hd
  · rcases Finset.mem_insert.mp hd with rfl | hd
    · exact fun h ↦ hcon c ‹c ∈ s› (hR _ _ h)
    · exact hs c hc d hd hcd

/-- [Let R be a symmetric and reflexive relation](hyp:hR,hr). [Either there are L + 1 pairwise
unrelated elements, or there are at most L elements such that every element is related to one of
them](goal). -/
lemma exists_separated_or_cover {X : Type*} [Nonempty X] {R : X → X → Prop}
    (hR : ∀ x y, R x y → R y x) (hr : ∀ x, R x x) (L : ℕ) :
    (∃ s : Finset X, s.card = L + 1 ∧ ∀ c ∈ s, ∀ d ∈ s, c ≠ d → ¬ R c d) ∨
      ∃ s : Finset X, s.card ≤ L ∧ ∀ x, ∃ c ∈ s, R x c := by
  classical
  induction L with
  | zero =>
    obtain ⟨x⟩ := ‹Nonempty X›
    refine .inl ⟨{x}, by simp, fun c hc d hd hcd ↦ (hcd ?_).elim⟩
    rw [Finset.mem_singleton.mp hc, Finset.mem_singleton.mp hd]
  | succ L ih =>
    rcases ih with ⟨s, hs, hsep⟩ | ⟨s, hs, hcov⟩
    · by_cases hmax : ∀ t : Finset X, t.card = s.card + 1 → ¬ ∀ c ∈ t, ∀ d ∈ t, c ≠ d → ¬ R c d
      · exact .inr ⟨s, hs.le, exists_mem_related_of_maximal hR hr hsep hmax⟩
      · push Not at hmax
        obtain ⟨t, ht, htsep⟩ := hmax
        exact .inl ⟨t, by rw [ht, hs], htsep⟩
    · exact .inr ⟨s, hs.trans (Nat.le_succ L), hcov⟩

variable {G : Type u} [Group G]

/-- [For a colouring of a group by finitely many colours](hyp:col) [there are finitely many elements
such that every element has the colour of one of them](goal). -/
lemma exists_finset_of_coloring {ι : Type*} [Finite ι] (col : G → ι) :
    ∃ F : Finset G, ∀ g, ∃ f ∈ F, col f = col g := by
  classical
  have := Fintype.ofFinite ι
  let c (i : ι) : G := if h : ∃ g, col g = i then h.choose else 1
  refine ⟨Finset.univ.image c, fun g ↦ ⟨c (col g), Finset.mem_image_of_mem _ (Finset.mem_univ _),
    ?_⟩⟩
  have h : ∃ g', col g' = col g := ⟨g, rfl⟩
  simp only [c, dif_pos h]
  exact h.choose_spec

/-- Let (Tₘ) be [an increasing sequence of subsets of a group](hyp:hmono), [closed under
inverses](hyp:hinv), [with 1 in T₀](hyp:hone) [and TₘTₘ contained in Tₘ₊₁](hyp:hmul). [If finitely
many translates of T₀ cover the group](hyp:hF), then [some subgroup of finite index contains T₀ and
is contained in one of the Tₘ](goal). -/
theorem exists_subgroup_of_sequence {T : ℕ → Set G} (hmono : Monotone T) (hone : 1 ∈ T 0)
    (hinv : ∀ m, ∀ x ∈ T m, x⁻¹ ∈ T m) (hmul : ∀ m, ∀ x ∈ T m, ∀ y ∈ T m, x * y ∈ T (m + 1))
    {F : Finset G} (hF : ∀ g, ∃ f ∈ F, f⁻¹ * g ∈ T 0) :
    ∃ (m : ℕ) (H : Subgroup G), T 0 ⊆ H ∧ (H : Set G) ⊆ T m ∧ H.FiniteIndex := by
  classical
  let H : Subgroup G :=
    { carrier := ⋃ m, T m
      one_mem' := mem_iUnion.mpr ⟨0, hone⟩
      mul_mem' := by
        rintro x y hx hy
        obtain ⟨m, hm⟩ := mem_iUnion.mp hx
        obtain ⟨m', hm'⟩ := mem_iUnion.mp hy
        exact mem_iUnion.mpr ⟨max m m' + 1, hmul _ _ (hmono (le_max_left _ _) hm) _
          (hmono (le_max_right _ _) hm')⟩
      inv_mem' := by
        rintro x hx
        obtain ⟨m, hm⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨m, hinv m x hm⟩ }
  have hT (m) : T m ⊆ H := subset_iUnion T m
  -- Each translate of T₀ that meets H has a representative in some Tₘ.
  have h1 (f : G) : ∃ m, (∃ γ ∈ H, f⁻¹ * γ ∈ T 0) → ∃ γ ∈ T m, f⁻¹ * γ ∈ T 0 := by
    by_cases h : ∃ γ ∈ H, f⁻¹ * γ ∈ T 0
    · obtain ⟨γ, hγ, hf⟩ := h
      obtain ⟨m, hm⟩ := mem_iUnion.mp hγ
      exact ⟨m, fun _ ↦ ⟨γ, hm, hf⟩⟩
    · exact ⟨0, fun h' ↦ (h h').elim⟩
  choose m hm using h1
  let N := F.sup m
  refine ⟨N + 2, H, hT 0, fun γ hγ ↦ ?_, ?_⟩
  · obtain ⟨f, hf, hfγ⟩ := hF γ
    obtain ⟨γ', hγ', hfγ'⟩ := hm f ⟨γ, hγ, hfγ⟩
    have h2 : γ = γ' * ((f⁻¹ * γ')⁻¹ * (f⁻¹ * γ)) := by group
    rw [h2]
    refine hmul (N + 1) _ (hmono ((Finset.le_sup hf).trans (Nat.le_succ N)) hγ') _
      (hmono (Nat.succ_le_succ (Nat.zero_le N)) (hmul 0 _ (hinv 0 _ hfγ') _ hfγ))
  · have h3 : (univ : Set (G ⧸ H)) ⊆ (F.image (QuotientGroup.mk : G → G ⧸ H) : Set (G ⧸ H)) := by
      intro q _
      induction q using QuotientGroup.induction_on with
      | H g =>
        obtain ⟨f, hf, hfg⟩ := hF g
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨f, hf, QuotientGroup.eq.mpr (hT 0 hfg)⟩)
    have : Finite (G ⧸ H) := Set.finite_univ_iff.mp ((Finset.finite_toSet _).subset h3)
    exact Subgroup.finiteIndex_of_finite_quotient

end Combinatorics

variable {G : Type u} [Group G]

/-- A finite [set s of elements of a group](hyp:s) [separates the conjugates of a](goal) [modulo a
set K](hyp:K) when the quotients of the conjugates of [a](hyp:a) by two different elements of s are
not in K. -/
def SeparatesConjugates (K : Set G) (a : G) (s : Finset G) : Prop :=
  ∀ c ∈ s, ∀ d ∈ s, c ≠ d → c * a * c⁻¹ * (d * a * d⁻¹)⁻¹ ∉ K

/-- [At most L translates of a set K](hyp:K,L) [cover the conjugacy class of a](goal), with
translations by conjugates of [a](hyp:a). -/
def CoversConjugates (K : Set G) (L : ℕ) (a : G) : Prop :=
  ∃ s : Finset G, s.card ≤ L ∧ ∀ g, ∃ c ∈ s, g * a * g⁻¹ * (c * a * c⁻¹)⁻¹ ∈ K

/-- [A subset K](hyp:K) of a topological group is a [bounded invariant neighbourhood](goal) when it
is a neighbourhood of the identity with compact closure that is closed under inverses and under
conjugation. -/
structure IsBoundedInvariantNhd [TopologicalSpace G] (K : Set G) : Prop where
  isCompact_closure : IsCompact (closure K)
  mem_nhds : K ∈ 𝓝 (1 : G)
  inv_mem : ∀ x ∈ K, x⁻¹ ∈ K
  conj_mem : ∀ g, ∀ x ∈ K, g * x * g⁻¹ ∈ K

namespace IsBoundedInvariantNhd

variable [TopologicalSpace G] {K K' : Set G}

/-- [A bounded invariant neighbourhood](hyp:hK) [contains the identity](goal). -/
lemma one_mem (hK : IsBoundedInvariantNhd K) : (1 : G) ∈ K := mem_of_mem_nhds hK.mem_nhds

/-- [For a bounded invariant neighbourhood K](hyp:hK) and [xy⁻¹ in K](hyp:h), [x⁻¹y is in
K](goal). -/
lemma inv_mul_mem (hK : IsBoundedInvariantNhd K) {x y : G} (h : x * y⁻¹ ∈ K) : x⁻¹ * y ∈ K := by
  have h1 := hK.conj_mem x⁻¹ _ (hK.inv_mem _ h)
  have h2 : x⁻¹ * (x * y⁻¹)⁻¹ * x⁻¹⁻¹ = x⁻¹ * y := by group
  rwa [h2] at h1

/-- [For a bounded invariant neighbourhood K](hyp:hK) and [xy⁻¹ in K](hyp:h), [yx⁻¹ is in
K](goal). -/
lemma mul_inv_symm (hK : IsBoundedInvariantNhd K) {x y : G} (h : x * y⁻¹ ∈ K) : y * x⁻¹ ∈ K := by
  have h1 := hK.inv_mem _ h
  rwa [mul_inv_rev, inv_inv] at h1

/-- [For a bounded invariant neighbourhood K](hyp:hK), [x is contained in KK' for every x in
K](goal), when [K' is one as well](hyp:hK'). -/
lemma subset_mul (hK' : IsBoundedInvariantNhd K') : K ⊆ K * K' :=
  fun x hx ↦ ⟨x, hx, 1, hK'.one_mem, mul_one x⟩

variable [IsTopologicalGroup G] [T2Space G]

/-- [The product of two bounded invariant neighbourhoods](hyp:hK,hK') [is one](goal). -/
lemma mul (hK : IsBoundedInvariantNhd K) (hK' : IsBoundedInvariantNhd K') :
    IsBoundedInvariantNhd (K * K') where
  isCompact_closure := (hK.isCompact_closure.mul hK'.isCompact_closure).of_isClosed_subset
    isClosed_closure (closure_minimal (mul_subset_mul subset_closure subset_closure)
      (hK.isCompact_closure.mul hK'.isCompact_closure).isClosed)
  mem_nhds := Filter.mem_of_superset hK.mem_nhds hK'.subset_mul
  inv_mem := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    refine ⟨x⁻¹, hK.inv_mem x hx, x * y⁻¹ * x⁻¹, hK'.conj_mem x _ (hK'.inv_mem y hy), ?_⟩
    change x⁻¹ * (x * y⁻¹ * x⁻¹) = (x * y)⁻¹
    group
  conj_mem := by
    rintro g _ ⟨x, hx, y, hy, rfl⟩
    refine ⟨_, hK.conj_mem g x hx, _, hK'.conj_mem g y hy, ?_⟩
    change g * x * g⁻¹ * (g * y * g⁻¹) = g * (x * y) * g⁻¹
    group

end IsBoundedInvariantNhd

section Covering

variable [TopologicalSpace G] {K K' : Set G}

/-- [For a bounded invariant neighbourhood K](hyp:hK), [either some set of L + 1 elements separates
the conjugates of a modulo K, or L translates of K cover the conjugacy class of a](goal). -/
lemma exists_separatesConjugates_or_coversConjugates (hK : IsBoundedInvariantNhd K) (L : ℕ)
    (a : G) : (∃ s : Finset G, s.card = L + 1 ∧ SeparatesConjugates K a s) ∨
      CoversConjugates K L a :=
  exists_separated_or_cover (R := fun g c ↦ g * a * g⁻¹ * (c * a * c⁻¹)⁻¹ ∈ K)
    (fun _ _ h ↦ hK.mul_inv_symm h) (fun x ↦ by rw [mul_inv_cancel]; exact hK.one_mem) L

/-- [If L translates of K cover the conjugacy class of a](hyp:h), then [no set of more than L
elements separates the conjugates of a modulo KK](goal), for [a bounded invariant neighbourhood
K](hyp:hK). -/
lemma CoversConjugates.not_separatesConjugates (hK : IsBoundedInvariantNhd K) {L : ℕ} {a : G}
    (h : CoversConjugates K L a) {s : Finset G} (hs : L < s.card) :
    ¬ SeparatesConjugates (K * K) a s := by
  classical
  obtain ⟨t, ht, hcov⟩ := h
  choose c hct hc using hcov
  intro hsep
  obtain ⟨x, hx, y, hy, hxy, hcxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (ht.trans_lt hs) fun x _ ↦ hct x
  refine hsep x hx y hy hxy ⟨_, hc x, _, hK.mul_inv_symm (hc y), ?_⟩
  change x * a * x⁻¹ * (c x * a * (c x)⁻¹)⁻¹ * (c y * a * (c y)⁻¹ * (y * a * y⁻¹)⁻¹) = _
  rw [hcxy]
  group

omit [TopologicalSpace G] in
/-- [If L translates of K cover a conjugacy class](hyp:h), then [so do L' translates of
K'](goal) when [K is contained in K'](hyp:hK) and [L is at most L'](hyp:hL). -/
lemma CoversConjugates.mono {L L' : ℕ} (hK : K ⊆ K') (hL : L ≤ L') {a : G}
    (h : CoversConjugates K L a) : CoversConjugates K' L' a := by
  obtain ⟨s, hs, hcov⟩ := h
  exact ⟨s, hs.trans hL, fun g ↦ (hcov g).imp fun c hc ↦ ⟨hc.1, hK hc.2⟩⟩

/-- [If L translates of K cover the conjugacy class of a](hyp:h), then [the same holds for
a⁻¹](goal), for [a bounded invariant neighbourhood K](hyp:hK). -/
lemma CoversConjugates.inv (hK : IsBoundedInvariantNhd K) {L : ℕ} {a : G}
    (h : CoversConjugates K L a) : CoversConjugates K L a⁻¹ := by
  obtain ⟨s, hs, hcov⟩ := h
  refine ⟨s, hs, fun g ↦ (hcov g).imp fun c hc ↦ ⟨hc.1, ?_⟩⟩
  have h1 := hK.inv_mul_mem hc.2
  have h2 : g * a⁻¹ * g⁻¹ * (c * a⁻¹ * c⁻¹)⁻¹ = (g * a * g⁻¹)⁻¹ * (c * a * c⁻¹) := by group
  rwa [h2]

/-- [If L translates of K cover the conjugacy class of a](hyp:h) and [L' translates cover that of
b](hyp:h'), then [LL' translates of (KK)(KK) cover that of ab](goal), for [a bounded invariant
neighbourhood K](hyp:hK). -/
lemma CoversConjugates.mul (hK : IsBoundedInvariantNhd K) {L L' : ℕ} {a b : G}
    (h : CoversConjugates K L a) (h' : CoversConjugates K L' b) :
    CoversConjugates (K * K * (K * K)) (L * L') (a * b) := by
  classical
  obtain ⟨s, hs, hcov⟩ := h
  obtain ⟨s', hs', hcov'⟩ := h'
  choose c hcs hc using hcov
  choose c' hcs' hc' using hcov'
  let r (p : G × G) : G := if h : ∃ g, (c g, c' g) = p then h.choose else 1
  refine ⟨(s ×ˢ s').image r, Finset.card_image_le.trans ?_, fun g ↦ ⟨r (c g, c' g),
    Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hcs g, hcs' g⟩), ?_⟩⟩
  · rw [Finset.card_product]
    exact Nat.mul_le_mul hs hs'
  have hex : ∃ g', (c g', c' g') = (c g, c' g) := ⟨g, rfl⟩
  have hr : r (c g, c' g) = hex.choose := dif_pos hex
  have hspec := hex.choose_spec
  rw [hr]
  generalize hex.choose = g' at hspec ⊢
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hspec
  have h3 : g * a * g⁻¹ * (g' * a * g'⁻¹)⁻¹ ∈ K * K := by
    refine ⟨_, hc g, _, hK.mul_inv_symm (hc g'), ?_⟩
    change g * a * g⁻¹ * (c g * a * (c g)⁻¹)⁻¹ * (c g' * a * (c g')⁻¹ * (g' * a * g'⁻¹)⁻¹) = _
    rw [show c g' = c g from h1]
    group
  obtain ⟨x, hx, y, hy, hxy⟩ : g * b * g⁻¹ * (g' * b * g'⁻¹)⁻¹ ∈ K * K := by
    refine ⟨_, hc' g, _, hK.mul_inv_symm (hc' g'), ?_⟩
    change g * b * g⁻¹ * (c' g * b * (c' g)⁻¹)⁻¹ * (c' g' * b * (c' g')⁻¹ * (g' * b * g'⁻¹)⁻¹) = _
    rw [show c' g' = c' g from h2]
    group
  refine ⟨_, ⟨_, hK.conj_mem (g * a * g⁻¹) x hx, _, hK.conj_mem (g * a * g⁻¹) y hy, rfl⟩, _, h3, ?_⟩
  change g * a * g⁻¹ * x * (g * a * g⁻¹)⁻¹ * (g * a * g⁻¹ * y * (g * a * g⁻¹)⁻¹) *
    (g * a * g⁻¹ * (g' * a * g'⁻¹)⁻¹) = _
  have h4 : g * a * g⁻¹ * x * (g * a * g⁻¹)⁻¹ * (g * a * g⁻¹ * y * (g * a * g⁻¹)⁻¹) *
      (g * a * g⁻¹ * (g' * a * g'⁻¹)⁻¹) = g * a * g⁻¹ * (x * y) * (g' * a * g'⁻¹)⁻¹ := by group
  rw [h4, show x * y = _ from hxy]
  group

end Covering

section Neumann

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

omit [T2Space G] in
/-- [If there is a bounded invariant neighbourhood](hyp:hU), then [every relatively compact
set](hyp:hS) [that is invariant under conjugation](hyp:hconj) [is contained in one](goal). -/
lemma exists_isBoundedInvariantNhd_of_invariant {U : Set G} (hU : IsBoundedInvariantNhd U)
    {S : Set G} (hS : IsCompact (closure S)) (hconj : ∀ g, ∀ x ∈ S, g * x * g⁻¹ ∈ S) :
    ∃ K, IsBoundedInvariantNhd K ∧ S ⊆ K := by
  refine ⟨S ∪ S⁻¹ ∪ U, ⟨?_, Filter.mem_of_superset hU.mem_nhds subset_union_right, ?_, ?_⟩,
    subset_union_left.trans subset_union_left⟩
  · rw [closure_union, closure_union, ← inv_closure]
    exact (hS.union hS.inv).union hU.isCompact_closure
  · rintro x ((hx | hx) | hx)
    · exact .inl (.inr (by rwa [mem_inv, inv_inv]))
    · exact .inl (.inl hx)
    · exact .inr (hU.inv_mem x hx)
  · rintro g x ((hx | hx) | hx)
    · exact .inl (.inl (hconj g x hx))
    · refine .inl (.inr ?_)
      have h1 := hconj g _ hx
      have h2 : (g * x * g⁻¹)⁻¹ = g * x⁻¹ * g⁻¹ := by group
      rwa [mem_inv, h2]
    · exact .inr (hU.conj_mem g x hx)

/-- [If all conjugacy classes are relatively compact](hyp:hFC) and [there is a bounded invariant
neighbourhood](hyp:hU), then [every compact set](hyp:hS) [is contained in a bounded invariant
neighbourhood](goal). -/
lemma exists_isBoundedInvariantNhd_of_isCompact
    (hFC : ∀ a : G, IsCompact (closure (range fun x : G ↦ x * a * x⁻¹))) {U : Set G}
    (hU : IsBoundedInvariantNhd U) {S : Set G} (hS : IsCompact S) :
    ∃ K, IsBoundedInvariantNhd K ∧ S ⊆ K := by
  obtain ⟨t, -, ht⟩ := hS.elim_nhds_subcover (fun x ↦ x • U) fun x _ ↦ by
    simpa using smul_mem_nhds_smul x hU.mem_nhds
  obtain ⟨K, hK, hCK⟩ := exists_isBoundedInvariantNhd_of_invariant hU
    (S := ⋃ x ∈ t, range fun y : G ↦ y * x * y⁻¹)
    (by rw [Finset.closure_biUnion]; exact t.isCompact_biUnion fun x _ ↦ hFC x) (by
      intro g x hx
      obtain ⟨y, hy, z, rfl⟩ := mem_iUnion₂.mp hx
      refine mem_iUnion₂.mpr ⟨y, hy, g * z, ?_⟩
      change g * z * y * (g * z)⁻¹ = g * (z * y * z⁻¹) * g⁻¹
      group)
  refine ⟨K * U, hK.mul hU, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, u, hu, rfl⟩ := mem_iUnion₂.mp (ht hx)
  exact ⟨y, hCK (mem_iUnion₂.mpr ⟨y, hy, 1, by simp⟩), u, hu, rfl⟩

omit [T2Space G] in
/-- [If the conjugacy class of c is relatively compact](hyp:hc) and [K is a bounded invariant
neighbourhood](hyp:hK), then [the group has a colouring by finitely many colours such that, for f
and g of the same colour, the commutator of c and f⁻¹g is in K](goal). -/
lemma exists_coloring_commutator {K : Set G} (hK : IsBoundedInvariantNhd K) {c : G}
    (hc : IsCompact (closure (range fun x : G ↦ x * c * x⁻¹))) :
    ∃ (t : Finset G) (col : G → t), ∀ f g, col f = col g →
      c * (f⁻¹ * g) * c⁻¹ * (f⁻¹ * g)⁻¹ ∈ K := by
  obtain ⟨V, hV, hVK⟩ : ∃ V ∈ 𝓝 (1 : G), ∀ v ∈ V, ∀ w ∈ V, v / w ∈ K :=
    exists_nhds_split_inv hK.mem_nhds
  obtain ⟨t, -, ht⟩ := hc.elim_nhds_subcover (fun x ↦ x • V⁻¹) fun x _ ↦ by
    have h1 : V⁻¹ ∈ 𝓝 (1 : G) := inv_mem_nhds_one G hV
    simpa using smul_mem_nhds_smul x h1
  have h1 (g : G) : ∃ y : t, g * c * g⁻¹ ∈ y.1 • V⁻¹ := by
    obtain ⟨y, hy, h⟩ := mem_iUnion₂.mp (ht (subset_closure ⟨g, rfl⟩))
    exact ⟨⟨y, hy⟩, h⟩
  choose col hcol using h1
  refine ⟨t, col, fun f g hfg ↦ ?_⟩
  obtain ⟨v, hv, hvf⟩ := hcol f
  obtain ⟨w, hw, hwg⟩ := hcol g
  rw [hfg] at hvf
  have h2 := hK.conj_mem c _ (hK.inv_mem _ (hK.conj_mem f⁻¹ _ (hVK _ hv _ hw)))
  have h3 : v⁻¹ / w⁻¹ = (f * c * f⁻¹)⁻¹ * (g * c * g⁻¹) := by
    rw [← hvf, ← hwg]
    change _ = ((col g).1 * v)⁻¹ * ((col g).1 * w)
    rw [div_inv_eq_mul]
    group
  rw [h3] at h2
  have h4 : c * (f⁻¹ * ((f * c * f⁻¹)⁻¹ * (g * c * g⁻¹)) * f⁻¹⁻¹)⁻¹ * c⁻¹ =
      c * (f⁻¹ * g) * c⁻¹ * (f⁻¹ * g)⁻¹ := by group
  rwa [h4] at h2

/-- Let G be a group [in which every conjugacy class is relatively compact](hyp:hFC) and which [has
a bounded invariant neighbourhood of the identity](hyp:hU). Let H be [a subgroup of finite
index](hyp:hH) such that [L translates of one bounded invariant neighbourhood K cover the conjugacy
class of each element of H](hyp:hK,hcov). Then [G has a subgroup of finite index whose commutators
with the elements of G lie in one relatively compact set](goal). -/
theorem exists_subgroup_commutators_of_covers
    (hFC : ∀ a : G, IsCompact (closure (range fun x : G ↦ x * a * x⁻¹))) {U : Set G}
    (hU : IsBoundedInvariantNhd U) {H : Subgroup G} [hH : H.FiniteIndex] {K : Set G}
    (hK : IsBoundedInvariantNhd K) {L : ℕ} (hcov : ∀ a ∈ H, CoversConjugates K L a) :
    ∃ (N : Subgroup G) (C : Set G), N.FiniteIndex ∧ IsCompact (closure C) ∧
      ∀ g, ∀ x ∈ N, g * x * g⁻¹ * x⁻¹ ∈ C := by
  classical
  -- The least number of elements that never separate conjugates, for a suitable neighbourhood.
  let P (p : ℕ) : Prop := ∃ K, IsBoundedInvariantNhd K ∧
    ∀ a ∈ H, ∀ s : Finset G, s.card = p → ¬ SeparatesConjugates K a s
  have hP : ∃ p, P p := ⟨L + 1, K * K, hK.mul hK, fun a ha s hs ↦
    (hcov a ha).not_separatesConjugates hK (by lia)⟩
  obtain ⟨Q, hQ, hQsep⟩ := Nat.find_spec hP
  obtain ⟨p, hp⟩ : ∃ p, Nat.find hP = p + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 ↦ ?_
    rw [h0] at hQsep
    exact hQsep 1 H.one_mem ∅ rfl fun c hc ↦ by simp at hc
  rw [hp] at hQsep
  have hQ3 : IsBoundedInvariantNhd (Q * Q * Q) := (hQ.mul hQ).mul hQ
  obtain ⟨a, haH, s, hs, hsep⟩ : ∃ a ∈ H, ∃ s : Finset G, s.card = p ∧
      SeparatesConjugates (Q * Q * Q) a s := by
    have h1 := Nat.find_min hP (m := p) (by lia)
    by_contra hcon
    push Not at hcon
    exact h1 ⟨_, hQ3, hcon⟩
  -- A neighbourhood that contains the quotients of any two conjugates of a.
  obtain ⟨A, hA, haA⟩ := exists_isBoundedInvariantNhd_of_invariant hU (hFC a) (by
    rintro g _ ⟨y, rfl⟩
    refine ⟨g * y, ?_⟩
    change g * y * a * (g * y)⁻¹ = g * (y * a * y⁻¹) * g⁻¹
    group)
  have hAA : IsBoundedInvariantNhd (A * A) := hA.mul hA
  let B := Q * Q * (A * A)
  have hB : IsBoundedInvariantNhd B := (hQ.mul hQ).mul hAA
  -- Elements that nearly commute with those of s have commutators in B.
  have hX : ∀ x ∈ H, (∀ c ∈ s, c * x * c⁻¹ * x⁻¹ ∈ Q) → ∀ g, g * x * g⁻¹ * x⁻¹ ∈ B := by
    intro x hx hxs g
    have h1 : SeparatesConjugates Q (x * a) s := by
      intro c hc d hd hcd h
      refine hsep c hc d hd hcd ?_
      have h2 := hQ3.conj_mem x⁻¹ _ ⟨_, ⟨_, hQ.inv_mem _ (hxs c hc), _, h, rfl⟩, _, hxs d hd, rfl⟩
      refine Eq.mp (congrArg (· ∈ Q * Q * Q) ?_) h2
      change x⁻¹ * ((c * x * c⁻¹ * x⁻¹)⁻¹ * (c * (x * a) * c⁻¹ * (d * (x * a) * d⁻¹)⁻¹) *
        (d * x * d⁻¹ * x⁻¹)) * x⁻¹⁻¹ = _
      group
    obtain ⟨c, hc, h2⟩ := exists_mem_related_of_maximal
      (R := fun g c ↦ g * (x * a) * g⁻¹ * (c * (x * a) * c⁻¹)⁻¹ ∈ Q)
      (fun _ _ h ↦ hQ.mul_inv_symm h) (fun y ↦ by rw [mul_inv_cancel]; exact hQ.one_mem) h1
      (fun t ht ↦ hQsep (x * a) (H.mul_mem hx haH) t (by rw [ht, hs])) g
    have h3 : g * a * g⁻¹ * (c * a * c⁻¹)⁻¹ ∈ A * A :=
      ⟨_, haA ⟨g, rfl⟩, _, hA.inv_mem _ (haA ⟨c, rfl⟩), rfl⟩
    have h4 := hAA.conj_mem x _ (hAA.inv_mem _ h3)
    refine ⟨_, ⟨_, h2, _, hxs c hc, rfl⟩, _, h4, ?_⟩
    change g * (x * a) * g⁻¹ * (c * (x * a) * c⁻¹)⁻¹ * (c * x * c⁻¹ * x⁻¹) *
      (x * (g * a * g⁻¹ * (c * a * c⁻¹)⁻¹)⁻¹ * x⁻¹) = _
    group
  -- Finitely many translates of the set of these elements cover the group.
  choose t col hcol using fun c : G ↦ exists_coloring_commutator hQ (hFC c)
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨F, hF⟩ := exists_finset_of_coloring
    fun g : G ↦ ((fun c : s ↦ col c.1 g : ∀ c : s, t c.1), (g : G ⧸ H))
  let C (m : ℕ) : Set G := Nat.rec B (fun _ E ↦ E * E) m
  have hC (m) : IsBoundedInvariantNhd (C m) := by
    induction m with
    | zero => exact hB
    | succ m ih => exact ih.mul ih
  have hCmono : Monotone C := monotone_nat_of_le_succ fun m ↦ (hC m).subset_mul
  let T (m : ℕ) : Set G := {x | ∀ g, g * x * g⁻¹ * x⁻¹ ∈ C m}
  obtain ⟨m, N, -, hN, hfin⟩ := exists_subgroup_of_sequence (T := T)
    (fun m m' h x hx g ↦ hCmono h (hx g)) (fun g ↦ by simpa using (hC 0).one_mem) (by
      intro m x hx g
      have h1 := (hC m).conj_mem x⁻¹ _ ((hC m).inv_mem _ (hx g))
      refine Eq.mp (congrArg (· ∈ C m) ?_) h1
      group) (by
      intro m x hx y hy g
      refine ⟨_, (hC m).conj_mem (g * x * g⁻¹) _ (hy g), _, hx g, ?_⟩
      change g * x * g⁻¹ * (g * y * g⁻¹ * y⁻¹) * (g * x * g⁻¹)⁻¹ * (g * x * g⁻¹ * x⁻¹) = _
      group) (F := F) (by
      intro g
      obtain ⟨f, hf, hfg⟩ := hF g
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hfg
      exact ⟨f, hf, hX _ (QuotientGroup.eq.mp h2) fun c hc ↦
        hcol c f g (congrFun h1 ⟨c, hc⟩)⟩)
  exact ⟨N, C m, hfin, (hC m).isCompact_closure, fun g x hx ↦ hN hx g⟩

/-- Let G be a group [in which every conjugacy class is relatively compact](hyp:hFC) and which [has
a bounded invariant neighbourhood of the identity](hyp:hU). Suppose that [K₀ is compact](hyp:hK₀)
and that [among any r elements of G there are two different ones, x and y, for which no L + 1
elements separate the conjugates of x⁻¹y modulo K₀](hyp:h). Then [G has a subgroup of finite index
whose commutators with the elements of G lie in one relatively compact set](goal). -/
theorem exists_subgroup_commutators_of_not_separates
    (hFC : ∀ a : G, IsCompact (closure (range fun x : G ↦ x * a * x⁻¹))) {U : Set G}
    (hU : IsBoundedInvariantNhd U) {K₀ : Set G} (hK₀ : IsCompact K₀) {r L : ℕ}
    (h : ∀ s : Finset G, s.card = r → ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧
      ∀ t : Finset G, t.card = L + 1 → ¬ SeparatesConjugates K₀ (x⁻¹ * y) t) :
    ∃ (N : Subgroup G) (C : Set G), N.FiniteIndex ∧ IsCompact (closure C) ∧
      ∀ g, ∀ x ∈ N, g * x * g⁻¹ * x⁻¹ ∈ C := by
  classical
  obtain ⟨K, hK, hKK⟩ := exists_isBoundedInvariantNhd_of_isCompact hFC hU hK₀
  let q (m : ℕ) : Set G × ℕ := Nat.rec (K, L + 1) (fun _ p ↦ (p.1 * p.1 * (p.1 * p.1), p.2 * p.2)) m
  have hq (m) : IsBoundedInvariantNhd (q m).1 := by
    induction m with
    | zero => exact hK
    | succ m ih => exact (ih.mul ih).mul (ih.mul ih)
  let T (m : ℕ) : Set G := {a | CoversConjugates (q m).1 (q m).2 a}
  have hTinv (m) : ∀ x ∈ T m, x⁻¹ ∈ T m := fun x hx ↦ CoversConjugates.inv (hq m) hx
  have hT1 : (1 : G) ∈ T 0 := ⟨{1}, by simp [q], fun g ↦ ⟨1, by simp, by
    simpa using (hq 0).one_mem⟩⟩
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 ↦ ?_
    obtain ⟨x, hx, -⟩ := h ∅ h0.symm
    simp at hx
  -- Finitely many translates of T₀ cover the group.
  have hsym (x y : G) (hxy : y⁻¹ * x ∈ T 0) : x⁻¹ * y ∈ T 0 := by
    have h1 := hTinv 0 _ hxy
    rwa [mul_inv_rev, inv_inv] at h1
  obtain ⟨F, -, hF⟩ := (exists_separated_or_cover (R := fun x y : G ↦ y⁻¹ * x ∈ T 0) hsym
    (fun x ↦ by rw [inv_mul_cancel]; exact hT1) r).resolve_left (by
      rintro ⟨s, hs, hsep⟩
      obtain ⟨x, hx, y, hy, hxy, hno⟩ := h s hs
      refine hsep y hy x hx hxy.symm ?_
      rcases exists_separatesConjugates_or_coversConjugates hK L (x⁻¹ * y) with ⟨t, ht, h1⟩ | h1
      · exact (hno t ht fun c hc d hd hcd hK₀ ↦ h1 c hc d hd hcd (hKK hK₀)).elim
      · exact h1.mono Subset.rfl (Nat.le_succ L))
  obtain ⟨m, H, -, hH, hfin⟩ := exists_subgroup_of_sequence (T := T) (F := F)
    (monotone_nat_of_le_succ fun m x hx ↦ CoversConjugates.mono
      ((hq m).subset_mul.trans ((hq m).mul (hq m)).subset_mul) (Nat.le_mul_self _) hx) hT1 hTinv
    (fun m x hx y hy ↦ CoversConjugates.mul (hq m) hx hy) hF
  exact exists_subgroup_commutators_of_covers hFC hU (hq m) fun a ha ↦ hH ha

end Neumann

end Papers.PedersenFellMooreRanks
