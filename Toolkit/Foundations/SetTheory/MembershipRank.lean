module

public import Toolkit.Foundations.SetTheory.MembershipRecursion

/-!
# Induction on membership and the rank function in models of set theory

Let M be a model of ZF, which may be ill-founded from outside. Each set of M lies in a transitive
set of M. So definable properties can be proved by induction on membership. The rank of a set x is
the ordinal {β : β ≤ rank y for some y in x}. One formula defines it in all models of ZF, and y ∈ x
implies rank y ∈ rank x. (T. Jech, *Set Theory*, Third Millennium Edition, Springer, 2003, Theorem
6.4 and Lemma 6.3.) -/

@[expose] public section

namespace Toolkit.Foundations.SetTheory.MembershipRank

open Papers.DixmierSpectra260926319v2.ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)
open Toolkit.Foundations.SetTheory.MembershipDefinability
open Toolkit.Foundations.SetTheory.MembershipRecursion

universe u

variable {M : MembershipModel.{u}}

/-! ### Sets built from given sets -/

lemma exists_insert (hM : SatisfiesZF M) (a b : M.Carrier) :
    ∃ c, ∀ x, M.mem x c ↔ M.mem x a ∨ x = b := by
  obtain ⟨s, hs⟩ := hM.pairing b b
  obtain ⟨p, hp⟩ := hM.pairing a s
  obtain ⟨u, hu⟩ := hM.union p
  refine ⟨u, fun x ↦ (hu x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, hxy⟩
    obtain rfl | rfl := (hp y).mp hy
    · exact Or.inl hxy
    · exact Or.inr (or_self_iff.mp ((hs x).mp hxy))
  · rintro (h | rfl)
    · exact ⟨a, (hp a).mpr (Or.inl rfl), h⟩
    · exact ⟨s, (hp s).mpr (Or.inr rfl), (hs x).mpr (Or.inl rfl)⟩

lemma exists_union (hM : SatisfiesZF M) (a b : M.Carrier) :
    ∃ c, ∀ x, M.mem x c ↔ M.mem x a ∨ M.mem x b := by
  obtain ⟨p, hp⟩ := hM.pairing a b
  obtain ⟨u, hu⟩ := hM.union p
  refine ⟨u, fun x ↦ (hu x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, hxy⟩
    obtain rfl | rfl := (hp y).mp hy
    · exact Or.inl hxy
    · exact Or.inr hxy
  · rintro (h | h)
    · exact ⟨a, (hp a).mpr (Or.inl rfl), h⟩
    · exact ⟨b, (hp b).mpr (Or.inr rfl), h⟩

/-- [A definable family of subsets of a set](hyp:hr), indexed by a set, has [a union](goal). -/
lemma exists_iUnion (hM : SatisfiesZF M) {r : M.Carrier → M.Carrier → Prop} (hr : Definable₂ M r)
    (d : M.Carrier) (h : ∀ x, M.mem x d → ∃ y, ∀ z, M.mem z y ↔ r x z) :
    ∃ u, ∀ z, M.mem z u ↔ ∃ x, M.mem x d ∧ r x z := by
  obtain ⟨b, hb⟩ := exists_replacement hM (r := fun x y ↦ ∀ z, M.mem z y ↔ r x z)
    (by membership_definable) d fun x hx ↦ by
      obtain ⟨y, hy⟩ := h x hx
      exact ⟨y, hy, fun y' hy' ↦ hM.extensionality y' y fun z ↦ (hy' z).trans (hy z).symm⟩
  obtain ⟨u, hu⟩ := hM.union b
  refine ⟨u, fun z ↦ (hu z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, hzy⟩
    obtain ⟨x, hx, hxy⟩ := (hb y).mp hy
    exact ⟨x, hx, (hxy z).mp hzy⟩
  · rintro ⟨x, hx, hxz⟩
    obtain ⟨y, hy⟩ := h x hx
    exact ⟨y, (hb y).mpr ⟨x, hx, hy⟩, (hy z).mpr hxz⟩

/-- [A definable relation](hyp:hr) on a set is given by [a set of pairs](goal). -/
lemma exists_relation (hM : SatisfiesZF M) {r : M.Carrier → M.Carrier → Prop}
    (hr : Definable₂ M r) (P : M.Carrier) :
    ∃ R, (∀ e, M.mem e R → ∃ x y, M.mem x P ∧ M.mem y P ∧ M.IsKuratowskiPair x y e) ∧
      ∀ x y, Related M R x y ↔ M.mem x P ∧ M.mem y P ∧ r x y := by
  obtain ⟨R, hR⟩ := exists_iUnion hM
    (r := fun x e ↦ ∃ y, M.mem y P ∧ r x y ∧ M.IsKuratowskiPair x y e) (by membership_definable) P
    fun x hx ↦ by
      obtain ⟨d, hd⟩ := exists_separation hM (p := fun y ↦ r x y) (by membership_definable) P
      obtain ⟨b, hb⟩ := exists_replacement hM (r := fun y e ↦ M.IsKuratowskiPair x y e)
        (by membership_definable) d fun y _ ↦ by
          obtain ⟨e, he⟩ := exists_pair hM x y
          exact ⟨e, he, fun e' he' ↦ pair_unique hM he' he⟩
      refine ⟨b, fun e ↦ (hb e).trans (exists_congr fun y ↦ ?_)⟩
      rw [hd, and_assoc]
  refine ⟨R, fun e he ↦ ?_, fun x y ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx, y, hy, -, h⟩ := (hR e).mp he
    exact ⟨x, y, hx, hy, h⟩
  · rintro ⟨e, he, hxy⟩
    obtain ⟨x', hx, y', hy, h, h'⟩ := (hR e).mp he
    obtain ⟨rfl, rfl⟩ := pair_injective hM hxy h'
    exact ⟨hx, hy, h⟩
  · rintro ⟨hx, hy, h⟩
    obtain ⟨e, he⟩ := exists_pair hM x y
    exact ⟨e, (hR e).mpr ⟨x, hx, y, hy, h, he⟩, he⟩

/-- The membership relation of a set. -/
lemma exists_membershipRelation (hM : SatisfiesZF M) (P : M.Carrier) :
    ∃ R, (∀ x y, Related M R x y ↔ M.mem x P ∧ M.mem y P ∧ M.mem x y) ∧
      IsWellFoundedOn M P R := by
  obtain ⟨R, -, hR⟩ := exists_relation hM (r := fun x y ↦ M.mem x y) (by membership_definable) P
  refine ⟨R, hR, fun D _ hD ↦ ?_⟩
  obtain ⟨x, hx, hx'⟩ := hM.foundation D hD
  exact ⟨x, hx, fun y hy hyx ↦ hx' y ((hR y x).mp hyx).2.2 hy⟩

/-! ### Transitive sets and induction on membership -/

/-- Each element of an element of t is an element of t. -/
def IsTransitive (M : MembershipModel.{u}) (t : M.Carrier) : Prop :=
  ∀ x, M.mem x t → ∀ y, M.mem y x → M.mem y t

lemma uniformlyDefinable_isTransitive :
    UniformlyDefinable fun (M : MembershipModel.{u}) (v : Fin 1 → M.Carrier) ↦
      IsTransitive M (v 0) := by
  unfold IsTransitive
  uniformly_definable

macro_rules
  | `(tactic| uniformly_definable_rule) =>
    `(tactic| refine uniformlyDefinable_isTransitive.subst₁ ?_)

macro_rules
  | `(tactic| membership_definable_rule) =>
    `(tactic| refine Definable₁.subst (uniformlyDefinable_isTransitive.definable _) ?_)

/-- [Each set of a model of ZF is contained in a transitive set of the model](goal). -/
theorem exists_isTransitive (hM : SatisfiesZF M) (a : M.Carrier) :
    ∃ t, IsTransitive M t ∧ ∀ x, M.mem x a → M.mem x t := by
  obtain ⟨i, ⟨e₀, -, he₀⟩, hi⟩ := hM.infinity
  obtain ⟨R, hR, hwf⟩ := exists_membershipRelation hM i
  -- T(n) is the union of a and of the elements of elements of T(m) for m ∈ n.
  let G (_ S T : M.Carrier) : Prop := ∀ z, M.mem z T ↔ M.mem z a ∨
    ∃ e, M.mem e S ∧ ∃ m w, M.IsKuratowskiPair m w e ∧ ∃ u, M.mem u w ∧ M.mem z u
  obtain ⟨F, -, -, -, hF, hFG⟩ := exists_recursion hM hwf (G := G)
    (by unfold G; membership_definable) fun n S ↦ by
      obtain ⟨b, hb⟩ := exists_iUnion hM
        (r := fun e z ↦ ∃ m w, M.IsKuratowskiPair m w e ∧ ∃ u, M.mem u w ∧ M.mem z u)
        (by membership_definable) S fun e _ ↦ by
          by_cases h : ∃ m w, M.IsKuratowskiPair m w e
          · obtain ⟨m, w, h⟩ := h
            obtain ⟨u, hu⟩ := hM.union w
            refine ⟨u, fun z ↦ (hu z).trans ⟨fun h' ↦ ⟨m, w, h, h'⟩, ?_⟩⟩
            rintro ⟨m', w', h', h''⟩
            obtain ⟨-, rfl⟩ := pair_injective hM h h'
            exact h''
          · obtain ⟨e₁, he₁⟩ := hM.empty_set
            exact ⟨e₁, fun z ↦ ⟨fun hz ↦ (he₁ z hz).elim, fun ⟨m, w, h', _⟩ ↦ (h ⟨m, w, h'⟩).elim⟩⟩
      obtain ⟨c, hc⟩ := exists_union hM a b
      have hc' : G n S c := fun z ↦ by rw [hc, hb]
      exact ⟨c, hc', fun c' h ↦ hM.extensionality c' c fun z ↦ (h z).trans (hc' z).symm⟩
  have key {n T : M.Carrier} (hn : M.mem n i) (hT : Related M F n T) (z : M.Carrier) :
      M.mem z T ↔ M.mem z a ∨
        ∃ m, M.mem m i ∧ M.mem m n ∧ ∃ w, Related M F m w ∧ ∃ u, M.mem u w ∧ M.mem z u := by
    obtain ⟨S, hS⟩ := exists_isPredecessorGraph hM (P := i) (R := R) n (f := Related M F)
      (by membership_definable) fun m hm _ ↦ hF m hm
    refine (hFG n hn S hS T hT z).trans (or_congr Iff.rfl ⟨?_, ?_⟩)
    · rintro ⟨e, he, m, w, hmw, h⟩
      obtain ⟨m', w', hm, hmn, h1, h2⟩ := (hS e).mp he
      obtain ⟨rfl, rfl⟩ := pair_injective hM hmw h2
      exact ⟨m, hm, ((hR m n).mp hmn).2.2, w, h1, h⟩
    · rintro ⟨m, hm, hmn, w, h1, h⟩
      obtain ⟨e, he⟩ := exists_pair hM m w
      exact ⟨e, (hS e).mpr ⟨m, w, hm, (hR m n).mpr ⟨hm, hn, hmn⟩, h1, he⟩, m, w, he, h⟩
  obtain ⟨t, ht⟩ := exists_iUnion hM (r := fun n z ↦ ∃ T, Related M F n T ∧ M.mem z T)
    (by membership_definable) i fun n hn ↦ by
      obtain ⟨T, hT, hT'⟩ := hF n hn
      refine ⟨T, fun z ↦ ⟨fun hz ↦ ⟨T, hT, hz⟩, ?_⟩⟩
      rintro ⟨T', h, hz⟩
      rwa [← hT' T' h]
  refine ⟨t, fun x hx y hyx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨n, hn, T, hT, hxT⟩ := (ht x).mp hx
    obtain ⟨s, hs, hsi⟩ := hi n hn
    obtain ⟨T', hT', -⟩ := hF s hsi
    refine (ht y).mpr ⟨s, hsi, T', hT', (key hsi hT' y).mpr (Or.inr ?_)⟩
    exact ⟨n, hn, (hs n).mpr (Or.inr rfl), T, hT, x, hxT, hyx⟩
  · obtain ⟨T, hT, -⟩ := hF e₀ he₀
    exact (ht x).mpr ⟨e₀, he₀, T, hT, (key he₀ hT x).mpr (Or.inl hx)⟩

/-- Each element of a model of ZF lies in a transitive set. -/
lemma exists_isTransitive_mem (hM : SatisfiesZF M) (a : M.Carrier) :
    ∃ t, IsTransitive M t ∧ M.mem a t := by
  obtain ⟨s, hs⟩ := hM.pairing a a
  obtain ⟨t, ht, hst⟩ := exists_isTransitive hM s
  exact ⟨t, ht, hst a ((hs a).mpr (Or.inl rfl))⟩

/-- **Induction on membership**: in a model of ZF, [a definable property](hyp:hp) which [passes from
the elements of a set to the set](hyp:h) [holds for all sets](goal). -/
theorem membership_induction (hM : SatisfiesZF M) {p : M.Carrier → Prop} (hp : Definable₁ M p)
    (h : ∀ x, (∀ y, M.mem y x → p y) → p x) (x : M.Carrier) : p x := by
  obtain ⟨t, ht, hxt⟩ := exists_isTransitive_mem hM x
  obtain ⟨R, hR, hwf⟩ := exists_membershipRelation hM t
  exact wellFounded_induction hM hwf hp (fun x hx ih ↦ h x fun y hy ↦
    ih y (ht x hx y hy) ((hR y x).mpr ⟨ht x hx y hy, hx, hy⟩)) x hxt

lemma not_mem_self (hM : SatisfiesZF M) (x : M.Carrier) : ¬ M.mem x x := by
  refine membership_induction hM (p := fun x ↦ ¬ M.mem x x) (by membership_definable)
    (fun x h hx ↦ h x hx hx) x

/-! ### Ordinals -/

/-- A transitive set of transitive sets which is linearly ordered by membership. -/
def IsOrdinal (M : MembershipModel.{u}) (α : M.Carrier) : Prop :=
  IsTransitive M α ∧ (∀ x, M.mem x α → IsTransitive M x) ∧
    ∀ x, M.mem x α → ∀ y, M.mem y α → x = y ∨ M.mem x y ∨ M.mem y x

lemma uniformlyDefinable_isOrdinal :
    UniformlyDefinable fun (M : MembershipModel.{u}) (v : Fin 1 → M.Carrier) ↦
      IsOrdinal M (v 0) := by
  unfold IsOrdinal
  uniformly_definable

macro_rules
  | `(tactic| uniformly_definable_rule) =>
    `(tactic| refine uniformlyDefinable_isOrdinal.subst₁ ?_)

macro_rules
  | `(tactic| membership_definable_rule) =>
    `(tactic| refine Definable₁.subst (uniformlyDefinable_isOrdinal.definable _) ?_)

lemma IsOrdinal.mem {α β : M.Carrier} (hα : IsOrdinal M α) (hβ : M.mem β α) : IsOrdinal M β :=
  ⟨hα.2.1 β hβ, fun x hx ↦ hα.2.1 x (hα.1 β hβ x hx), fun x hx y hy ↦
    hα.2.2 x (hα.1 β hβ x hx) y (hα.1 β hβ y hy)⟩

/-- [Two ordinals](hyp:hα,hβ) are [equal, or one is an element of the other](goal). -/
theorem IsOrdinal.trichotomy (hM : SatisfiesZF M) {α β : M.Carrier} (hα : IsOrdinal M α)
    (hβ : IsOrdinal M β) : α = β ∨ M.mem α β ∨ M.mem β α := by
  refine membership_induction hM (p := fun α ↦ IsOrdinal M α → ∀ β, IsOrdinal M β →
    α = β ∨ M.mem α β ∨ M.mem β α) (by membership_definable) (fun α ihα hα β hβ ↦ ?_) α hα β hβ
  refine membership_induction hM (p := fun β ↦ IsOrdinal M β → α = β ∨ M.mem α β ∨ M.mem β α)
    (by membership_definable) (fun β ihβ hβ ↦ ?_) β hβ
  by_cases h1 : M.mem α β
  · exact Or.inr (Or.inl h1)
  by_cases h2 : M.mem β α
  · exact Or.inr (Or.inr h2)
  refine Or.inl (hM.extensionality α β fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩)
  · obtain rfl | h | h := ihα x hx (hα.mem hx) β hβ
    · exact (h2 hx).elim
    · exact h
    · exact (h2 (hα.1 x hx β h)).elim
  · obtain rfl | h | h := ihβ x hx (hβ.mem hx)
    · exact (h1 hx).elim
    · exact (h1 (hβ.1 x hx α h)).elim
    · exact h

/-- [A transitive set of ordinals is an ordinal](goal). -/
lemma isOrdinal_of_isTransitive (hM : SatisfiesZF M) {α : M.Carrier} (h : IsTransitive M α)
    (h' : ∀ x, M.mem x α → IsOrdinal M x) : IsOrdinal M α :=
  ⟨h, fun x hx ↦ (h' x hx).1, fun x hx y hy ↦ (h' x hx).trichotomy hM (h' y hy)⟩

/-! ### The rank -/

/-- The recursion equation of the rank: γ is an element of β if and only if γ ≤ f(z) for some
element z of y. -/
def IsRankStep (M : MembershipModel.{u}) (f y β : M.Carrier) : Prop :=
  ∀ γ, M.mem γ β ↔ ∃ z, M.mem z y ∧ ∃ δ, Related M f z δ ∧ (M.mem γ δ ∨ γ = δ)

/-- The set α is the rank of x: some function on a transitive set containing x satisfies the
recursion equation of the rank and has the value α at x. -/
def IsRank (M : MembershipModel.{u}) (x α : M.Carrier) : Prop :=
  ∃ t f, IsTransitive M t ∧ M.mem x t ∧ (∀ y, M.mem y t → ∃! β, Related M f y β) ∧
    (∀ y, M.mem y t → ∀ β, Related M f y β → IsRankStep M f y β) ∧ Related M f x α

/-- The rank is defined by the same formula in all models. -/
lemma uniformlyDefinable_isRank :
    UniformlyDefinable fun (M : MembershipModel.{u}) (v : Fin 2 → M.Carrier) ↦
      IsRank M (v 0) (v 1) := by
  unfold IsRank IsRankStep
  uniformly_definable

macro_rules
  | `(tactic| uniformly_definable_rule) =>
    `(tactic| refine uniformlyDefinable_isRank.subst₂ ?_ ?_)

macro_rules
  | `(tactic| membership_definable_rule) =>
    `(tactic| refine Definable₂.subst (uniformlyDefinable_isRank.definable _) ?_ ?_)

/-- [Each set of a model of ZF has a rank](goal). -/
theorem exists_isRank (hM : SatisfiesZF M) (x : M.Carrier) : ∃ α, IsRank M x α := by
  obtain ⟨t, ht, hxt⟩ := exists_isTransitive_mem hM x
  obtain ⟨R, hR, hwf⟩ := exists_membershipRelation hM t
  let G (_ S β : M.Carrier) : Prop := ∀ γ, M.mem γ β ↔
    ∃ e, M.mem e S ∧ ∃ z δ, M.IsKuratowskiPair z δ e ∧ (M.mem γ δ ∨ γ = δ)
  obtain ⟨F, -, -, -, hF, hFG⟩ := exists_recursion hM hwf (G := G)
    (by unfold G; membership_definable) fun y S ↦ by
      obtain ⟨b, hb⟩ := exists_iUnion hM
        (r := fun e γ ↦ ∃ z δ, M.IsKuratowskiPair z δ e ∧ (M.mem γ δ ∨ γ = δ))
        (by membership_definable) S fun e _ ↦ by
          by_cases h : ∃ z δ, M.IsKuratowskiPair z δ e
          · obtain ⟨z, δ, h⟩ := h
            obtain ⟨u, hu⟩ := exists_insert hM δ δ
            refine ⟨u, fun γ ↦ (hu γ).trans ⟨fun h' ↦ ⟨z, δ, h, h'⟩, ?_⟩⟩
            rintro ⟨z', δ', h', h''⟩
            obtain ⟨-, rfl⟩ := pair_injective hM h h'
            exact h''
          · obtain ⟨e₁, he₁⟩ := hM.empty_set
            exact ⟨e₁, fun z ↦ ⟨fun hz ↦ (he₁ z hz).elim, fun ⟨m, w, h', _⟩ ↦ (h ⟨m, w, h'⟩).elim⟩⟩
      exact ⟨b, hb, fun b' h ↦ hM.extensionality b' b fun z ↦ (h z).trans (hb z).symm⟩
  obtain ⟨α, hα, -⟩ := hF x hxt
  refine ⟨α, t, F, ht, hxt, hF, fun y hy β hβ γ ↦ ?_, hα⟩
  obtain ⟨S, hS⟩ := exists_isPredecessorGraph hM (P := t) (R := R) y (f := Related M F)
    (by membership_definable) fun m hm _ ↦ hF m hm
  refine (hFG y hy S hS β hβ γ).trans ⟨?_, ?_⟩
  · rintro ⟨e, he, z, δ, hzδ, h⟩
    obtain ⟨z', δ', hz, hzy, h1, h2⟩ := (hS e).mp he
    obtain ⟨rfl, rfl⟩ := pair_injective hM hzδ h2
    exact ⟨z, ((hR z y).mp hzy).2.2, δ, h1, h⟩
  · rintro ⟨z, hzy, δ, h1, h⟩
    have hz := ht y hy z hzy
    obtain ⟨e, he⟩ := exists_pair hM z δ
    exact ⟨e, (hS e).mpr ⟨z, δ, hz, (hR z y).mpr ⟨hz, hy, hzy⟩, h1, he⟩, z, δ, he, h⟩

/-- [Two functions which satisfy the recursion equation of the rank on transitive sets](hyp:h,h')
[agree at the common points](goal). -/
lemma rank_agree (hM : SatisfiesZF M) {t f t' f' : M.Carrier} (ht : IsTransitive M t)
    (hf : ∀ y, M.mem y t → ∃! β, Related M f y β)
    (h : ∀ y, M.mem y t → ∀ β, Related M f y β → IsRankStep M f y β) (ht' : IsTransitive M t')
    (hf' : ∀ y, M.mem y t' → ∃! β, Related M f' y β)
    (h' : ∀ y, M.mem y t' → ∀ β, Related M f' y β → IsRankStep M f' y β) (x : M.Carrier) :
    M.mem x t → M.mem x t' → ∀ α α', Related M f x α → Related M f' x α' → α = α' := by
  refine membership_induction hM (p := fun x ↦ M.mem x t → M.mem x t' →
    ∀ α α', Related M f x α → Related M f' x α' → α = α') (by membership_definable)
    (fun x ih hx hx' α α' hα hα' ↦ hM.extensionality α α' fun γ ↦ ?_) x
  rw [h x hx α hα γ, h' x hx' α' hα' γ]
  refine exists_congr fun z ↦ and_congr_right fun hz ↦ ?_
  have hzt := ht x hx z hz
  have hzt' := ht' x hx' z hz
  obtain ⟨δ, hδ, hδu⟩ := hf z hzt
  obtain ⟨δ', hδ', hδu'⟩ := hf' z hzt'
  have h1 : δ = δ' := ih z hz hzt hzt' δ δ' hδ hδ'
  constructor
  · rintro ⟨ε, hε, hγ⟩
    rw [hδu ε hε, h1] at hγ
    exact ⟨δ', hδ', hγ⟩
  · rintro ⟨ε, hε, hγ⟩
    rw [hδu' ε hε, ← h1] at hγ
    exact ⟨δ, hδ, hγ⟩

/-- [The rank is unique](goal). -/
theorem IsRank.unique (hM : SatisfiesZF M) {x α α' : M.Carrier} (h : IsRank M x α)
    (h' : IsRank M x α') : α = α' := by
  obtain ⟨t, f, ht, hx, hf, hr, hα⟩ := h
  obtain ⟨t', f', ht', hx', hf', hr', hα'⟩ := h'
  exact rank_agree hM ht hf hr ht' hf' hr' x hx hx' α α' hα hα'

/-- **The equation of the rank**: if [α is the rank of x](hyp:h), then [the elements of α are the
sets γ with γ ≤ rank z for some element z of x](goal). -/
theorem IsRank.mem_iff (hM : SatisfiesZF M) {x α : M.Carrier} (h : IsRank M x α) (γ : M.Carrier) :
    M.mem γ α ↔ ∃ z, M.mem z x ∧ ∃ δ, IsRank M z δ ∧ (M.mem γ δ ∨ γ = δ) := by
  obtain ⟨t, f, ht, hx, hf, hr, hα⟩ := h
  refine (hr x hx α hα γ).trans (exists_congr fun z ↦ and_congr_right fun hz ↦ ?_)
  have hzt := ht x hx z hz
  refine exists_congr fun δ ↦ and_congr_left fun _ ↦ ⟨fun hδ ↦ ⟨t, f, ht, hzt, hf, hr, hδ⟩, ?_⟩
  intro hδ
  obtain ⟨δ', hδ', -⟩ := hf z hzt
  rwa [hδ.unique hM ⟨t, f, ht, hzt, hf, hr, hδ'⟩]

/-- [The rank of an element](hyp:hy) is [an element of the rank](goal). -/
theorem IsRank.mem (hM : SatisfiesZF M) {x y α β : M.Carrier} (hα : IsRank M x α)
    (hβ : IsRank M y β) (hy : M.mem y x) : M.mem β α :=
  (hα.mem_iff hM β).mpr ⟨y, hy, β, hβ, Or.inr rfl⟩

/-- [The rank is an ordinal](goal). -/
theorem IsRank.isOrdinal (hM : SatisfiesZF M) {x α : M.Carrier} (h : IsRank M x α) :
    IsOrdinal M α := by
  refine membership_induction hM (p := fun x ↦ ∀ α, IsRank M x α → IsOrdinal M α)
    (by membership_definable) (fun x ih α h ↦ ?_) x α h
  refine isOrdinal_of_isTransitive hM (fun γ hγ ε hε ↦ ?_) fun γ hγ ↦ ?_
  · obtain ⟨z, hz, δ, hδ, hγδ⟩ := (h.mem_iff hM γ).mp hγ
    refine (h.mem_iff hM ε).mpr ⟨z, hz, δ, hδ, Or.inl ?_⟩
    obtain hγδ | rfl := hγδ
    · exact (ih z hz δ hδ).1 γ hγδ ε hε
    · exact hε
  · obtain ⟨z, hz, δ, hδ, hγδ⟩ := (h.mem_iff hM γ).mp hγ
    obtain hγδ | rfl := hγδ
    · exact (ih z hz δ hδ).mem hγδ
    · exact ih z hz γ hδ

end Toolkit.Foundations.SetTheory.MembershipRank
