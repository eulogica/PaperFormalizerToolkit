module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalDefinableInjection
public import Papers.DixmierSpectra260926319v2.Certificate.OmegaModelNumberPredicates

/-!
# Branches of trees in ω-models

Let M be a well-founded model of ZF whose natural numbers are the standard ones. Consider finitely
many local conditions on a function w from natural numbers to natural numbers. A local condition
says that a relation, definable in M, holds between each number x and the values of w at three
numbers computed from x. If some function satisfies the conditions, then some function which belongs
to M satisfies them.

The finite sequences which satisfy the conditions as far as they are defined form a tree in M. If
the tree were well-founded in M, then it would have a rank function in M, and the values of the rank
function on the initial segments of w would form an infinite descending sequence of sets of M. So
the tree has a nonempty subset in M without minimal elements, and the leftmost branch through this
subset belongs to M. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.OmegaModel

open Papers.DixmierSpectra260926319v2.ModelTheory
open BorelRealCode.Arithmetic (StandardOmega)
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)
open Toolkit.Foundations.SetTheory.MembershipDefinability
open Toolkit.Foundations.SetTheory.MembershipRecursion
open Toolkit.Foundations.SetTheory.MembershipRank
  (exists_insert exists_iUnion exists_relation exists_membershipRelation)

universe u

/-- A local condition on a family of functions v: the relation `rel` holds between x and the values
of three of the functions at three numbers computed from x. -/
structure LocalCondition (γ : Type) where
  /-- The three functions. -/
  index : Fin 3 → γ
  /-- The arguments at which the functions are read. -/
  position : Fin 3 → ℕ → ℕ
  /-- The relation between x and the three values. -/
  rel : ℕ → ℕ → ℕ → ℕ → Prop

/-- The family v satisfies the local condition. -/
def LocalCondition.Holds {γ : Type} (c : LocalCondition γ) (v : γ → ℕ → ℕ) : Prop :=
  ∀ x, c.rel x (v (c.index 0) (c.position 0 x)) (v (c.index 1) (c.position 1 x))
    (v (c.index 2) (c.position 2 x))

variable {M : MembershipModel.{u}} {N : StandardOmega M}

/-- [Each number less than n is the numeral of a number less than n](goal). -/
lemma StandardOmega.mem_numeral_iff (hω : ∀ n x, M.mem x (N.numeral n) → M.mem x N.omega) {n : ℕ}
    {x : M.Carrier} : M.mem x (N.numeral n) ↔ ∃ k < n, x = N.numeral k := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := N.covers_omega x (hω n x hx)
    exact ⟨k, (N.numeral_mem_iff _ _).mp hx, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact (N.numeral_mem_iff _ _).mpr hk

/-- [In a transitive model, the elements of a natural number are natural numbers](goal). -/
lemma mem_omega_of_mem_numeral {carrier : Set ZFSet.{u}}
    (hTrans : ∀ ⦃x y : ZFSet.{u}⦄, y ∈ carrier → x ∈ y → x ∈ carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) (n : ℕ)
    (x : (BorelRealCode.Arithmetic.setMembershipModel carrier).Carrier)
    (hx : (BorelRealCode.Arithmetic.setMembershipModel carrier).mem x
      ((BorelRealCode.Arithmetic.standardOmegaOfTransitive carrier hTrans hOmega).numeral n)) :
    (BorelRealCode.Arithmetic.setMembershipModel carrier).mem x
      (BorelRealCode.Arithmetic.standardOmegaOfTransitive carrier hTrans hOmega).omega := by
  let N := BorelRealCode.Arithmetic.standardOmegaOfTransitive carrier hTrans hOmega
  induction n with
  | zero => exact (ZFSet.notMem_empty _ hx).elim
  | succ n ih =>
    obtain h | h := ZFSet.mem_insert_iff.mp (show x.val ∈ insert
      (BorelRealCode.Arithmetic.setNumeral n) (BorelRealCode.Arithmetic.setNumeral n) from hx)
    · exact (show x = N.numeral n from Subtype.ext h) ▸ N.numeral_mem n
    · exact ih h

/-- The relation s is the graph of the restriction of w to the numbers less than n. -/
def IsSegment (N : StandardOmega M) (w : ℕ → ℕ) (n : ℕ) (s : M.Carrier) : Prop :=
  (∀ e, M.mem e s → ∃ x y, M.IsKuratowskiPair x y e) ∧
    ∀ x y, Related M s x y ↔ ∃ k < n, x = N.numeral k ∧ y = N.numeral (w k)

lemma IsSegment.unique (hM : SatisfiesZF M) {w w' : ℕ → ℕ} {n : ℕ} {s s' : M.Carrier}
    (h : IsSegment N w n s) (h' : IsSegment N w' n s') (hw : ∀ k < n, w k = w' k) : s = s' :=
  graph_ext hM h.1 h'.1 fun x y ↦ by
    rw [h.2, h'.2]
    exact exists_congr fun k ↦ and_congr_right fun hk ↦ by rw [hw k hk]

/-- Each set of pairs which is a function on the number m with natural numbers as values is the
graph of a finite sequence. -/
lemma exists_isSegment (hω : ∀ n x, M.mem x (N.numeral n) → M.mem x N.omega) {m : ℕ}
    {s : M.Carrier} (h : ∀ e, M.mem e s → ∃ x y, M.IsKuratowskiPair x y e)
    (h' : ∀ x y, Related M s x y → M.mem x (N.numeral m) ∧ M.mem y N.omega)
    (h'' : ∀ x, M.mem x (N.numeral m) → ∃! y, Related M s x y) : ∃ g, IsSegment N g m s := by
  have hg (k : ℕ) : ∃ y : ℕ, k < m → Related M s (N.numeral k) (N.numeral y) := by
    by_cases hk : k < m
    · obtain ⟨y, hy, -⟩ := h'' _ ((N.numeral_mem_iff _ _).mpr hk)
      obtain ⟨y, rfl⟩ := N.covers_omega y (h' _ _ hy).2
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨0, fun h ↦ (hk h).elim⟩
  choose g hg using hg
  refine ⟨g, h, fun x y ↦ ⟨fun hxy ↦ ?_, ?_⟩⟩
  · obtain ⟨k, hk, rfl⟩ := (StandardOmega.mem_numeral_iff hω).mp (h' _ _ hxy).1
    exact ⟨k, hk, rfl, (h'' _ ((N.numeral_mem_iff _ _).mpr hk)).unique hxy (hg k hk)⟩
  · rintro ⟨k, hk, rfl, rfl⟩
    exact hg k hk

/-- A proper extension of a finite sequence is longer. -/
lemma IsSegment.lt (hM : SatisfiesZF M) {g g' : ℕ → ℕ} {m m' : ℕ} {s s' : M.Carrier}
    (h : IsSegment N g m s) (h' : IsSegment N g' m' s') (hs : ∀ e, M.mem e s → M.mem e s')
    (hne : s' ≠ s) : m < m' := by
  have key (k : ℕ) (hk : k < m) : k < m' ∧ g k = g' k := by
    obtain ⟨e, he, hxy⟩ := (h.2 _ _).mpr ⟨k, hk, rfl, rfl⟩
    obtain ⟨k', hk', h1, h2⟩ := (h'.2 _ _).mp ⟨e, hs e he, hxy⟩
    obtain rfl := N.numeral_injective h1
    exact ⟨hk', N.numeral_injective h2⟩
  by_contra hcon
  obtain hlt | rfl := lt_or_eq_of_le (Nat.le_of_not_lt hcon)
  · exact lt_irrefl _ (key m' hlt).1
  · exact hne (h'.unique hM h fun k hk ↦ (key k hk).2.symm)

/-- **Rank functions**: if [the relation R on P is well-founded in M](hyp:hR), then [there is a
function in M with f(y) ∈ f(x) whenever y R x](goal). -/
theorem exists_rankFunction (hM : SatisfiesZF M) {P R : M.Carrier} (hR : IsWellFoundedOn M P R) :
    ∃ F, (∀ x, M.mem x P → ∃! y, Related M F x y) ∧ ∀ x y a b, M.mem x P → M.mem y P →
      Related M R y x → Related M F x a → Related M F y b → M.mem b a := by
  let G (_ S y : M.Carrier) : Prop :=
    ∀ z, M.mem z y ↔ ∃ e, M.mem e S ∧ ∃ u, M.IsKuratowskiPair u z e
  obtain ⟨F, -, -, -, hF, hFG⟩ := exists_recursion hM hR (G := G)
    (by unfold G; membership_definable) fun x S ↦ by
      obtain ⟨y, hy⟩ := exists_iUnion hM (r := fun e z ↦ ∃ u, M.IsKuratowskiPair u z e)
        (by membership_definable) S fun e _ ↦ by
          by_cases h : ∃ u z, M.IsKuratowskiPair u z e
          · obtain ⟨u, z, h⟩ := h
            obtain ⟨p, hp⟩ := hM.pairing z z
            refine ⟨p, fun z' ↦ (hp z').trans ⟨?_, ?_⟩⟩
            · rintro (rfl | rfl) <;> exact ⟨u, h⟩
            · rintro ⟨u', h'⟩
              exact Or.inl (pair_injective hM h' h).2
          · obtain ⟨p, hp⟩ := hM.empty_set
            exact ⟨p, fun z ↦ ⟨fun hz ↦ (hp z hz).elim, fun ⟨u, hu⟩ ↦ (h ⟨u, z, hu⟩).elim⟩⟩
      exact ⟨y, hy, fun y' hy' ↦ hM.extensionality y' y fun z ↦ (hy' z).trans (hy z).symm⟩
  refine ⟨F, hF, fun x y a b hx hy hyx hxa hyb ↦ ?_⟩
  obtain ⟨S, hS⟩ := exists_isPredecessorGraph hM (P := P) (R := R) x (f := Related M F)
    (by membership_definable) fun z hz _ ↦ hF z hz
  obtain ⟨e, he⟩ := exists_pair hM y b
  exact (hFG x hx S hS a hxa b).mpr ⟨e, (hS e).mpr ⟨y, b, hy, hyx, hyb, he⟩, y, he⟩

/-- **Branches in ω-models**: let M be [a well-founded](hyp:hwf) [model of ZF](hyp:hM) with standard
natural numbers, and let K be [a definable property](hyp:hK) of elements of M. If [all finite
initial segments of some function w satisfy K](hyp:h), then [there is a function f in M all of whose
finite initial segments are contained in finite sequences with the property K](goal). -/
theorem exists_branch (hM : SatisfiesZF M) (hwf : WellFounded M.mem)
    (hω : ∀ n x, M.mem x (N.numeral n) → M.mem x N.omega) {K : M.Carrier → Prop}
    (hK : Definable₁ M K) {w : ℕ → ℕ} (h : ∀ n s, IsSegment N w n s → K s) :
    ∃ (f : ℕ → ℕ) (F : M.Carrier), (∀ e, M.mem e F → ∃ x y, M.IsKuratowskiPair x y e) ∧
      (∀ x y, Related M F x y ↔ ∃ k, x = N.numeral k ∧ y = N.numeral (f k)) ∧
      ∀ n, ∃ (g : ℕ → ℕ) (m : ℕ) (s : M.Carrier), IsSegment N g m s ∧ K s ∧ n ≤ m ∧
        ∀ k < n, g k = f k := by
  -- The tree P of the finite sequences with the property K, and the relation of proper extension.
  obtain ⟨Q, hQ⟩ := exists_product hM N.omega N.omega
  obtain ⟨pow, hpow⟩ := hM.power_set Q
  obtain ⟨P, hP⟩ := exists_separation hM (p := fun s ↦ (∃ n, M.mem n N.omega ∧
      (∀ e, M.mem e s → ∃ x y, M.IsKuratowskiPair x y e) ∧
      (∀ x y, Related M s x y → M.mem x n ∧ M.mem y N.omega) ∧
      ∀ x, M.mem x n → ∃! y, Related M s x y) ∧ K s) (by membership_definable) pow
  have hPs {s : M.Carrier} (hs : M.mem s P) : K s ∧ ∃ g m, IsSegment N g m s := by
    obtain ⟨-, ⟨n, hn, h1, h2, h3⟩, hKs⟩ := (hP s).mp hs
    obtain ⟨m, rfl⟩ := N.covers_omega n hn
    obtain ⟨g, hg⟩ := exists_isSegment hω h1 h2 h3
    exact ⟨hKs, g, m, hg⟩
  have hPi {g : ℕ → ℕ} {m : ℕ} {s : M.Carrier} (hs : IsSegment N g m s) (hKs : K s) :
      M.mem s P := by
    refine (hP s).mpr ⟨(hpow s).mpr fun e he ↦ ?_, ⟨N.numeral m, N.numeral_mem m, hs.1,
      fun x y hxy ↦ ?_, fun x hx ↦ ?_⟩, hKs⟩
    · obtain ⟨x, y, hxy⟩ := hs.1 e he
      obtain ⟨k, -, rfl, rfl⟩ := (hs.2 x y).mp ⟨e, he, hxy⟩
      exact (hQ e).mpr ⟨_, _, N.numeral_mem _, N.numeral_mem _, hxy⟩
    · obtain ⟨k, hk, rfl, rfl⟩ := (hs.2 x y).mp hxy
      exact ⟨(N.numeral_mem_iff _ _).mpr hk, N.numeral_mem _⟩
    · obtain ⟨k, hk, rfl⟩ := (StandardOmega.mem_numeral_iff hω).mp hx
      refine ⟨N.numeral (g k), (hs.2 _ _).mpr ⟨k, hk, rfl, rfl⟩, fun y hy ↦ ?_⟩
      obtain ⟨k', -, h1, rfl⟩ := (hs.2 _ _).mp hy
      rw [N.numeral_injective h1]
  obtain ⟨R, -, hR⟩ := exists_relation hM
    (r := fun s t ↦ (∀ e, M.mem e t → M.mem e s) ∧ ¬ s = t) (by membership_definable) P
  by_cases hRP : IsWellFoundedOn M P R
  · -- The ranks of the initial segments of w form a descending sequence.
    exfalso
    obtain ⟨F, hF, hFR⟩ := exists_rankFunction hM hRP
    choose s hs hs' using exists_finite_graph N hM w
    have hseg (n : ℕ) : IsSegment N w n (s n) := ⟨hs n, hs' n⟩
    have hsP (n : ℕ) : M.mem (s n) P := hPi (hseg n) (h n _ (hseg n))
    choose y hy hyu using fun n ↦ hF (s n) (hsP n)
    have hdesc (n : ℕ) : M.mem (y (n + 1)) (y n) := by
      refine hFR (s n) (s (n + 1)) _ _ (hsP n) (hsP (n + 1))
        ((hR _ _).mpr ⟨hsP _, hsP _, fun e he ↦ ?_, fun heq ↦ ?_⟩) (hy n) (hy (n + 1))
      · obtain ⟨a, b, hab⟩ := hs n e he
        obtain ⟨k, hk, rfl, rfl⟩ := (hs' n a b).mp ⟨e, he, hab⟩
        obtain ⟨e', he', hab'⟩ := (hs' (n + 1) _ _).mpr ⟨k, Nat.lt_succ_of_lt hk, rfl, rfl⟩
        rwa [pair_unique hM hab hab']
      · obtain ⟨k, hk, h1, -⟩ := (hs' n _ _).mp
          (heq ▸ (hs' (n + 1) _ _).mpr ⟨n, Nat.lt_succ_self n, rfl, rfl⟩)
        exact hk.ne' (N.numeral_injective h1)
    obtain ⟨z, ⟨n, rfl⟩, hz⟩ := hwf.has_min (Set.range y) ⟨y 0, 0, rfl⟩
    exact hz _ ⟨n + 1, rfl⟩ (hdesc n)
  · -- The leftmost branch through a set without minimal elements.
    unfold IsWellFoundedOn at hRP
    push Not at hRP
    obtain ⟨D, hDP, ⟨d₀, hd₀⟩, hD⟩ := hRP
    have hD' (n : ℕ) (d : M.Carrier) (hd : M.mem d D) : ∃ d', M.mem d' D ∧
        (∀ e, M.mem e d → M.mem e d') ∧ ∃ y, Related M d' (N.numeral n) y := by
      obtain ⟨-, g, m, hg⟩ := hPs (hDP d hd)
      obtain ⟨j, hj⟩ : ∃ j, n + 1 - m = j := ⟨_, rfl⟩
      induction j using Nat.strong_induction_on generalizing d g m with
      | _ j ih =>
        by_cases hnm : n < m
        · exact ⟨d, hd, fun e he ↦ he, _, (hg.2 _ _).mpr ⟨n, hnm, rfl, rfl⟩⟩
        · obtain ⟨d', hd', hdd'⟩ := hD d hd
          obtain ⟨-, -, h1, h2⟩ := (hR _ _).mp hdd'
          obtain ⟨-, g', m', hg'⟩ := hPs (hDP d' hd')
          have hlt := hg.lt hM hg' h1 h2
          obtain ⟨d'', hd'', h3, h4⟩ := ih (n + 1 - m') (by omega) d' hd' g' m' hg' rfl
          exact ⟨d'', hd'', fun e he ↦ h3 e (h1 e he), h4⟩
    obtain ⟨E, hEe⟩ : ∃ E : M.Carrier → M.Carrier → M.Carrier → Prop, ∀ S n y, E S n y ↔
        M.mem y N.omega ∧ ∃ d, M.mem d D ∧ (∀ e, M.mem e S → M.mem e d) ∧ Related M d n y :=
      ⟨_, fun _ _ _ ↦ Iff.rfl⟩
    have hE : Definable₃ M E := by simp only [Definable₃, hEe]; membership_definable
    obtain ⟨Rω, hRω, hwfω⟩ := exists_membershipRelation hM N.omega
    obtain ⟨F, hF0, -, -, hF, hFG⟩ := exists_recursion hM hwfω
      (G := fun n S y ↦ (E S n y ∧ ∀ z, M.mem z y → ¬ E S n z) ∨ ((¬ ∃ z, E S n z) ∧ y = S))
      (by membership_definable) fun n S ↦ by
        by_cases hex : ∃ z, E S n z
        · obtain ⟨z, hz⟩ := hex
          obtain ⟨k, rfl⟩ := N.covers_omega z ((hEe _ _ _).mp hz).1
          classical
          have hex : ∃ k, E S n (N.numeral k) := ⟨k, hz⟩
          refine ⟨N.numeral (Nat.find hex), Or.inl ⟨Nat.find_spec hex, fun z hz ↦ ?_⟩, ?_⟩
          · obtain ⟨j, hj, rfl⟩ := (StandardOmega.mem_numeral_iff hω).mp hz
            exact Nat.find_min hex hj
          · rintro y (⟨hy, hy'⟩ | ⟨hcon, -⟩)
            · obtain ⟨j, rfl⟩ := N.covers_omega y ((hEe _ _ _).mp hy).1
              refine congrArg N.numeral (le_antisymm (Nat.le_of_not_lt fun hlt ↦ ?_)
                (Nat.find_min' hex hy))
              exact hy' _ ((N.numeral_mem_iff _ _).mpr hlt) (Nat.find_spec hex)
            · exact (hcon ⟨_, hz⟩).elim
        · refine ⟨S, Or.inr ⟨hex, rfl⟩, ?_⟩
          rintro y (⟨hy, -⟩ | ⟨-, hy⟩)
          · exact (hex ⟨y, hy⟩).elim
          · exact hy
    have key (n : ℕ) : ∃ d, M.mem d D ∧ ∀ k < n, ∃ m : ℕ,
        Related M F (N.numeral k) (N.numeral m) ∧ Related M d (N.numeral k) (N.numeral m) := by
      induction n with
      | zero => exact ⟨d₀, hd₀, fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
      | succ n ih =>
        obtain ⟨d, hd, hdF⟩ := ih
        obtain ⟨S, hS⟩ := exists_isPredecessorGraph hM (P := N.omega) (R := Rω) (N.numeral n)
          (f := Related M F) (by membership_definable) fun z hz _ ↦ hF z hz
        have hSd (e : M.Carrier) (he : M.mem e S) : M.mem e d := by
          obtain ⟨y, z, hy, hyn, hyz, hp⟩ := (hS e).mp he
          obtain ⟨k, hk, rfl⟩ := (StandardOmega.mem_numeral_iff hω).mp ((hRω _ _).mp hyn).2.2
          obtain ⟨m, hm, e', he', hp'⟩ := hdF k hk
          obtain rfl := (hF _ hy).unique hyz hm
          rwa [pair_unique hM hp hp']
        obtain ⟨d', hd', hdd', y, hy⟩ := hD' n d hd
        have hyω : M.mem y N.omega := by
          obtain ⟨-, g, m, hg⟩ := hPs (hDP d' hd')
          obtain ⟨k, -, -, rfl⟩ := (hg.2 _ _).mp hy
          exact N.numeral_mem _
        have hEx : ∃ z, E S (N.numeral n) z :=
          ⟨y, (hEe _ _ _).mpr ⟨hyω, d', hd', fun e he ↦ hdd' e (hSd e he), hy⟩⟩
        obtain ⟨z, hz, -⟩ := hF _ (N.numeral_mem n)
        obtain ⟨hzE, -⟩ | ⟨hcon, -⟩ := hFG _ (N.numeral_mem n) S hS z hz
        · obtain ⟨hzω, d'', hd'', hSd'', hz''⟩ := (hEe _ _ _).mp hzE
          obtain ⟨m, rfl⟩ := N.covers_omega z hzω
          refine ⟨d'', hd'', fun k hk ↦ ?_⟩
          obtain hk | rfl := Nat.lt_succ_iff_lt_or_eq.mp hk
          · obtain ⟨m', hm', -⟩ := hdF k hk
            obtain ⟨e, he⟩ := exists_pair hM (N.numeral k) (N.numeral m')
            exact ⟨m', hm', e, hSd'' e ((hS e).mpr ⟨_, _, N.numeral_mem k, (hRω _ _).mpr
              ⟨N.numeral_mem k, N.numeral_mem n, (N.numeral_mem_iff _ _).mpr hk⟩, hm', he⟩), he⟩
          · exact ⟨m, hz, hz''⟩
        · exact (hcon hEx).elim
    have hf (n : ℕ) : ∃ m : ℕ, Related M F (N.numeral n) (N.numeral m) := by
      obtain ⟨d, -, hd⟩ := key (n + 1)
      obtain ⟨m, hm, -⟩ := hd n (Nat.lt_succ_self n)
      exact ⟨m, hm⟩
    choose f hf using hf
    refine ⟨f, F, fun e he ↦ ?_, fun x y ↦ ⟨fun hxy ↦ ?_, ?_⟩, fun n ↦ ?_⟩
    · obtain ⟨x, y, -, hxy⟩ := hF0 e he
      exact ⟨x, y, hxy⟩
    · obtain ⟨e, he, hp⟩ := hxy
      obtain ⟨x', y', hx, hp'⟩ := hF0 e he
      obtain ⟨rfl, rfl⟩ := pair_injective hM hp hp'
      obtain ⟨k, rfl⟩ := N.covers_omega x hx
      exact ⟨k, rfl, (hF _ hx).unique ⟨e, he, hp⟩ (hf k)⟩
    · rintro ⟨k, rfl, rfl⟩
      exact hf k
    · obtain ⟨d, hd, hdF⟩ := key n
      obtain ⟨hKd, g, m, hg⟩ := hPs (hDP d hd)
      have hgf (k : ℕ) (hk : k < n) : k < m ∧ g k = f k := by
        obtain ⟨j, hj, hj'⟩ := hdF k hk
        obtain ⟨k', hk', h1, h2⟩ := (hg.2 _ _).mp hj'
        obtain rfl := N.numeral_injective h1
        exact ⟨hk', N.numeral_injective
          (h2.symm.trans ((hF _ (N.numeral_mem _)).unique hj (hf _)))⟩
      refine ⟨g, m, d, hg, hKd, Nat.le_of_not_lt fun hlt ↦ ?_, fun k hk ↦ (hgf k hk).2⟩
      exact lt_irrefl _ (hgf m hlt).1

end Papers.DixmierSpectra260926319v2.Certificate.OmegaModel
