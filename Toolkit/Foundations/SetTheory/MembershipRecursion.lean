module

public import Toolkit.Foundations.SetTheory.MembershipDefinability

/-!
# Well-founded recursion inside a model of set theory

Let M be a model of ZF, which may be ill-founded from outside. Let P be a set in M and R a relation
on P in M such that every nonempty subset of P in M has an R-minimal element. For a definable
operation G on pairs of sets there is exactly one function F in M on P with F(x) = G(x, F restricted
to the R-predecessors of x). This is Theorem 6.11 of T. Jech, *Set Theory* (Third Millennium
Edition, Springer, 2003), inside M.

The proof is the usual one. Two solutions on sets closed under predecessors agree on the common part
of their domains, by induction on R. So the values of all these solutions define a function on the
set of points where one of them is defined, and by induction this set is P. Separation and
Replacement apply because all properties that occur are definable.
-/

@[expose] public section

namespace Toolkit.Foundations.SetTheory.MembershipRecursion

open Papers.DixmierSpectra260926319v2.ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)
open Toolkit.Foundations.SetTheory.MembershipDefinability

universe u

/-! ### Pairs and relations -/

section Pairs

variable {M : MembershipModel.{u}}

lemma exists_pair (hM : SatisfiesZF M) (x y : M.Carrier) : ∃ p, M.IsKuratowskiPair x y p := by
  obtain ⟨s, hs⟩ := hM.pairing x x
  obtain ⟨t, ht⟩ := hM.pairing x y
  obtain ⟨p, hp⟩ := hM.pairing s t
  exact ⟨p, s, t, fun z ↦ (hs z).trans (or_self_iff), ht, hp⟩

lemma pair_unique (hM : SatisfiesZF M) {x y p q : M.Carrier} (hp : M.IsKuratowskiPair x y p)
    (hq : M.IsKuratowskiPair x y q) : p = q := by
  obtain ⟨s, t, hs, ht, hp⟩ := hp
  obtain ⟨s', t', hs', ht', hq⟩ := hq
  have h1 : s = s' := hM.extensionality s s' fun z ↦ (hs z).trans (hs' z).symm
  have h2 : t = t' := hM.extensionality t t' fun z ↦ (ht z).trans (ht' z).symm
  exact hM.extensionality p q fun z ↦ by rw [hp, hq, h1, h2]

lemma pair_injective (hM : SatisfiesZF M) {x y x' y' p : M.Carrier}
    (h : M.IsKuratowskiPair x y p) (h' : M.IsKuratowskiPair x' y' p) : x = x' ∧ y = y' := by
  obtain ⟨s, t, hs, ht, hp⟩ := h
  obtain ⟨s', t', hs', ht', hp'⟩ := h'
  have hx : x = x' := by
    obtain h1 | h1 := (hp s').mp ((hp' s').mpr (Or.inl rfl))
    · exact ((hs' x).mp (h1 ▸ (hs x).mpr rfl))
    · exact ((hs' x).mp (h1 ▸ (ht x).mpr (Or.inl rfl)))
  refine ⟨hx, ?_⟩
  subst hx
  have hst : s = s' := hM.extensionality s s' fun z ↦ (hs z).trans (hs' z).symm
  subst hst
  have h1 : t = t' := by
    obtain h1 | h1 := (hp t').mp ((hp' t').mpr (Or.inr rfl))
    · obtain h2 | h2 := (hp' t).mp ((hp t).mpr (Or.inr rfl))
      · rw [h1, h2]
      · exact h2
    · exact h1.symm
  subst h1
  obtain h2 | h2 := (ht' y).mp ((ht y).mpr (Or.inr rfl))
  · obtain h3 | h3 := (ht y').mp ((ht' y').mpr (Or.inr rfl))
    · rw [h2, h3]
    · exact h3.symm
  · exact h2

/-- The set R contains the pair of x and y. For a function g in the model, `Related M g x y` means
g(x) = y. -/
def Related (M : MembershipModel.{u}) (R x y : M.Carrier) : Prop :=
  ∃ e, M.mem e R ∧ M.IsKuratowskiPair x y e

lemma uniformlyDefinable_related :
    UniformlyDefinable fun (M : MembershipModel.{u}) (v : Fin 3 → M.Carrier) ↦
      Related M (v 0) (v 1) (v 2) := by
  unfold Related
  uniformly_definable

end Pairs

macro_rules
  | `(tactic| uniformly_definable_rule) =>
    `(tactic| refine uniformlyDefinable_related.subst₃ ?_ ?_ ?_)

macro_rules
  | `(tactic| membership_definable_rule) =>
    `(tactic| refine Definable₃.subst (uniformlyDefinable_related.definable _) ?_ ?_ ?_)

/-- The relation R has a minimal element in each nonempty subset of P in the model. -/
def IsWellFoundedOn (M : MembershipModel.{u}) (P R : M.Carrier) : Prop :=
  ∀ D, (∀ x, M.mem x D → M.mem x P) → (∃ x, M.mem x D) →
    ∃ x, M.mem x D ∧ ∀ y, M.mem y D → ¬ Related M R y x

variable {M : MembershipModel.{u}}

/-! ### Graphs of definable functions -/

/-- [Two sets of pairs](hyp:hg,hg') with [the same pairs](hyp:h) are [equal](goal). -/
lemma graph_ext (hM : SatisfiesZF M) {g g' : M.Carrier}
    (hg : ∀ e, M.mem e g → ∃ x y, M.IsKuratowskiPair x y e)
    (hg' : ∀ e, M.mem e g' → ∃ x y, M.IsKuratowskiPair x y e)
    (h : ∀ x y, Related M g x y ↔ Related M g' x y) : g = g' := by
  refine hM.extensionality g g' fun e ↦ ⟨fun he ↦ ?_, fun he ↦ ?_⟩
  · obtain ⟨x, y, hxy⟩ := hg e he
    obtain ⟨e', he', hxy'⟩ := (h x y).mp ⟨e, he, hxy⟩
    rwa [pair_unique hM hxy hxy']
  · obtain ⟨x, y, hxy⟩ := hg' e he
    obtain ⟨e', he', hxy'⟩ := (h x y).mpr ⟨e, he, hxy⟩
    rwa [pair_unique hM hxy hxy']

/-- [A definable function on a set](hyp:hr,hd) has [a graph in the model](goal). -/
theorem exists_graph (hM : SatisfiesZF M) {r : M.Carrier → M.Carrier → Prop}
    (hr : Definable₂ M r) (d : M.Carrier) (hd : ∀ x, M.mem x d → ∃! y, r x y) :
    ∃ g, (∀ e, M.mem e g ↔ ∃ x y, M.mem x d ∧ r x y ∧ M.IsKuratowskiPair x y e) ∧
      ∀ x y, Related M g x y ↔ M.mem x d ∧ r x y := by
  obtain ⟨g, hg⟩ := exists_replacement hM
    (r := fun x e ↦ ∃ y, r x y ∧ M.IsKuratowskiPair x y e) (by membership_definable) d
    (fun x hx ↦ by
      obtain ⟨y, hy, hy'⟩ := hd x hx
      obtain ⟨e, he⟩ := exists_pair hM x y
      refine ⟨e, ⟨y, hy, he⟩, ?_⟩
      rintro e' ⟨y', hxy', he'⟩
      rw [hy' y' hxy'] at he'
      exact pair_unique hM he' he)
  have hg' (e : M.Carrier) :
      M.mem e g ↔ ∃ x y, M.mem x d ∧ r x y ∧ M.IsKuratowskiPair x y e := by
    rw [hg]
    exact ⟨fun ⟨x, hx, y, h⟩ ↦ ⟨x, y, hx, h⟩, fun ⟨x, y, hx, h⟩ ↦ ⟨x, hx, y, h⟩⟩
  refine ⟨g, hg', fun x y ↦ ⟨?_, fun ⟨hx, hxy⟩ ↦ ?_⟩⟩
  · rintro ⟨e, he, hxy⟩
    obtain ⟨x', y', hx', hxy', he'⟩ := (hg' e).mp he
    obtain ⟨rfl, rfl⟩ := pair_injective hM hxy he'
    exact ⟨hx', hxy'⟩
  · obtain ⟨e, he⟩ := exists_pair hM x y
    exact ⟨e, (hg' e).mpr ⟨x, y, hx, hxy, he⟩, he⟩

/-! ### Induction -/

/-- **Induction** along [an internally well-founded relation](hyp:hwf): if [a definable property
passes from the predecessors of a point to the point](hyp:hp,h), then [it holds on the whole
set](goal). -/
theorem wellFounded_induction (hM : SatisfiesZF M) {P R : M.Carrier}
    (hwf : IsWellFoundedOn M P R) {p : M.Carrier → Prop} (hp : Definable₁ M p)
    (h : ∀ x, M.mem x P → (∀ y, M.mem y P → Related M R y x → p y) → p x) :
    ∀ x, M.mem x P → p x := by
  obtain ⟨D, hD⟩ := exists_separation hM (p := fun x ↦ ¬ p x) (by membership_definable) P
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx, hpx⟩ := hcon
  obtain ⟨y, hy, hy'⟩ := hwf D (fun x hx ↦ ((hD x).mp hx).1) ⟨x, (hD x).mpr ⟨hx, hpx⟩⟩
  obtain ⟨hyP, hpy⟩ := (hD y).mp hy
  refine hpy (h y hyP fun z hz hzy ↦ ?_)
  by_contra hpz
  exact hy' z ((hD z).mpr ⟨hz, hpz⟩) hzy

/-! ### Recursion -/

/-- S is the graph of the restriction of f to the R-predecessors of x in P. -/
def IsPredecessorGraph (M : MembershipModel.{u}) (P R : M.Carrier)
    (f : M.Carrier → M.Carrier → Prop) (x S : M.Carrier) : Prop :=
  ∀ e, M.mem e S ↔
    ∃ y z, M.mem y P ∧ Related M R y x ∧ f y z ∧ M.IsKuratowskiPair y z e

lemma isPredecessorGraph_congr {P R x S : M.Carrier} {f g : M.Carrier → M.Carrier → Prop}
    (h : ∀ y, M.mem y P → Related M R y x → ∀ z, f y z ↔ g y z) :
    IsPredecessorGraph M P R f x S ↔ IsPredecessorGraph M P R g x S := by
  refine forall_congr' fun e ↦ iff_congr Iff.rfl (exists_congr fun y ↦ exists_congr fun z ↦ ?_)
  exact and_congr_right fun hy ↦ and_congr_right fun hyx ↦ and_congr_left fun _ ↦ h y hy hyx z

lemma exists_isPredecessorGraph (hM : SatisfiesZF M) {P R : M.Carrier} (x : M.Carrier)
    {f : M.Carrier → M.Carrier → Prop} (hf : Definable₂ M f)
    (h : ∀ y, M.mem y P → Related M R y x → ∃! z, f y z) :
    ∃ S, IsPredecessorGraph M P R f x S := by
  obtain ⟨d, hd⟩ := exists_separation hM (p := fun y ↦ Related M R y x)
    (by membership_definable) P
  obtain ⟨S, hS, -⟩ := exists_graph hM hf d fun y hy ↦ h y ((hd y).mp hy).1 ((hd y).mp hy).2
  refine ⟨S, fun e ↦ (hS e).trans ?_⟩
  simp only [hd, and_assoc]

lemma isPredecessorGraph_unique (hM : SatisfiesZF M) {P R x S S' : M.Carrier}
    {f : M.Carrier → M.Carrier → Prop} (h : IsPredecessorGraph M P R f x S)
    (h' : IsPredecessorGraph M P R f x S') : S = S' :=
  hM.extensionality S S' fun e ↦ (h e).trans (h' e).symm

/-- The set F is a function on the subset d of P, which is closed under predecessors, and satisfies
the recursion equation with the operation G. -/
def IsPartialSolution (M : MembershipModel.{u}) (P R : M.Carrier)
    (G : M.Carrier → M.Carrier → M.Carrier → Prop) (d F : M.Carrier) : Prop :=
  (∀ x, M.mem x d → M.mem x P) ∧
  (∀ x, M.mem x d → ∀ y, M.mem y P → Related M R y x → M.mem y d) ∧
  (∀ x, M.mem x d → ∃! y, Related M F x y) ∧
  ∀ x, M.mem x d → ∀ S, IsPredecessorGraph M P R (Related M F) x S →
    ∀ y, Related M F x y → G x S y

section Recursion

variable {P R : M.Carrier} {G : M.Carrier → M.Carrier → M.Carrier → Prop}

/-- [Two partial solutions](hyp:h,h') [agree on the common part of their domains](goal). -/
lemma IsPartialSolution.agree (hM : SatisfiesZF M) (hwf : IsWellFoundedOn M P R)
    (hG : ∀ x S y y', G x S y → G x S y' → y = y') {d F d' F' : M.Carrier}
    (h : IsPartialSolution M P R G d F) (h' : IsPartialSolution M P R G d' F') {x y : M.Carrier}
    (hx : M.mem x d) (hx' : M.mem x d') (hxy : Related M F x y) :
    Related M F' x y := by
  obtain ⟨hdP, hdc, hdF, hdG⟩ := h
  obtain ⟨-, hdc', hdF', hdG'⟩ := h'
  have key : ∀ x, M.mem x P → M.mem x d → M.mem x d' → ∀ y, Related M F x y →
      Related M F' x y := by
    refine wellFounded_induction hM hwf
      (p := fun x ↦ M.mem x d → M.mem x d' → ∀ y, Related M F x y →
        Related M F' x y) (by membership_definable) fun x hxP ih hx hx' y hy ↦ ?_
    obtain ⟨S, hS⟩ := exists_isPredecessorGraph hM (P := P) (R := R) x
      (f := Related M F) (by membership_definable)
      fun z hz hzx ↦ hdF z (hdc x hx z hz hzx)
    have hS' : IsPredecessorGraph M P R (Related M F') x S := by
      refine (isPredecessorGraph_congr fun z hz hzx w ↦ ?_).mp hS
      have hzd := hdc x hx z hz hzx
      have hzd' := hdc' x hx' z hz hzx
      refine ⟨ih z hz hzx hzd hzd' w, fun hw ↦ ?_⟩
      obtain ⟨w', hw', -⟩ := hdF z hzd
      rwa [(hdF' z hzd').unique hw (ih z hz hzx hzd hzd' w' hw')]
    obtain ⟨y', hy', -⟩ := hdF' x hx'
    rwa [hG x S y y' (hdG x hx S hS y hy) (hdG' x hx' S hS' y' hy')]
  exact key x (hdP x hx) hx hx' y hxy

/-- **Recursion inside a model of ZF**: let R be [an internally well-founded relation on P](hyp:hwf)
and G [a definable operation](hyp:hG) which is [total and functional](hyp:hG'). [There is a function
F in the model on P such that F(x) = G(x, F restricted to the predecessors of x) for all x](goal).
-/
theorem exists_recursion (hM : SatisfiesZF M) (hwf : IsWellFoundedOn M P R)
    (hG : Definable₃ M G) (hG' : ∀ x S, ∃! y, G x S y) :
    ∃ F, (∀ e, M.mem e F → ∃ x y, M.mem x P ∧ M.IsKuratowskiPair x y e) ∧
      IsPartialSolution M P R G P F := by
  have hGu (x S y y' : M.Carrier) (h : G x S y) (h' : G x S y') : y = y' := (hG' x S).unique h h'
  -- The value given by all partial solutions.
  let V (x y : M.Carrier) : Prop :=
    ∃ d F, IsPartialSolution M P R G d F ∧ M.mem x d ∧ Related M F x y
  have hV : Definable₂ M V := by
    unfold V IsPartialSolution IsPredecessorGraph
    membership_definable
  have hVu {x y y' : M.Carrier} (h : V x y) (h' : V x y') : y = y' := by
    obtain ⟨d, F, hF, hx, hxy⟩ := h
    obtain ⟨d', F', hF', hx', hxy'⟩ := h'
    exact (hF'.2.2.1 x hx').unique (hF.agree hM hwf hGu hF' hx hx' hxy) hxy'
  -- On the domain of a partial solution the value is given by this solution.
  have hVF {d F x : M.Carrier} (hF : IsPartialSolution M P R G d F) (hx : M.mem x d)
      (y : M.Carrier) : V x y ↔ Related M F x y := by
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨d, F, hF, hx, h⟩⟩
    obtain ⟨y', hy', -⟩ := hF.2.2.1 x hx
    rwa [hVu h ⟨d, F, hF, hx, hy'⟩]
  have hVc {x y z : M.Carrier} (h : V x y) (hz : M.mem z P) (hzx : Related M R z x) :
      ∃! w, V z w := by
    obtain ⟨d, F, hF, hx, -⟩ := h
    obtain ⟨w, hw, -⟩ := hF.2.2.1 z (hF.2.1 x hx z hz hzx)
    exact ⟨w, ⟨d, F, hF, hF.2.1 x hx z hz hzx, hw⟩, fun w' hw' ↦
      hVu hw' ⟨d, F, hF, hF.2.1 x hx z hz hzx, hw⟩⟩
  have hVG {x y S : M.Carrier} (h : V x y) (hS : IsPredecessorGraph M P R V x S) : G x S y := by
    obtain ⟨d, F, hF, hx, hxy⟩ := h
    refine hF.2.2.2 x hx S ((isPredecessorGraph_congr fun z hz hzx w ↦ ?_).mp hS) y hxy
    exact hVF hF (hF.2.1 x hx z hz hzx) w
  -- The value is defined everywhere.
  have hVP : ∀ x, M.mem x P → ∃ y, V x y := by
    refine wellFounded_induction hM hwf (p := fun x ↦ ∃ y, V x y) (by membership_definable)
      fun x hx ih ↦ ?_
    by_contra hcon
    have ih' (z : M.Carrier) (hz : M.mem z P) (hzx : Related M R z x) : ∃! w, V z w := by
      obtain ⟨w, hw⟩ := ih z hz hzx
      exact ⟨w, hw, fun w' hw' ↦ hVu hw' hw⟩
    obtain ⟨S₀, hS₀⟩ := exists_isPredecessorGraph hM x hV ih'
    obtain ⟨y₀, hy₀, -⟩ := hG' x S₀
    obtain ⟨d, hd⟩ := exists_separation hM (p := fun z ↦ (∃ w, V z w) ∨ z = x)
      (by membership_definable) P
    obtain ⟨F, -, hF⟩ := exists_graph hM (r := fun z w ↦ V z w ∨ z = x ∧ w = y₀)
      (by membership_definable) d (fun z hz ↦ by
        obtain ⟨-, ⟨w, hw⟩ | rfl⟩ := (hd z).mp hz
        · refine ⟨w, Or.inl hw, ?_⟩
          rintro w' (hw' | ⟨rfl, -⟩)
          · exact hVu hw' hw
          · exact (hcon ⟨w, hw⟩).elim
        · refine ⟨y₀, Or.inr ⟨rfl, rfl⟩, ?_⟩
          rintro w' (hw' | ⟨-, rfl⟩)
          · exact (hcon ⟨w', hw'⟩).elim
          · rfl)
    have hFV {z w w₀ : M.Carrier} (hz : M.mem z P) (hw₀ : V z w₀) :
        Related M F z w ↔ V z w := by
      rw [hF]
      refine ⟨?_, fun h ↦ ⟨(hd z).mpr ⟨hz, Or.inl ⟨w, h⟩⟩, Or.inl h⟩⟩
      rintro ⟨-, h | ⟨rfl, -⟩⟩
      · exact h
      · exact (hcon ⟨w₀, hw₀⟩).elim
    have hxd : M.mem x d := (hd x).mpr ⟨hx, Or.inr rfl⟩
    have hFx {y : M.Carrier} : Related M F x y ↔ y = y₀ := by
      rw [hF]
      refine ⟨?_, fun h ↦ ⟨hxd, Or.inr ⟨rfl, h⟩⟩⟩
      rintro ⟨-, h | ⟨-, h⟩⟩
      · exact (hcon ⟨y, h⟩).elim
      · exact h
    refine hcon ⟨y₀, d, F, ⟨fun z hz ↦ ((hd z).mp hz).1, fun z hz w hw hwz ↦ ?_, fun z hz ↦ ?_,
      fun z hz S hS y hy ↦ ?_⟩, hxd, hFx.mpr rfl⟩
    · refine (hd w).mpr ⟨hw, Or.inl ?_⟩
      obtain ⟨-, ⟨y, hy⟩ | rfl⟩ := (hd z).mp hz
      · exact (hVc hy hw hwz).exists
      · exact ih w hw hwz
    · obtain ⟨hzP, ⟨w, hw⟩ | rfl⟩ := (hd z).mp hz
      · exact ⟨w, (hFV hzP hw).mpr hw, fun w' hw' ↦ hVu ((hFV hzP hw).mp hw') hw⟩
      · exact ⟨y₀, hFx.mpr rfl, fun w' hw' ↦ hFx.mp hw'⟩
    · obtain ⟨hzP, ⟨w, hw⟩ | rfl⟩ := (hd z).mp hz
      · refine hVG ((hFV hzP hw).mp hy) ((isPredecessorGraph_congr fun t ht htz s ↦ ?_).mp hS)
        obtain ⟨w', hw', -⟩ := hVc hw ht htz
        exact hFV ht hw'
      · rw [hFx.mp hy]
        have h1 : IsPredecessorGraph M P R V z S := by
          refine (isPredecessorGraph_congr fun t ht htz s ↦ ?_).mp hS
          obtain ⟨w', hw'⟩ := ih t ht htz
          exact hFV ht hw'
        rwa [isPredecessorGraph_unique hM h1 hS₀]
  obtain ⟨F, hF, hFV⟩ := exists_graph hM hV P fun x hx ↦ by
    obtain ⟨y, hy⟩ := hVP x hx
    exact ⟨y, hy, fun y' hy' ↦ hVu hy' hy⟩
  refine ⟨F, fun e he ↦ ?_, fun x hx ↦ hx, fun _ _ y hy _ ↦ hy, fun x hx ↦ ?_, fun x hx S hS y hy ↦
    ?_⟩
  · obtain ⟨x, y, hx, -, h⟩ := (hF e).mp he
    exact ⟨x, y, hx, h⟩
  · obtain ⟨y, hy⟩ := hVP x hx
    exact ⟨y, (hFV x y).mpr ⟨hx, hy⟩, fun y' hy' ↦ hVu ((hFV x y').mp hy').2 hy⟩
  · refine hVG ((hFV x y).mp hy).2 ((isPredecessorGraph_congr fun z hz _ w ↦ ?_).mp hS)
    rw [hFV]
    exact and_iff_right hz

end Recursion

end Toolkit.Foundations.SetTheory.MembershipRecursion
