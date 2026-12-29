module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalSatisfaction
public import Mathlib.Data.DFinsupp.WellFounded

/-!
# The canonical order of the definable subsets of a set

Let M be a model of ZF with standard natural numbers. A subset of a set t in M which is definable
with parameters is given by the code of a formula and a finite sequence of parameters. An order of t
gives an order of the finite sequences in t: a sequence comes earlier if it is shorter, or if it has
the same length and the smaller term at the first place where the two sequences differ. So it gives
an order of the codes, and an order of the definable subsets, which compares the first codes. If the
order of t is a well-order, then so are the new orders. All these relations are definable in M. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.OmegaModel

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open BorelRealCode.Arithmetic (StandardOmega relativeMembershipLanguage)
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)
open Toolkit.Foundations.SetTheory.MembershipDefinability
open Toolkit.Foundations.SetTheory.MembershipRecursion

universe u

/-! ### Well-orders -/

/-- The relation r is a strict well-order on the set D: two different elements are comparable, and
each nonempty subset has a minimal element. -/
def WellOrders {X : Type*} (r : X → X → Prop) (D : Set X) : Prop :=
  (∀ x ∈ D, ∀ y ∈ D, x = y ∨ r x y ∨ r y x) ∧ ∀ D' ⊆ D, D'.Nonempty → ∃ x ∈ D', ∀ y ∈ D', ¬ r y x

namespace WellOrders

variable {X Y : Type*} {r : X → X → Prop} {D : Set X}

lemma mono {D' : Set X} (h : WellOrders r D) (hD : D' ⊆ D) : WellOrders r D' :=
  ⟨fun x hx y hy ↦ h.1 x (hD hx) y (hD hy), fun D'' hD'' ↦ h.2 D'' (hD''.trans hD)⟩

lemma congr {s : X → X → Prop} (h : WellOrders r D) (hrs : ∀ x ∈ D, ∀ y ∈ D, r x y ↔ s x y) :
    WellOrders s D := by
  refine ⟨fun x hx y hy ↦ ?_, fun D' hD' hne ↦ ?_⟩
  · rw [← hrs x hx y hy, ← hrs y hy x hx]
    exact h.1 x hx y hy
  · obtain ⟨x, hx, hmin⟩ := h.2 D' hD' hne
    exact ⟨x, hx, fun y hy hyx ↦ hmin y hy ((hrs y (hD' hy) x (hD' hx)).mpr hyx)⟩

lemma irrefl (h : WellOrders r D) {x : X} (hx : x ∈ D) : ¬ r x x := by
  obtain ⟨y, rfl, hy⟩ := h.2 {x} (Set.singleton_subset_iff.mpr hx) ⟨x, rfl⟩
  exact hy _ rfl

lemma trans (h : WellOrders r D) {x y z : X} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hxy : r x y)
    (hyz : r y z) : r x z := by
  by_contra hxz
  obtain ⟨w, hw, hmin⟩ := h.2 {x, y, z} (by
    rintro w (rfl | rfl | rfl) <;> assumption) ⟨x, Or.inl rfl⟩
  obtain rfl | h1 | h1 := h.1 x hx z hz
  · obtain rfl | rfl | rfl := hw
    · exact hmin y (Or.inr (Or.inl rfl)) hyz
    · exact hmin x (Or.inl rfl) hxy
    · exact hmin y (Or.inr (Or.inl rfl)) hyz
  · exact hxz h1
  · obtain rfl | rfl | rfl := hw
    · exact hmin z (Or.inr (Or.inr rfl)) h1
    · exact hmin x (Or.inl rfl) hxy
    · exact hmin y (Or.inr (Or.inl rfl)) hyz

/-- [Order by levels](goal): if each element has a level in a well-ordered type, and the elements of
each level are well-ordered, then so are all elements. -/
theorem of_levels {I : Type*} [LinearOrder I] [WellFoundedLT I] {s : X → X → Prop} (l : X → I)
    (h : ∀ c, WellOrders s {x | x ∈ D ∧ l x = c})
    (hr : ∀ x ∈ D, ∀ y ∈ D, r x y ↔ l x < l y ∨ (l x = l y ∧ s x y)) : WellOrders r D := by
  refine ⟨fun x hx y hy ↦ ?_, fun D' hD' hne ↦ ?_⟩
  · rw [hr x hx y hy, hr y hy x hx]
    obtain hlt | heq | hlt := lt_trichotomy (l x) (l y)
    · exact Or.inr (Or.inl (Or.inl hlt))
    · obtain h1 | h1 | h1 := (h (l y)).1 x ⟨hx, heq⟩ y ⟨hy, rfl⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl (Or.inr ⟨heq, h1⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, h1⟩))
    · exact Or.inr (Or.inr (Or.inl hlt))
  · obtain ⟨c, ⟨x₀, hx₀, rfl⟩, hc⟩ := wellFounded_lt.has_min (l '' D') (hne.image l)
    obtain ⟨x, ⟨hx, hxl⟩, hmin⟩ := (h (l x₀)).2 {x | x ∈ D' ∧ l x = l x₀}
      (fun x hx ↦ ⟨hD' hx.1, hx.2⟩) ⟨x₀, hx₀, rfl⟩
    refine ⟨x, hx, fun y hy hyx ↦ ?_⟩
    obtain hlt | ⟨heq, hs⟩ := (hr y (hD' hy) x (hD' hx)).mp hyx
    · exact hc _ ⟨y, hy, rfl⟩ (hxl ▸ hlt)
    · exact hmin y ⟨hy, heq.trans hxl⟩ hs

/-- [Order by first codes](goal): let the elements of D have codes in a well-ordered set K, such
that a code determines the element. Then D is well-ordered if x < y means that some code of x is
smaller than all codes of y. -/
theorem of_codes {K : Set Y} {k : Y → Y → Prop} (hk : WellOrders k K) (code : X → Y → Prop)
    (hK : ∀ x c, code x c → c ∈ K) (hcode : ∀ x ∈ D, ∃ c, code x c)
    (hinj : ∀ x y c, code x c → code y c → x = y) :
    WellOrders (fun x y ↦ ∃ c, code x c ∧ ∀ c', code y c' → k c c') D := by
  -- The first code.
  have hfirst (x : X) (hx : x ∈ D) : ∃ c, code x c ∧ ∀ c', code x c' → c = c' ∨ k c c' := by
    obtain ⟨c, hc, hmin⟩ := hk.2 {c | code x c} (fun c hc ↦ hK x c hc) (hcode x hx)
    refine ⟨c, hc, fun c' hc' ↦ ?_⟩
    obtain h | h | h := hk.1 c (hK x c hc) c' (hK x c' hc')
    · exact Or.inl h
    · exact Or.inr h
    · exact (hmin c' hc' h).elim
  have key {x y : X} {c d : Y} (hc : code x c) (hd : code y d)
      (hd' : ∀ d', code y d' → d = d' ∨ k d d') (h : k c d) :
      ∃ c, code x c ∧ ∀ c', code y c' → k c c' := by
    refine ⟨c, hc, fun d' hcd' ↦ ?_⟩
    obtain rfl | h' := hd' d' hcd'
    · exact h
    · exact hk.trans (hK _ _ hc) (hK _ _ hd) (hK _ _ hcd') h h'
  refine ⟨fun x hx y hy ↦ ?_, fun D' hD' hne ↦ ?_⟩
  · obtain ⟨c, hc, hc'⟩ := hfirst x hx
    obtain ⟨d, hd, hd'⟩ := hfirst y hy
    obtain rfl | h | h := hk.1 c (hK _ _ hc) d (hK _ _ hd)
    · exact Or.inl (hinj _ _ _ hc hd)
    · exact Or.inr (Or.inl (key hc hd hd' h))
    · exact Or.inr (Or.inr (key hd hc hc' h))
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨c₀, hc₀⟩ := hcode x₀ (hD' hx₀)
    obtain ⟨c, ⟨x, hx, hc⟩, hmin⟩ := hk.2 {c | ∃ x ∈ D', code x c}
      (fun c ⟨x, _, hc⟩ ↦ hK x c hc) ⟨c₀, x₀, hx₀, hc₀⟩
    refine ⟨x, hx, fun y hy ⟨d, hd, hd'⟩ ↦ hmin d ⟨y, hy, hd⟩ (hd' c hc)⟩

end WellOrders

variable {M : MembershipModel.{u}} {N : StandardOmega M}

/-! ### The order of finite sequences and codes -/

variable (N) in
/-- The finite sequence p comes before p' in the order given by the relation R. -/
def SeqLess (R p p' : M.Carrier) : Prop :=
  ∃ n n', IsLength N p n ∧ IsLength N p' n' ∧ (M.mem n n' ∨ (n = n' ∧ ∃ i, M.mem i n ∧
    (∀ j, M.mem j i → ∀ u, Related M p j u → Related M p' j u) ∧
      ∃ u u', Related M p i u ∧ Related M p' i u' ∧ Related M R u u'))

lemma definable_seqLess : Definable₃ M (SeqLess N) := by
  unfold SeqLess; membership_definable

macro_rules
  | `(tactic| membership_definable_rule) =>
    `(tactic| refine Definable₃.subst definable_seqLess ?_ ?_ ?_)

lemma seqLess_iff (hM : SatisfiesZF M) (hω : ∀ n x, M.mem x (N.numeral n) → M.mem x N.omega)
    {R p p' : M.Carrier} {n n' : ℕ} {v : Fin n → M.Carrier} {v' : Fin n' → M.Carrier}
    (h : IsSeq N v p) (h' : IsSeq N v' p') :
    SeqLess N R p p' ↔ n < n' ∨ ∃ e : n = n', Pi.Lex (· < ·) (fun {_} ↦ Related M R) v
      (v' ∘ Fin.cast e) := by
  constructor
  · rintro ⟨m, m', hm, hm', h1⟩
    obtain rfl := hm.unique hM (h.isLength hω)
    obtain rfl := hm'.unique hM (h'.isLength hω)
    obtain h1 | ⟨h1, i, hi, hj, u, u', hu, hu', hR⟩ := h1
    · exact Or.inl ((N.numeral_mem_iff _ _).mp h1)
    · obtain rfl := N.numeral_injective h1
      obtain ⟨i, hin, rfl⟩ := (StandardOmega.mem_numeral_iff hω).mp hi
      refine Or.inr ⟨rfl, ⟨i, hin⟩, fun j hji ↦ ?_, ?_⟩
      · exact (h'.related_iff j _).mp
          (hj _ ((N.numeral_mem_iff _ _).mpr hji) _ ((h.related_iff j _).mpr rfl))
      · obtain rfl := (h.related_iff ⟨i, hin⟩ _).mp hu
        obtain rfl := (h'.related_iff ⟨i, hin⟩ _).mp hu'
        exact hR
  · rintro (h1 | ⟨rfl, i, hj, hR⟩)
    · exact ⟨_, _, h.isLength hω, h'.isLength hω, Or.inl ((N.numeral_mem_iff _ _).mpr h1)⟩
    · refine ⟨_, _, h.isLength hω, h'.isLength hω, Or.inr ⟨rfl, N.numeral i,
        (N.numeral_mem_iff _ _).mpr i.2, fun j hji u hu ↦ ?_, _, _, (h.related_iff i _).mpr rfl,
        (h'.related_iff i _).mpr rfl, hR⟩⟩
      obtain ⟨j, hj', rfl⟩ := (StandardOmega.mem_numeral_iff hω).mp hji
      have hjn : j < n := hj'.trans i.2
      obtain rfl := (h.related_iff ⟨j, hjn⟩ _).mp hu
      exact (h'.related_iff ⟨j, hjn⟩ _).mpr (hj ⟨j, hjn⟩ hj')

/-- [The order of the finite sequences is a well-order](goal). -/
theorem wellOrders_seqLess (hM : SatisfiesZF M)
    (hω : ∀ n x, M.mem x (N.numeral n) → M.mem x N.omega) {R t : M.Carrier}
    (hR : WellOrders (Related M R) {z | M.mem z t}) :
    WellOrders (SeqLess N R) {p | IsSequenceIn N t p} := by
  refine ⟨fun p hp p' hp' ↦ ?_, fun D hD hne ↦ ?_⟩
  · obtain ⟨n, v, hv, hvp⟩ := (isSequenceIn_iff hω).mp hp
    obtain ⟨n', v', hv', hvp'⟩ := (isSequenceIn_iff hω).mp hp'
    obtain h | rfl | h := lt_trichotomy n n'
    · exact Or.inr (Or.inl ((seqLess_iff hM hω hvp hvp').mpr (Or.inl h)))
    · by_cases hvv : v = v'
      · subst hvv
        exact Or.inl (hvp.unique hM hvp')
      · -- The first place where the sequences differ.
        obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | v i ≠ v' i} (by
          by_contra hcon
          rw [Set.not_nonempty_iff_eq_empty] at hcon
          exact hvv (funext fun i ↦ by_contra fun hi ↦ (hcon ▸ (hi : i ∈ {i | v i ≠ v' i}) :
            i ∈ (∅ : Set (Fin n)))))
        have hj (j : Fin n) (hji : j < i) : v j = v' j := by
          by_contra hcon
          exact hmin j hcon hji
        obtain h | h | h := hR.1 _ (hv i) _ (hv' i)
        · exact (hi h).elim
        · exact Or.inr (Or.inl ((seqLess_iff hM hω hvp hvp').mpr (Or.inr ⟨rfl, i, hj, h⟩)))
        · exact Or.inr (Or.inr ((seqLess_iff hM hω hvp' hvp).mpr
            (Or.inr ⟨rfl, i, fun j hji ↦ (hj j hji).symm, h⟩)))
    · exact Or.inr (Or.inr ((seqLess_iff hM hω hvp' hvp).mpr (Or.inl h)))
  · classical
    have hex : ∃ (n : ℕ) (v : Fin n → {z // M.mem z t}) (p : M.Carrier),
        p ∈ D ∧ IsSeq N (fun i ↦ (v i).1) p := by
      obtain ⟨p, hp⟩ := hne
      obtain ⟨n, v, hv, hvp⟩ := (isSequenceIn_iff hω).mp (hD hp)
      exact ⟨n, fun i ↦ ⟨v i, hv i⟩, p, hp, hvp⟩
    have hwf : WellFounded fun x y : {z // M.mem z t} ↦ Related M R x.1 y.1 := by
      refine WellFounded.wellFounded_iff_has_min.mpr fun D' ⟨x₀, hx₀⟩ ↦ ?_
      obtain ⟨_, ⟨x, hx, rfl⟩, hmin⟩ := hR.2 (Subtype.val '' D')
        (by rintro _ ⟨x, _, rfl⟩; exact x.2) ⟨x₀.1, x₀, hx₀, rfl⟩
      exact ⟨x, hx, fun y hy ↦ hmin y.1 ⟨y, hy, rfl⟩⟩
    obtain ⟨v, ⟨p, hp, hvp⟩, hmin⟩ := (Pi.Lex.wellFounded (ι := Fin (Nat.find hex))
      (α := fun _ ↦ {z // M.mem z t}) (· < ·) fun _ ↦ hwf).has_min _ (Nat.find_spec hex)
    refine ⟨p, hp, fun p' hp' hlt ↦ ?_⟩
    obtain ⟨n', v', hv', hvp'⟩ := (isSequenceIn_iff hω).mp (hD hp')
    obtain h | ⟨h, i, hj, hR'⟩ := (seqLess_iff hM hω hvp' hvp).mp hlt
    · exact Nat.find_min hex h ⟨fun i ↦ ⟨v' i, hv' i⟩, p', hp', hvp'⟩
    · subst h
      exact hmin (fun i ↦ ⟨v' i, hv' i⟩) ⟨p', hp', hvp'⟩
        ⟨i, fun j hji ↦ Subtype.ext (hj j hji), hR'⟩

variable (N) in
/-- The pair (m, p) of a number and a finite sequence comes before (m', p'). -/
def CodeLess (R m p m' p' : M.Carrier) : Prop :=
  M.mem m m' ∨ (m = m' ∧ SeqLess N R p p')

/-- [The order of the pairs of a number and a finite sequence is a well-order](goal). -/
theorem wellOrders_codeLess (hM : SatisfiesZF M)
    (hω : ∀ n x, M.mem x (N.numeral n) → M.mem x N.omega) {R t : M.Carrier}
    (hR : WellOrders (Related M R) {z | M.mem z t}) :
    WellOrders (fun c d : ℕ × M.Carrier ↦ CodeLess N R (N.numeral c.1) c.2 (N.numeral d.1) d.2)
      {c | IsSequenceIn N t c.2} := by
  have h := wellOrders_seqLess hM hω hR
  refine WellOrders.of_levels (s := fun c d ↦ SeqLess N R c.2 d.2) Prod.fst (fun m ↦ ?_)
    fun c _ d _ ↦ ?_
  · refine ⟨fun c hc d hd ↦ ?_, fun D' hD' hne ↦ ?_⟩
    · obtain h1 | h1 := h.1 c.2 hc.1 d.2 hd.1
      · exact Or.inl (Prod.ext (hc.2.trans hd.2.symm) h1)
      · exact Or.inr h1
    · obtain ⟨_, ⟨c, hc, rfl⟩, hmin⟩ := h.2 (Prod.snd '' D')
        (by rintro _ ⟨c, hc, rfl⟩; exact (hD' hc).1) (hne.image _)
      exact ⟨c, hc, fun d hd ↦ hmin d.2 ⟨d, hd, rfl⟩⟩
  · unfold CodeLess
    rw [N.numeral_mem_iff, N.numeral_injective.eq_iff]

/-! ### Definable subsets and their codes -/

variable {q : M.Carrier → M.Carrier → M.Carrier → Prop}

variable (N q) in
/-- The set x consists of the elements z of t for which the formula with the code m holds for the
sequence p extended by z, in the structure t with the predicate a. -/
def IsCode (a t x m p : M.Carrier) : Prop :=
  M.mem m N.omega ∧ IsSequenceIn N t p ∧ ∃ E, IsSatisfaction N q a t E ∧
    ∀ z, M.mem z x ↔ M.mem z t ∧ ∃ p', IsExtension N p z p' ∧ IsInValue E m p'

lemma definable_isCode (hq : IsPairing N q) (a : M.Carrier) : Definable₄ M (IsCode N q a) := by
  unfold IsCode; membership_definable

macro_rules
  | `(tactic| membership_definable_rule) =>
    `(tactic| refine Definable₄.subst (definable_isCode ‹IsPairing _ _› _) ?_ ?_ ?_ ?_)

/-- [A code determines the set](goal). -/
theorem IsCode.unique (hM : SatisfiesZF M) (hω : ∀ n x, M.mem x (N.numeral n) → M.mem x N.omega)
    (hq : IsPairing N q) {a t x x' m p : M.Carrier} (h : IsCode N q a t x m p)
    (h' : IsCode N q a t x' m p) : x = x' := by
  obtain ⟨hm, hp, E, hE, hx⟩ := h
  obtain ⟨-, -, E', hE', hx'⟩ := h'
  obtain ⟨m, rfl⟩ := N.covers_omega m hm
  refine hM.extensionality _ _ fun z ↦ ?_
  rw [hx, hx']
  refine and_congr_right fun hz ↦ exists_congr fun p' ↦ and_congr_right fun hp' ↦ ?_
  refine hE.agree hM hω hq hE' m ?_
  obtain ⟨n, v, hv, hvp⟩ := (isSequenceIn_iff hω).mp hp
  refine (isSequenceIn_iff hω).mpr ⟨_, _, fun i ↦ ?_, hp'.isSeq hM hω hvp⟩
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · rwa [Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    exact hv i

/-- [The sets with a code are the definable subsets](goal). -/
theorem exists_isCode_iff (hM : SatisfiesZF M)
    (hω : ∀ n x, M.mem x (N.numeral n) → M.mem x N.omega) (hq : IsPairing N q)
    {a t x : M.Carrier} :
    (∃ m p, IsCode N q a t x m p) ↔ (∀ z, M.mem z x → M.mem z t) ∧
      ∃ (n : ℕ) (φ : relativeMembershipLanguage.BoundedFormula Empty (n + 1))
        (v : Fin n → {z : M.Carrier // M.mem z t}), ∀ z : {z : M.Carrier // M.mem z t},
          M.mem z.1 x ↔ InnerRealizes a t φ (Fin.snoc v z) := by
  have hsn {n : ℕ} (v : Fin n → {z : M.Carrier // M.mem z t}) (z : {z : M.Carrier // M.mem z t}) :
      (fun i ↦ ((Fin.snoc v z : Fin (n + 1) → {z : M.Carrier // M.mem z t}) i).1) =
        (Fin.snoc (fun i ↦ (v i).1) z.1 : Fin (n + 1) → M.Carrier) := by
    funext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
  constructor
  · rintro ⟨m, p, hm, hp, E, hE, hx⟩
    refine ⟨fun z hz ↦ ((hx z).mp hz).1, ?_⟩
    obtain ⟨m, rfl⟩ := N.covers_omega m hm
    obtain ⟨n, v, hv, hvp⟩ := (isSequenceIn_iff hω).mp hp
    obtain ⟨φ, hφ⟩ := exists_formula_of_code hM hω hq hE m (n + 1)
    refine ⟨n, φ, fun i ↦ ⟨v i, hv i⟩, fun z ↦ (hx z.1).trans ?_⟩
    have h1 (p' : M.Carrier) (hp' : IsExtension N p z.1 p') :=
      hφ (Fin.snoc (fun i ↦ ⟨v i, hv i⟩) z) p' (by rw [hsn]; exact hp'.isSeq hM hω hvp)
    constructor
    · rintro ⟨-, p', hp', h⟩
      exact (h1 p' hp').mp h
    · intro h
      obtain ⟨p', hp'⟩ := exists_isExtension hM hω hvp z.1
      exact ⟨z.2, p', hp', (h1 p' hp').mpr h⟩
  · rintro ⟨hxt, n, φ, v, hx⟩
    obtain ⟨E, hE⟩ := exists_isSatisfaction hM hω hq a t
    obtain ⟨m, hm⟩ := exists_code hM hω hq hE φ
    obtain ⟨p, hp⟩ := exists_isSeq hM hω fun i ↦ (v i).1
    refine ⟨N.numeral m, p, N.numeral_mem m, isSequenceIn_of_isSeq hω hp, E, hE, fun z ↦ ?_⟩
    have h1 (hz : M.mem z t) (p' : M.Carrier) (hp' : IsExtension N p z p') :=
      hm (Fin.snoc v ⟨z, hz⟩) p' (by rw [hsn]; exact hp'.isSeq hM hω hp)
    constructor
    · intro hz
      obtain ⟨p', hp'⟩ := exists_isExtension hM hω hp z
      exact ⟨hxt z hz, p', hp', (h1 (hxt z hz) p' hp').mpr ((hx ⟨z, hxt z hz⟩).mp hz)⟩
    · rintro ⟨hz, p', hp', h⟩
      exact (hx ⟨z, hz⟩).mpr ((h1 hz p' hp').mp h)

variable (N q) in
/-- The definable subset x of t comes before x' in the order given by the relation R on t: some code
of x is smaller than all codes of x'. -/
def SubsetLess (a t R x x' : M.Carrier) : Prop :=
  ∃ m p, IsCode N q a t x m p ∧ ∀ m' p', IsCode N q a t x' m' p' → CodeLess N R m p m' p'

/-- [The order of the definable subsets of a well-ordered set is a well-order](goal). -/
theorem wellOrders_subsetLess (hM : SatisfiesZF M)
    (hω : ∀ n x, M.mem x (N.numeral n) → M.mem x N.omega) (hq : IsPairing N q)
    {a R t : M.Carrier} (hR : WellOrders (Related M R) {z | M.mem z t}) :
    WellOrders (SubsetLess N q a t R) {x | ∃ m p, IsCode N q a t x m p} := by
  have h1 := WellOrders.of_codes (D := {x | ∃ m p, IsCode N q a t x m p})
    (wellOrders_codeLess hM hω hR) (fun x c ↦ IsCode N q a t x (N.numeral c.1) c.2)
    (fun x c h ↦ h.2.1) (fun x hx ↦ by
      obtain ⟨m, p, h⟩ := hx
      obtain ⟨m, rfl⟩ := N.covers_omega m h.1
      exact ⟨(m, p), h⟩) fun x y c h h' ↦ h.unique hM hω hq h'
  refine h1.congr fun x _ y _ ↦ ⟨?_, ?_⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨_, _, hc, fun m' p' hmp ↦ ?_⟩
    obtain ⟨m', rfl⟩ := N.covers_omega m' hmp.1
    exact h (m', p') hmp
  · rintro ⟨m, p, hmp, h⟩
    obtain ⟨m, rfl⟩ := N.covers_omega m hmp.1
    exact ⟨(m, p), hmp, fun c hc ↦ h _ _ hc⟩

end Papers.DixmierSpectra260926319v2.Certificate.OmegaModel
