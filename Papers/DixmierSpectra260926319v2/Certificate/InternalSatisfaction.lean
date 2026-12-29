module

public import Papers.DixmierSpectra260926319v2.Certificate.OmegaModelBranches
public import Papers.DixmierSpectra260926319v2.Certificate.RelativeConstructibility

/-!
# Satisfaction inside an ω-model

Let M be a model of ZF whose natural numbers are the standard ones, and let a and t be elements of
M. The elements of t with the membership relation of M and the predicate "belongs to a" form a
structure. The truth of a formula in this structure can be expressed in M: there is a function E in
M on the natural numbers such that E(m) is the set of the finite sequences in t which satisfy the
formula with the code m. The relation between a, t and E is definable in M. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.OmegaModel

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open BorelRealCode.Arithmetic (StandardOmega relativeMembershipLanguage RelativeRelation)
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)
open Toolkit.Foundations.SetTheory.MembershipDefinability
open Toolkit.Foundations.SetTheory.MembershipRecursion
open Toolkit.Foundations.SetTheory.MembershipRank
  (exists_insert exists_iUnion exists_relation exists_membershipRelation)

universe u

variable {M : MembershipModel.{u}} {N : StandardOmega M}

/-! ### Finite sequences -/

variable (N) in
/-- The set p is the finite sequence v. -/
def IsSeq {n : ℕ} (v : Fin n → M.Carrier) (p : M.Carrier) : Prop :=
  (∀ e, M.mem e p → ∃ x y, M.IsKuratowskiPair x y e) ∧
    ∀ x y, Related M p x y ↔ ∃ i : Fin n, x = N.numeral i ∧ y = v i

variable (N) in
/-- The number n is the length of the finite sequence p. -/
def IsLength (p n : M.Carrier) : Prop :=
  M.mem n N.omega ∧ ∀ x, M.mem x n ↔ ∃ y, Related M p x y

variable (N) in
/-- The sequence p' is obtained from p by adding the last term z. -/
def IsExtension (p z p' : M.Carrier) : Prop :=
  ∃ n, IsLength N p n ∧ ∀ e, M.mem e p' ↔ M.mem e p ∨ M.IsKuratowskiPair n z e

variable (N) in
/-- The set p is a finite sequence of elements of t. -/
def IsSequenceIn (t p : M.Carrier) : Prop :=
  (∀ e, M.mem e p → ∃ x y, M.IsKuratowskiPair x y e) ∧ (∃ n, IsLength N p n) ∧
    (∀ x y, Related M p x y → M.mem y t) ∧
      ∀ x y y', Related M p x y → Related M p x y' → y = y'

lemma definable_isLength : Definable₂ M (IsLength N) := by
  unfold IsLength; membership_definable

macro_rules
  | `(tactic| membership_definable_rule) =>
    `(tactic| refine Definable₂.subst definable_isLength ?_ ?_)

lemma definable_isExtension : Definable₃ M (IsExtension N) := by
  unfold IsExtension; membership_definable

macro_rules
  | `(tactic| membership_definable_rule) =>
    `(tactic| refine Definable₃.subst definable_isExtension ?_ ?_ ?_)

lemma definable_isSequenceIn : Definable₂ M (IsSequenceIn N) := by
  unfold IsSequenceIn; membership_definable

macro_rules
  | `(tactic| membership_definable_rule) =>
    `(tactic| refine Definable₂.subst definable_isSequenceIn ?_ ?_)

lemma IsSeq.unique (hM : SatisfiesZF M) {n : ℕ} {v : Fin n → M.Carrier} {p p' : M.Carrier}
    (h : IsSeq N v p) (h' : IsSeq N v p') : p = p' :=
  graph_ext hM h.1 h'.1 fun x y ↦ (h.2 x y).trans (h'.2 x y).symm

lemma IsSeq.related_iff {n : ℕ} {v : Fin n → M.Carrier} {p : M.Carrier} (h : IsSeq N v p)
    (i : Fin n) (y : M.Carrier) : Related M p (N.numeral i) y ↔ y = v i := by
  refine (h.2 _ _).trans ⟨fun ⟨j, hj, hy⟩ ↦ ?_, fun hy ↦ ⟨i, rfl, hy⟩⟩
  rwa [Fin.ext (N.numeral_injective hj)]

lemma IsSeq.isLength (hω : ∀ n x, M.mem x (N.numeral n) → M.mem x N.omega) {n : ℕ}
    {v : Fin n → M.Carrier} {p : M.Carrier} (h : IsSeq N v p) : IsLength N p (N.numeral n) := by
  refine ⟨N.numeral_mem n, fun x ↦ (StandardOmega.mem_numeral_iff hω).trans ⟨?_, ?_⟩⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨v ⟨k, hk⟩, (h.2 _ _).mpr ⟨⟨k, hk⟩, rfl, rfl⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨i, rfl, -⟩ := (h.2 _ _).mp hy
    exact ⟨i, i.2, rfl⟩

lemma IsLength.unique (hM : SatisfiesZF M) {p n n' : M.Carrier} (h : IsLength N p n)
    (h' : IsLength N p n') : n = n' :=
  hM.extensionality _ _ fun x ↦ (h.2 x).trans (h'.2 x).symm

lemma exists_isExtension (hM : SatisfiesZF M)
    (hω : ∀ n x, M.mem x (N.numeral n) → M.mem x N.omega) {n : ℕ} {v : Fin n → M.Carrier}
    {p : M.Carrier} (h : IsSeq N v p) (z : M.Carrier) : ∃ p', IsExtension N p z p' := by
  obtain ⟨e, he⟩ := exists_pair hM (N.numeral n) z
  obtain ⟨p', hp'⟩ := exists_insert hM p e
  exact ⟨p', N.numeral n, h.isLength hω, fun e' ↦ (hp' e').trans (or_congr_right
    ⟨fun h ↦ h ▸ he, fun h ↦ pair_unique hM h he⟩)⟩

lemma IsExtension.isSeq (hM : SatisfiesZF M)
    (hω : ∀ n x, M.mem x (N.numeral n) → M.mem x N.omega) {n : ℕ} {v : Fin n → M.Carrier}
    {p z p' : M.Carrier} (h : IsSeq N v p) (h' : IsExtension N p z p') :
    IsSeq N (Fin.snoc v z : Fin (n + 1) → M.Carrier) p' := by
  obtain ⟨m, hm, hp'⟩ := h'
  obtain rfl := hm.unique hM (h.isLength hω)
  refine ⟨fun e he ↦ ?_, fun x y ↦ ⟨?_, ?_⟩⟩
  · obtain he | he := (hp' e).mp he
    · exact h.1 e he
    · exact ⟨_, _, he⟩
  · rintro ⟨e, he, hxy⟩
    obtain he | he := (hp' e).mp he
    · obtain ⟨i, rfl, rfl⟩ := (h.2 x y).mp ⟨e, he, hxy⟩
      exact ⟨i.castSucc, rfl, by rw [Fin.snoc_castSucc]⟩
    · obtain ⟨rfl, rfl⟩ := pair_injective hM hxy he
      exact ⟨Fin.last n, rfl, by rw [Fin.snoc_last]⟩
  · rintro ⟨i, rfl, rfl⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · rw [Fin.snoc_last]
      obtain ⟨e, he⟩ := exists_pair hM (N.numeral n) z
      exact ⟨e, (hp' e).mpr (Or.inr he), he⟩
    · rw [Fin.snoc_castSucc]
      obtain ⟨e, he, hxy⟩ := (h.2 _ _).mpr ⟨i, rfl, rfl⟩
      exact ⟨e, (hp' e).mpr (Or.inl he), hxy⟩

/-- [Each finite sequence of elements of M belongs to M](goal). -/
theorem exists_isSeq (hM : SatisfiesZF M) (hω : ∀ n x, M.mem x (N.numeral n) → M.mem x N.omega)
    {n : ℕ} (v : Fin n → M.Carrier) : ∃ p, IsSeq N v p := by
  induction n with
  | zero =>
    obtain ⟨p, hp⟩ := hM.empty_set
    exact ⟨p, fun e he ↦ (hp e he).elim, fun x y ↦
      ⟨fun ⟨e, he, _⟩ ↦ (hp e he).elim, fun ⟨i, _⟩ ↦ i.elim0⟩⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih fun i ↦ v i.castSucc
    obtain ⟨p', hp'⟩ := exists_isExtension hM hω hp (v (Fin.last n))
    refine ⟨p', ?_⟩
    have := hp'.isSeq hM hω hp
    rwa [show (Fin.snoc (fun i ↦ v i.castSucc) (v (Fin.last n)) : Fin (n + 1) → M.Carrier) = v from
      Fin.snoc_init_self v] at this

lemma IsSeq.isExtension (hM : SatisfiesZF M)
    (hω : ∀ n x, M.mem x (N.numeral n) → M.mem x N.omega) {n : ℕ} {v : Fin n → M.Carrier}
    {p z p' : M.Carrier} (h : IsSeq N v p)
    (h' : IsSeq N (Fin.snoc v z : Fin (n + 1) → M.Carrier) p') : IsExtension N p z p' := by
  obtain ⟨p'', hp''⟩ := exists_isExtension hM hω h z
  rwa [h'.unique hM (hp''.isSeq hM hω h)]

/-- [The finite sequences of M with terms in t are the finite sequences of elements of t](goal). -/
theorem isSequenceIn_iff (hω : ∀ n x, M.mem x (N.numeral n) → M.mem x N.omega) {t p : M.Carrier} :
    IsSequenceIn N t p ↔ ∃ (n : ℕ) (v : Fin n → M.Carrier), (∀ i, M.mem (v i) t) ∧ IsSeq N v p := by
  constructor
  · rintro ⟨h1, ⟨n, hn, hn'⟩, h2, h3⟩
    obtain ⟨n, rfl⟩ := N.covers_omega n hn
    have hv (i : Fin n) : ∃ y, Related M p (N.numeral i) y :=
      (hn' _).mp ((N.numeral_mem_iff _ _).mpr i.2)
    choose v hv using hv
    refine ⟨n, v, fun i ↦ h2 _ _ (hv i), h1, fun x y ↦ ⟨fun hxy ↦ ?_, ?_⟩⟩
    · obtain ⟨k, hk, rfl⟩ := (StandardOmega.mem_numeral_iff hω).mp ((hn' x).mpr ⟨y, hxy⟩)
      exact ⟨⟨k, hk⟩, rfl, h3 _ _ _ hxy (hv ⟨k, hk⟩)⟩
    · rintro ⟨i, rfl, rfl⟩
      exact hv i
  · rintro ⟨n, v, hv, hp⟩
    refine ⟨hp.1, ⟨_, hp.isLength hω⟩, fun x y hxy ↦ ?_, fun x y y' hxy hxy' ↦ ?_⟩
    · obtain ⟨i, -, rfl⟩ := (hp.2 _ _).mp hxy
      exact hv i
    · obtain ⟨i, rfl, rfl⟩ := (hp.2 _ _).mp hxy
      exact ((hp.related_iff i y').mp hxy').symm

/-- [The finite sequences in a set form a set](goal). -/
theorem exists_sequences (hM : SatisfiesZF M) (hω : ∀ n x, M.mem x (N.numeral n) → M.mem x N.omega)
    (t : M.Carrier) : ∃ Q, ∀ p, M.mem p Q ↔ IsSequenceIn N t p := by
  obtain ⟨prod, hprod⟩ := exists_product hM N.omega t
  obtain ⟨pow, hpow⟩ := hM.power_set prod
  obtain ⟨Q, hQ⟩ := exists_separation hM (p := fun p ↦ IsSequenceIn N t p)
    (by membership_definable) pow
  refine ⟨Q, fun p ↦ (hQ p).trans ⟨And.right, fun hp ↦ ⟨(hpow p).mpr fun e he ↦ ?_, hp⟩⟩⟩
  obtain ⟨n, v, hv, hv'⟩ := (isSequenceIn_iff hω).mp hp
  obtain ⟨x, y, hxy⟩ := hv'.1 e he
  obtain ⟨i, rfl, rfl⟩ := (hv'.2 x y).mp ⟨e, he, hxy⟩
  exact (hprod e).mpr ⟨_, _, N.numeral_mem _, hv i, hxy⟩

/-! ### Codes of formulas -/

variable (N) in
/-- The relation q is the graph of the pairing function for natural numbers. -/
def IsPairing (q : M.Carrier → M.Carrier → M.Carrier → Prop) : Prop :=
  Definable₃ M q ∧ ∀ i j k, q (N.numeral i) (N.numeral j) (N.numeral k) ↔ k = Nat.pair i j

lemma exists_isPairing (hM : SatisfiesZF M) : ∃ q, IsPairing N q := by
  obtain ⟨q, hq, h⟩ := numDefinable_pair (N := N) hM
  refine ⟨fun x y z ↦ q ![x, y, z], hq.congr fun v ↦ iff_of_eq (congrArg q (funext fun i ↦ ?_)),
    fun m n k ↦ Iff.trans (iff_of_eq (congrArg q (funext fun i ↦ ?_))) (h ![m, n, k])⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl

variable (q : M.Carrier → M.Carrier → M.Carrier → Prop)

variable (N) in
/-- The number m codes the triple (k, i, j). -/
def IsTripleCode (k : ℕ) (i j m : M.Carrier) : Prop :=
  M.mem i N.omega ∧ M.mem j N.omega ∧ ∃ u, M.mem u N.omega ∧ q i j u ∧ q (N.numeral k) u m

/-- The element p belongs to the value of the function E at m. -/
def IsInValue (E m p : M.Carrier) : Prop := ∃ Y, Related M E m Y ∧ M.mem p Y

variable (N) in
/-- The clauses in the definition of truth: the formula with the code m is true for the sequence p,
where E gives the truth sets of the formulas with smaller codes. -/
def TruthClause (a t E m p : M.Carrier) : Prop :=
  (∃ i j, IsTripleCode N q 0 i j m ∧ ∃ x y, Related M p i x ∧ Related M p j y ∧ x = y) ∨
  (∃ i j, IsTripleCode N q 1 i j m ∧ ∃ x y, Related M p i x ∧ Related M p j y ∧ M.mem x y) ∨
  (∃ i j, IsTripleCode N q 2 i j m ∧ ∃ x, Related M p i x ∧ M.mem x a) ∨
  (∃ i j, IsTripleCode N q 3 i j m ∧ (IsInValue E i p → IsInValue E j p)) ∨
  ∃ i j, IsTripleCode N q 4 i j m ∧ ∀ z p', M.mem z t → IsExtension N p z p' → IsInValue E i p'

variable (N) in
/-- The function E gives the truth sets of the formulas in the structure t with the predicate a. -/
def IsSatisfaction (a t E : M.Carrier) : Prop :=
  ∀ m p, M.mem m N.omega → IsSequenceIn N t p → (IsInValue E m p ↔ TruthClause N q a t E m p)

variable {q}

lemma isTripleCode_iff (hq : IsPairing N q) {k i j m : ℕ} :
    IsTripleCode N q k (N.numeral i) (N.numeral j) (N.numeral m) ↔
      m = Nat.pair k (Nat.pair i j) := by
  constructor
  · rintro ⟨-, -, u, hu, h1, h2⟩
    obtain ⟨u, rfl⟩ := N.covers_omega u hu
    obtain rfl := (hq.2 _ _ _).mp h1
    exact (hq.2 _ _ _).mp h2
  · rintro rfl
    exact ⟨N.numeral_mem _, N.numeral_mem _, _, N.numeral_mem _, (hq.2 _ _ _).mpr rfl,
      (hq.2 _ _ _).mpr rfl⟩

lemma definable_isInValue : Definable₃ M (IsInValue (M := M)) := by
  unfold IsInValue; membership_definable

macro_rules
  | `(tactic| membership_definable_rule) =>
    `(tactic| refine Definable₃.subst definable_isInValue ?_ ?_ ?_)

macro_rules
  | `(tactic| membership_definable_rule) =>
    `(tactic| refine Definable₃.subst (And.left ‹IsPairing _ _›) ?_ ?_ ?_)

lemma definable_isTripleCode (hq : IsPairing N q) (k : ℕ) : Definable₃ M (IsTripleCode N q k) := by
  unfold IsTripleCode; membership_definable

macro_rules
  | `(tactic| membership_definable_rule) =>
    `(tactic| refine Definable₃.subst (definable_isTripleCode ‹IsPairing _ _› _) ?_ ?_ ?_)

lemma definable_truthClause (hq : IsPairing N q) (a : M.Carrier) :
    Definable₄ M (TruthClause N q a) := by
  unfold TruthClause; membership_definable

macro_rules
  | `(tactic| membership_definable_rule) =>
    `(tactic| refine Definable₄.subst (definable_truthClause ‹IsPairing _ _› _) ?_ ?_ ?_ ?_)

lemma definable_isSatisfaction (hq : IsPairing N q) (a : M.Carrier) :
    Definable₂ M (IsSatisfaction N q a) := by
  unfold IsSatisfaction; membership_definable

macro_rules
  | `(tactic| membership_definable_rule) =>
    `(tactic| refine Definable₂.subst (definable_isSatisfaction ‹IsPairing _ _› _) ?_ ?_)

/-- The components of a triple are smaller than its code. -/
lemma lt_tripleCode (k i j : ℕ) : i < Nat.pair (k + 1) (Nat.pair i j) ∧
    j < Nat.pair (k + 1) (Nat.pair i j) := by
  have h1 : Nat.pair i j < Nat.pair (k + 1) (Nat.pair i j) := by
    obtain ⟨r, hr⟩ : ∃ r, Nat.pair i j = r := ⟨_, rfl⟩
    rw [hr]
    unfold Nat.pair
    split_ifs with h
    · have := Nat.le_mul_self r
      omega
    · omega
  exact ⟨(Nat.left_le_pair i j).trans_lt h1, (Nat.right_le_pair i j).trans_lt h1⟩

/-- The clauses depend only on the values of E at smaller numbers. -/
lemma truthClause_congr (hq : IsPairing N q) {a t E E' p : M.Carrier} {m : ℕ}
    (h : ∀ k < m, ∀ p, (IsSequenceIn N t p) →
      (IsInValue E (N.numeral k) p ↔ IsInValue E' (N.numeral k) p))
    (hM : SatisfiesZF M) (hω : ∀ n x, M.mem x (N.numeral n) → M.mem x N.omega)
    (hp : IsSequenceIn N t p) :
    TruthClause N q a t E (N.numeral m) p ↔ TruthClause N q a t E' (N.numeral m) p := by
  unfold TruthClause
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ ?_)))
  · refine exists_congr fun i ↦ exists_congr fun j ↦ and_congr_right fun hc ↦ ?_
    obtain ⟨i, rfl⟩ := N.covers_omega i hc.1
    obtain ⟨j, rfl⟩ := N.covers_omega j hc.2.1
    obtain rfl := (isTripleCode_iff hq).mp hc
    rw [h i (lt_tripleCode 2 i j).1 p hp, h j (lt_tripleCode 2 i j).2 p hp]
  · refine exists_congr fun i ↦ exists_congr fun j ↦ and_congr_right fun hc ↦ ?_
    obtain ⟨i, rfl⟩ := N.covers_omega i hc.1
    obtain ⟨j, rfl⟩ := N.covers_omega j hc.2.1
    obtain rfl := (isTripleCode_iff hq).mp hc
    refine forall_congr' fun z ↦ forall_congr' fun p' ↦ forall_congr' fun hz ↦
      forall_congr' fun hp' ↦ h i (lt_tripleCode 3 i j).1 p' ?_
    obtain ⟨n, v, hv, hvp⟩ := (isSequenceIn_iff hω).mp hp
    refine (isSequenceIn_iff hω).mpr ⟨_, _, fun i ↦ ?_, hp'.isSeq hM hω hvp⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · rwa [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
      exact hv i

/-- [The truth sets of the formulas form a function in M](goal). -/
theorem exists_isSatisfaction (hM : SatisfiesZF M)
    (hω : ∀ n x, M.mem x (N.numeral n) → M.mem x N.omega) (hq : IsPairing N q) (a t : M.Carrier) :
    ∃ E, IsSatisfaction N q a t E := by
  obtain ⟨Q, hQ⟩ := exists_sequences hM hω t
  obtain ⟨Rω, hRω, hwfω⟩ := exists_membershipRelation hM N.omega
  obtain ⟨E, -, -, -, hE, hEG⟩ := exists_recursion hM hwfω
    (G := fun m S y ↦ ∀ p, M.mem p y ↔ M.mem p Q ∧ TruthClause N q a t S m p)
    (by membership_definable) fun m S ↦ by
      obtain ⟨y, hy⟩ := exists_separation hM (p := fun p ↦ TruthClause N q a t S m p)
        (by membership_definable) Q
      exact ⟨y, hy, fun y' hy' ↦ hM.extensionality _ _ fun p ↦ (hy' p).trans (hy p).symm⟩
  refine ⟨E, fun m p hm hp ↦ ?_⟩
  obtain ⟨m, rfl⟩ := N.covers_omega m hm
  obtain ⟨S, hS⟩ := exists_isPredecessorGraph hM (P := N.omega) (R := Rω) (N.numeral m)
    (f := Related M E) (by membership_definable) fun z hz _ ↦ hE z hz
  obtain ⟨y, hy, hyu⟩ := hE _ hm
  have h1 : IsInValue E (N.numeral m) p ↔ M.mem p y :=
    ⟨fun ⟨Y, hY, hpY⟩ ↦ hyu Y hY ▸ hpY, fun h ↦ ⟨y, hy, h⟩⟩
  rw [h1, hEG _ hm S hS y hy p, hQ, and_iff_right hp]
  refine truthClause_congr hq (fun k hk p' _ ↦ exists_congr fun Y ↦ and_congr_left fun _ ↦ ?_)
    hM hω hp
  constructor
  · rintro ⟨e, he, hkY⟩
    obtain ⟨y', z, -, -, h2, h3⟩ := (hS e).mp he
    obtain ⟨rfl, rfl⟩ := pair_injective hM hkY h3
    exact h2
  · intro h
    obtain ⟨e, he⟩ := exists_pair hM (N.numeral k) Y
    exact ⟨e, (hS e).mpr ⟨_, _, N.numeral_mem k, (hRω _ _).mpr
      ⟨N.numeral_mem k, hm, (N.numeral_mem_iff _ _).mpr hk⟩, h, he⟩, he⟩

/-- [Two functions which give the truth sets agree](goal). -/
theorem IsSatisfaction.agree (hM : SatisfiesZF M)
    (hω : ∀ n x, M.mem x (N.numeral n) → M.mem x N.omega) (hq : IsPairing N q)
    {a t E E' : M.Carrier} (h : IsSatisfaction N q a t E) (h' : IsSatisfaction N q a t E') (m : ℕ)
    {p : M.Carrier} (hp : IsSequenceIn N t p) :
    IsInValue E (N.numeral m) p ↔ IsInValue E' (N.numeral m) p := by
  induction m using Nat.strong_induction_on generalizing p with
  | _ m ih =>
    rw [h _ _ (N.numeral_mem m) hp, h' _ _ (N.numeral_mem m) hp]
    exact truthClause_congr hq (fun k hk p' hp' ↦ ih k hk hp') hM hω hp

/-! ### Truth in the structure t -/

/-- The elements of t with the membership relation of M and the predicate "belongs to a". -/
@[instance_reducible]
def innerStructure (a t : M.Carrier) :
    relativeMembershipLanguage.Structure {z : M.Carrier // M.mem z t} where
  funMap := by
    intro n f
    cases f
  RelMap := by
    intro n r args
    cases r with
    | oracle => exact M.mem (args 0).1 a
    | membership => exact M.mem (args 0).1 (args 1).1

/-- The truth of a formula in the structure t. -/
def InnerRealizes (a t : M.Carrier) {n : ℕ} (φ : relativeMembershipLanguage.BoundedFormula Empty n)
    (v : Fin n → {z : M.Carrier // M.mem z t}) : Prop :=
  let _ := innerStructure a t
  φ.Realize Empty.elim v

section Codes

variable (hM : SatisfiesZF M) (hω : ∀ n x, M.mem x (N.numeral n) → M.mem x N.omega)
  (hq : IsPairing N q) {a t E : M.Carrier} (hE : IsSatisfaction N q a t E)

include hω in
lemma isSequenceIn_of_isSeq {n : ℕ} {v : Fin n → {z : M.Carrier // M.mem z t}} {p : M.Carrier}
    (hp : IsSeq N (fun i ↦ (v i).1) p) : IsSequenceIn N t p :=
  (isSequenceIn_iff hω).mpr ⟨n, _, fun i ↦ (v i).2, hp⟩

include hq in
/-- A triple is coded in one way only. -/
lemma truthClause_of_pair {k i j : ℕ} {p : M.Carrier} :
    TruthClause N q a t E (N.numeral (Nat.pair k (Nat.pair i j))) p ↔
      (k = 0 ∧ ∃ x y, Related M p (N.numeral i) x ∧ Related M p (N.numeral j) y ∧ x = y) ∨
      (k = 1 ∧ ∃ x y, Related M p (N.numeral i) x ∧ Related M p (N.numeral j) y ∧ M.mem x y) ∨
      (k = 2 ∧ ∃ x, Related M p (N.numeral i) x ∧ M.mem x a) ∨
      (k = 3 ∧ (IsInValue E (N.numeral i) p → IsInValue E (N.numeral j) p)) ∨
      (k = 4 ∧ ∀ z p', M.mem z t → IsExtension N p z p' → IsInValue E (N.numeral i) p') := by
  have key (l : ℕ) (P : M.Carrier → M.Carrier → Prop) :
      (∃ i' j', IsTripleCode N q l i' j' (N.numeral (Nat.pair k (Nat.pair i j))) ∧ P i' j') ↔
        k = l ∧ P (N.numeral i) (N.numeral j) := by
    constructor
    · rintro ⟨i', j', hc, h⟩
      obtain ⟨i', rfl⟩ := N.covers_omega i' hc.1
      obtain ⟨j', rfl⟩ := N.covers_omega j' hc.2.1
      obtain ⟨rfl, h2⟩ := Nat.pair_eq_pair.mp ((isTripleCode_iff hq).mp hc)
      obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp h2
      exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩
      exact ⟨_, _, (isTripleCode_iff hq).mpr rfl, h⟩
  unfold TruthClause
  rw [key 0, key 1, key 2, key 3, key 4]

include hM hω in
/-- The clause for the quantifier. -/
lemma forall_iff_innerRealizes_all {n i : ℕ}
    {φ : relativeMembershipLanguage.BoundedFormula Empty (n + 1)}
    (hi : ∀ (v : Fin (n + 1) → {z : M.Carrier // M.mem z t}) (p : M.Carrier),
      IsSeq N (fun i ↦ (v i).1) p → (IsInValue E (N.numeral i) p ↔ InnerRealizes a t φ v))
    {v : Fin n → {z : M.Carrier // M.mem z t}} {p : M.Carrier} (hp : IsSeq N (fun i ↦ (v i).1) p) :
    (∀ z p', M.mem z t → IsExtension N p z p' → IsInValue E (N.numeral i) p') ↔
      InnerRealizes a t φ.all v := by
  have hsn (z : {z : M.Carrier // M.mem z t}) :
      (fun i ↦ ((Fin.snoc v z : Fin (n + 1) → {z : M.Carrier // M.mem z t}) i).1) =
        (Fin.snoc (fun i ↦ (v i).1) z.1 : Fin (n + 1) → M.Carrier) := by
    funext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
  have h1 : InnerRealizes a t φ.all v ↔ ∀ z, InnerRealizes a t φ (Fin.snoc v z) := Iff.rfl
  rw [h1]
  constructor
  · intro h z
    obtain ⟨p', hp'⟩ := exists_isExtension hM hω hp z.1
    exact (hi _ p' (by rw [hsn]; exact hp'.isSeq hM hω hp)).mp (h z.1 p' z.2 hp')
  · intro h z p' hz hp'
    exact (hi (Fin.snoc v ⟨z, hz⟩) p' (by rw [hsn]; exact hp'.isSeq hM hω hp)).mpr (h ⟨z, hz⟩)

private lemma clause_three {A B C D F : Prop} : ((3 = 0 ∧ A) ∨ (3 = 1 ∧ B) ∨ (3 = 2 ∧ C) ∨
    (3 = 3 ∧ D) ∨ (3 = 4 ∧ F)) ↔ D := by simp

private lemma clause_four {A B C D F : Prop} : ((4 = 0 ∧ A) ∨ (4 = 1 ∧ B) ∨ (4 = 2 ∧ C) ∨
    (4 = 3 ∧ D) ∨ (4 = 4 ∧ F)) ↔ F := by simp

include hM hω hE hq in
/-- [Each formula has a code](goal). -/
theorem exists_code {n : ℕ} (φ : relativeMembershipLanguage.BoundedFormula Empty n) :
    ∃ m, ∀ (v : Fin n → {z : M.Carrier // M.mem z t}) (p : M.Carrier),
      IsSeq N (fun i ↦ (v i).1) p → (IsInValue E (N.numeral m) p ↔ InnerRealizes a t φ v) := by
  induction φ with
  | falsum =>
    refine ⟨Nat.pair 5 (Nat.pair 0 0), fun v p hp ↦ ?_⟩
    rw [hE _ _ (N.numeral_mem _) (isSequenceIn_of_isSeq hω hp), truthClause_of_pair hq]
    exact iff_of_false (by simp) id
  | equal s₁ s₂ =>
    obtain (e | i) | f := s₁
    · exact e.elim
    · obtain (e | j) | f := s₂
      · exact e.elim
      · refine ⟨Nat.pair 0 (Nat.pair i j), fun v p hp ↦ ?_⟩
        rw [hE _ _ (N.numeral_mem _) (isSequenceIn_of_isSeq hω hp), truthClause_of_pair hq]
        simp only [hp.related_iff]
        change _ ↔ v i = v j
        simp [Subtype.ext_iff]
      · exact nomatch f
    · exact nomatch f
  | @rel n l R ts =>
    cases R with
    | oracle =>
      obtain ⟨s, hs⟩ : ∃ s, ts 0 = s := ⟨_, rfl⟩
      obtain (e | i) | f := s
      · exact e.elim
      · refine ⟨Nat.pair 2 (Nat.pair i 0), fun v p hp ↦ ?_⟩
        rw [hE _ _ (N.numeral_mem _) (isSequenceIn_of_isSeq hω hp), truthClause_of_pair hq]
        have h1 : InnerRealizes a t (BoundedFormula.rel (L := relativeMembershipLanguage)
            RelativeRelation.oracle ts) v ↔ M.mem (v i).1 a := by
          let _ := innerStructure a t
          change M.mem (Term.realize (M := {z : M.Carrier // M.mem z t}) (Sum.elim Empty.elim v)
            (ts 0)).1 a ↔ _
          rw [hs]
          exact Iff.rfl
        rw [h1]
        simp [hp.related_iff]
      · exact nomatch f
    | membership =>
      obtain ⟨s, hs⟩ : ∃ s, ts 0 = s := ⟨_, rfl⟩
      obtain ⟨s', hs'⟩ : ∃ s, ts 1 = s := ⟨_, rfl⟩
      obtain (e | i) | f := s
      · exact e.elim
      · obtain (e | j) | f := s'
        · exact e.elim
        · refine ⟨Nat.pair 1 (Nat.pair i j), fun v p hp ↦ ?_⟩
          rw [hE _ _ (N.numeral_mem _) (isSequenceIn_of_isSeq hω hp), truthClause_of_pair hq]
          have h1 : InnerRealizes a t (BoundedFormula.rel (L := relativeMembershipLanguage)
              RelativeRelation.membership ts) v ↔ M.mem (v i).1 (v j).1 := by
            let _ := innerStructure a t
            change M.mem (Term.realize (M := {z : M.Carrier // M.mem z t}) (Sum.elim Empty.elim v)
              (ts 0)).1 (Term.realize (M := {z : M.Carrier // M.mem z t}) (Sum.elim Empty.elim v)
                (ts 1)).1 ↔ _
            rw [hs, hs']
            exact Iff.rfl
          rw [h1]
          simp [hp.related_iff]
        · exact nomatch f
      · exact nomatch f
  | imp φ ψ ihφ ihψ =>
    obtain ⟨i, hi⟩ := ihφ
    obtain ⟨j, hj⟩ := ihψ
    refine ⟨Nat.pair 3 (Nat.pair i j), fun v p hp ↦ ?_⟩
    rw [hE _ _ (N.numeral_mem _) (isSequenceIn_of_isSeq hω hp), truthClause_of_pair hq,
      hi v p hp, hj v p hp, clause_three]
    exact Iff.rfl
  | @all n φ ih =>
    obtain ⟨i, hi⟩ := ih
    refine ⟨Nat.pair 4 (Nat.pair i 0), fun v p hp ↦ ?_⟩
    rw [hE _ _ (N.numeral_mem _) (isSequenceIn_of_isSeq hω hp), truthClause_of_pair hq,
      clause_four]
    exact forall_iff_innerRealizes_all hM hω hi hp

include hM hω hE hq in
/-- [Each number is the code of a formula, for each number of variables](goal). -/
theorem exists_formula_of_code (m n : ℕ) :
    ∃ φ : relativeMembershipLanguage.BoundedFormula Empty n,
      ∀ (v : Fin n → {z : M.Carrier // M.mem z t}) (p : M.Carrier),
        IsSeq N (fun i ↦ (v i).1) p → (IsInValue E (N.numeral m) p ↔ InnerRealizes a t φ v) := by
  induction m using Nat.strong_induction_on generalizing n with
  | _ m ih =>
    obtain ⟨k, i, j, rfl⟩ : ∃ k i j, m = Nat.pair k (Nat.pair i j) :=
      ⟨m.unpair.1, m.unpair.2.unpair.1, m.unpair.2.unpair.2, by
        rw [Nat.pair_unpair, Nat.pair_unpair]⟩
    have hbot (h : ∀ (v : Fin n → {z : M.Carrier // M.mem z t}) (p : M.Carrier),
        IsSeq N (fun i ↦ (v i).1) p →
          ¬ TruthClause N q a t E (N.numeral (Nat.pair k (Nat.pair i j))) p) :
        ∃ φ : relativeMembershipLanguage.BoundedFormula Empty n,
          ∀ (v : Fin n → {z : M.Carrier // M.mem z t}) (p : M.Carrier),
            IsSeq N (fun i ↦ (v i).1) p →
              (IsInValue E (N.numeral (Nat.pair k (Nat.pair i j))) p ↔ InnerRealizes a t φ v) :=
      ⟨⊥, fun v p hp ↦ by
        rw [hE _ _ (N.numeral_mem _) (isSequenceIn_of_isSeq hω hp)]
        exact iff_of_false (h v p hp) id⟩
    have hrel {v : Fin n → {z : M.Carrier // M.mem z t}} {p : M.Carrier}
        (hp : IsSeq N (fun i ↦ (v i).1) p) {l : ℕ} {x : M.Carrier}
        (h : Related M p (N.numeral l) x) : l < n := by
      obtain ⟨l', hl', -⟩ := (hp.2 _ _).mp h
      exact (N.numeral_injective hl') ▸ l'.2
    match k, ih, hbot with
    | 0, _, hbot =>
      by_cases hij : i < n ∧ j < n
      · refine ⟨Term.bdEqual (.var (.inr ⟨i, hij.1⟩)) (.var (.inr ⟨j, hij.2⟩)), fun v p hp ↦ ?_⟩
        rw [hE _ _ (N.numeral_mem _) (isSequenceIn_of_isSeq hω hp), truthClause_of_pair hq]
        have h1 := hp.related_iff ⟨i, hij.1⟩
        have h2 := hp.related_iff ⟨j, hij.2⟩
        simp only at h1 h2
        change _ ↔ v ⟨i, hij.1⟩ = v ⟨j, hij.2⟩
        simp [h1, h2, Subtype.ext_iff]
      · refine hbot fun v p hp h ↦ hij ?_
        obtain ⟨-, x, y, hx, hy, -⟩ | h := (truthClause_of_pair hq).mp h
        · exact ⟨hrel hp hx, hrel hp hy⟩
        · simp at h
    | 1, _, hbot =>
      by_cases hij : i < n ∧ j < n
      · refine ⟨Relations.boundedFormula₂ (L := relativeMembershipLanguage)
          RelativeRelation.membership (.var (.inr ⟨i, hij.1⟩)) (.var (.inr ⟨j, hij.2⟩)),
          fun v p hp ↦ ?_⟩
        rw [hE _ _ (N.numeral_mem _) (isSequenceIn_of_isSeq hω hp), truthClause_of_pair hq]
        have h1 := hp.related_iff ⟨i, hij.1⟩
        have h2 := hp.related_iff ⟨j, hij.2⟩
        simp only at h1 h2
        change _ ↔ M.mem (v ⟨i, hij.1⟩).1 (v ⟨j, hij.2⟩).1
        simp [h1, h2]
      · refine hbot fun v p hp h ↦ hij ?_
        obtain h | ⟨-, x, y, hx, hy, -⟩ | h := (truthClause_of_pair hq).mp h
        · simp at h
        · exact ⟨hrel hp hx, hrel hp hy⟩
        · simp at h
    | 2, _, hbot =>
      by_cases hi : i < n
      · refine ⟨Relations.boundedFormula₁ (L := relativeMembershipLanguage)
          RelativeRelation.oracle (.var (.inr ⟨i, hi⟩)), fun v p hp ↦ ?_⟩
        rw [hE _ _ (N.numeral_mem _) (isSequenceIn_of_isSeq hω hp), truthClause_of_pair hq]
        have h1 := hp.related_iff ⟨i, hi⟩
        simp only at h1
        change _ ↔ M.mem (v ⟨i, hi⟩).1 a
        simp [h1]
      · refine hbot fun v p hp h ↦ hi ?_
        obtain h | h | ⟨-, x, hx, -⟩ | h := (truthClause_of_pair hq).mp h
        · simp at h
        · simp at h
        · exact hrel hp hx
        · simp at h
    | 3, ih, _ =>
      obtain ⟨φ, hφ⟩ := ih i (lt_tripleCode 2 i j).1 n
      obtain ⟨ψ, hψ⟩ := ih j (lt_tripleCode 2 i j).2 n
      refine ⟨φ.imp ψ, fun v p hp ↦ ?_⟩
      rw [hE _ _ (N.numeral_mem _) (isSequenceIn_of_isSeq hω hp), truthClause_of_pair hq,
        hφ v p hp, hψ v p hp, clause_three]
      exact Iff.rfl
    | 4, ih, _ =>
      obtain ⟨φ, hφ⟩ := ih i (lt_tripleCode 3 i j).1 (n + 1)
      refine ⟨φ.all, fun v p hp ↦ ?_⟩
      rw [hE _ _ (N.numeral_mem _) (isSequenceIn_of_isSeq hω hp), truthClause_of_pair hq,
        clause_four]
      exact forall_iff_innerRealizes_all hM hω hφ hp
    | k + 5, _, hbot =>
      refine hbot fun v p hp h ↦ ?_
      have := (truthClause_of_pair hq).mp h
      simp at this

end Codes

end Papers.DixmierSpectra260926319v2.Certificate.OmegaModel
