module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Ordinal.Rank
public import Papers.ComplexityPolishSubgroups20261115.Helpers.FriedmanBoundednessStatement

/-!
# Friedman's boundedness theorem

A Borel equivalence relation that is Borel reducible to the isomorphism of binary relations on the
natural numbers is Borel reducible to one of the relations `T(α)` of Friedman's hierarchy, for a
countable ordinal `α` (Friedman, *Borel and Baire reducibility*, Fundamenta Mathematicae 164 (2000),
Theorem 1.5).

* The relation `BackForth a` is the back-and-forth equivalence of rank `a` between pairs of a binary
  relation and a finite tuple. For countable `a` it is Borel reducible to a relation of Friedman's
  hierarchy (`reducible_backForth`).
* Isomorphic relations are equivalent for every rank. For an analytic set of pairs of relations that
  are not isomorphic, one countable rank separates all the pairs (`exists_not_backForth`). This is
  the boundedness theorem for analytic sets of well-founded trees, proved for the tree of the finite
  attempts to build an isomorphism.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.FriedmanBoundedness

open Set Order Topology MeasureTheory
open scoped Ordinal

/-! ## Relations reducible to a level of the hierarchy -/

section Reducible

/-- Borel reducibility to a level. -/
def ReducibleTo {X : Type*} [MeasurableSpace X] (E : X → X → Prop) (L : FriedmanLevel) : Prop :=
  @BorelReducible X L.Carrier _ L.measurableSpace E L.Rel

/-- Borel reducibility to one of the countable levels of the hierarchy. -/
def Reducible {X : Type*} [MeasurableSpace X] (E : X → X → Prop) : Prop :=
  ∃ a : CountableOrdinal, ReducibleTo E (friedmanLevel a.val)

variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]

theorem measurable_mk_level {ι : Type} (L : ι → FriedmanLevel) (i : ι) :
    @Measurable (L i).Carrier (friedmanLimitLevel L).Carrier (L i).measurableSpace
      (friedmanLimitLevel L).measurableSpace (fun x ↦ (⟨i, x⟩ : Σ i, (L i).Carrier)) := by
  let _ (i : ι) : MeasurableSpace (L i).Carrier := (L i).measurableSpace
  intro s hs
  exact MeasurableSpace.measurableSet_iInf.mp hs i

theorem ReducibleTo.successor {E : Z → Z → Prop} {L : FriedmanLevel} (h : ReducibleTo E L)
    {g : ℕ → X → Z} (hg : ∀ n, Measurable (g n)) :
    ReducibleTo (fun x y ↦ friedmanNCSRel E (fun n ↦ g n x) (fun n ↦ g n y))
      (friedmanSuccessorLevel L) := by
  obtain ⟨f, hf, h⟩ := h
  let _ : MeasurableSpace L.Carrier := L.measurableSpace
  refine ⟨fun x n ↦ f (g n x), measurable_pi_lambda _ fun n ↦ hf.comp (hg n), fun x y ↦ ?_⟩
  exact and_congr (forall_congr' fun n ↦ exists_congr fun m ↦ h _ _)
    (forall_congr' fun n ↦ exists_congr fun m ↦ h _ _)

theorem ReducibleTo.limit {E : X → X → Prop} {ι : Type} {L : ι → FriedmanLevel} {i : ι}
    (h : ReducibleTo E (L i)) : ReducibleTo E (friedmanLimitLevel L) := by
  obtain ⟨f, hf, h⟩ := h
  let _ := (L i).measurableSpace
  let _ := (friedmanLimitLevel L).measurableSpace
  exact ⟨fun x ↦ ⟨i, f x⟩, (measurable_mk_level L i).comp hf,
    fun x y ↦ (h x y).trans ⟨fun h ↦ ⟨rfl, h⟩, fun ⟨_, h⟩ ↦ h⟩⟩

theorem ReducibleTo.forall_nat {E : ℕ → X → X → Prop} {ι : Type} {L : ι → FriedmanLevel} {t : ℕ → ι}
    (ht : Function.Injective t) (h : ∀ n, ReducibleTo (E n) (L (t n))) :
    ReducibleTo (fun x y ↦ ∀ n, E n x y) (friedmanSuccessorLevel (friedmanLimitLevel L)) := by
  choose f hf h using h
  let _ (i : ι) : MeasurableSpace (L i).Carrier := (L i).measurableSpace
  let _ := (friedmanLimitLevel L).measurableSpace
  refine ⟨fun x n ↦ ⟨t n, f n x⟩, measurable_pi_lambda _ fun n ↦
    (measurable_mk_level L (t n)).comp (hf n), fun x y ↦ ⟨?_, ?_⟩⟩
  · intro hxy
    exact ⟨fun n ↦ ⟨n, rfl, (h n x y).mp (hxy n)⟩, fun n ↦ ⟨n, rfl, (h n x y).mp (hxy n)⟩⟩
  · rintro ⟨hxy, -⟩ n
    obtain ⟨m, hm, hrel⟩ := hxy n
    obtain rfl : n = m := ht hm
    exact (h n x y).mpr hrel

theorem ReducibleTo.mono {E : X → X → Prop} {a : Ordinal.{0}} (h : ReducibleTo E (friedmanLevel a))
    (b : Ordinal.{0}) (hab : a ≤ b) : ReducibleTo E (friedmanLevel b) := by
  induction b using Ordinal.limitRecOn with
  | zero => rwa [← nonpos_iff_eq_zero.mp hab]
  | add_one b ih =>
    rcases hab.lt_or_eq with hab | rfl
    · rw [friedmanLevel_succ]
      have h1 := ReducibleTo.successor (ih (Order.lt_add_one_iff.mp hab))
        (g := fun _ (x : X) ↦ x) fun _ ↦ measurable_id
      have h2 : (fun x y : X ↦ friedmanNCSRel E (fun _ ↦ x) (fun _ ↦ y)) = E := by
        funext x y
        simp [friedmanNCSRel]
      rwa [h2] at h1
    · exact h
  | limit l hl ih =>
    rcases hab.lt_or_eq with hab | rfl
    · rw [friedmanLevel_limit l hl]
      refine ReducibleTo.limit (i := Ordinal.ToType.mk ⟨a, hab⟩) ?_
      simpa using h
    · exact h

theorem reducible_eq {v : X → ℕ} (hv : Measurable v) : Reducible fun x y ↦ v x = v y := by
  refine ⟨⟨0, Ordinal.omega_pos 1⟩, ?_⟩
  change ReducibleTo _ (friedmanLevel 0)
  rw [friedmanLevel_zero]
  exact ⟨v, hv, fun _ _ ↦ Iff.rfl⟩

theorem Reducible.jump {E : Z → Z → Prop} (h : Reducible E) {g : ℕ → X → Z}
    (hg : ∀ n, Measurable (g n)) :
    Reducible fun x y ↦ friedmanNCSRel E (fun n ↦ g n x) (fun n ↦ g n y) := by
  obtain ⟨a, h⟩ := h
  refine ⟨a.succ, ?_⟩
  rw [CountableOrdinal.succ_val, friedmanLevel_succ]
  exact h.successor hg

theorem Reducible.forall_nat {E : ℕ → X → X → Prop} (h : ∀ n, Reducible (E n)) :
    Reducible fun x y ↦ ∀ n, E n x y := by
  choose a h using h
  let s : Ordinal.{0} := ⨆ n, (a n).val
  have hs : s < ω₁ := Ordinal.iSup_lt_omega_one fun n ↦ (a n).property
  let l : Ordinal.{0} := s + ω
  have hl : l < ω₁ := CountableOrdinal.add_lt_omega_one hs Ordinal.omega0_lt_omega_one
  have hlim : IsSuccLimit l := Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0
  refine ⟨CountableOrdinal.succ ⟨l, hl⟩, ?_⟩
  rw [CountableOrdinal.succ_val, friedmanLevel_succ, friedmanLevel_limit l hlim]
  have hlt (n : ℕ) : s + n < l := by
    exact add_lt_add_right (Ordinal.natCast_lt_omega0 n) s
  refine ReducibleTo.forall_nat (t := fun n ↦ Ordinal.ToType.mk ⟨s + n, hlt n⟩) ?_ fun n ↦ ?_
  · intro m n hmn
    have h1 := congrArg Subtype.val (Ordinal.ToType.mk.injective hmn)
    exact_mod_cast (add_right_inj s).mp h1
  · have h1 := (h n).mono (s + n) ((Ordinal.le_iSup (fun n ↦ (a n).val) n).trans
      (le_add_of_nonneg_right zero_le))
    simpa using h1

theorem Reducible.forall_countable {ι : Type*} [Countable ι] [Nonempty ι] {E : ι → X → X → Prop}
    (h : ∀ i, Reducible (E i)) : Reducible fun x y ↦ ∀ i, E i x y := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  have h1 := Reducible.forall_nat fun n ↦ h (e n)
  have h2 : (fun x y ↦ ∀ n, E (e n) x y) = fun x y ↦ ∀ i, E i x y := by
    funext x y
    exact propext ⟨fun h i ↦ by
      obtain ⟨n, rfl⟩ := he i
      exact h n, fun h n ↦ h _⟩
  rwa [h2] at h1

omit [MeasurableSpace X] in
theorem Reducible.comp {X : Type*} [MeasurableSpace X] {E : Z → Z → Prop} (h : Reducible E)
    {g : X → Z} (hg : Measurable g) :
    Reducible fun x y ↦ E (g x) (g y) := by
  obtain ⟨a, f, hf, h⟩ := h
  let _ := (friedmanLevel a.val).measurableSpace
  exact ⟨a, f ∘ g, hf.comp hg, fun x y ↦ h _ _⟩

end Reducible

/-! ## Back-and-forth equivalence -/

/-- A binary relation with a finite tuple of natural numbers, given by its code. -/
abbrev Pointed := BinaryRelationCode × ℕ

/-- The code of a tuple. -/
def code (l : List ℕ) : ℕ := Encodable.encode l

/-- The tuple with a given code. -/
def tuple (t : ℕ) : List ℕ := Denumerable.ofNat (List ℕ) t

@[simp] theorem tuple_code (l : List ℕ) : tuple (code l) = l := Denumerable.ofNat_encode l

/-- The tuple with one more element, in front of the others. -/
def extend (c : ℕ) (p : Pointed) : Pointed := (p.1, code (c :: tuple p.2))

/-- The atomic information about two entries of the tuple. -/
def atom (i j : ℕ) (p : Pointed) : ℕ :=
  Encodable.encode ((tuple p.2)[i]?.bind fun c ↦
    (tuple p.2)[j]?.map fun d ↦ (p.1 (c, d), decide (c = d)))

/-- The tuples satisfy the same atomic formulas. -/
def Agree (p q : Pointed) : Prop := ∀ i j, atom i j p = atom i j q

/-- The back-and-forth equivalence of rank `a`. -/
def BackForth (a : Ordinal.{0}) (p q : Pointed) : Prop :=
  Agree p q ∧ ∀ b : Iio a, friedmanNCSRel (BackForth b.1) (fun c ↦ extend c p) (fun c ↦ extend c q)
termination_by a
decreasing_by exact b.2

theorem BackForth.mono {a b : Ordinal.{0}} (hab : a ≤ b) {p q : Pointed} (h : BackForth b p q) :
    BackForth a p q := by
  rw [BackForth] at h ⊢
  exact ⟨h.1, fun c ↦ h.2 ⟨c.1, c.2.trans_le hab⟩⟩

theorem continuous_atom (i j t : ℕ) : Continuous fun R : BinaryRelationCode ↦ atom i j (R, t) := by
  unfold atom
  dsimp only
  rcases (tuple t)[i]? with _ | c
  · exact continuous_const
  · rcases (tuple t)[j]? with _ | d
    · exact continuous_const
    · exact (continuous_of_discreteTopology
        (f := fun b : Bool ↦ Encodable.encode (some (b, decide (c = d))))).comp
          (continuous_apply (c, d))

theorem measurable_atom (i j : ℕ) : Measurable (atom i j) :=
  measurable_from_prod_countable_left fun t ↦ (continuous_atom i j t).measurable

theorem measurable_extend (c : ℕ) : Measurable (extend c) :=
  measurable_fst.prodMk ((measurable_of_countable fun t ↦ code (c :: tuple t)).comp measurable_snd)

/-- The back-and-forth equivalence of countable rank is reducible to Friedman's hierarchy. -/
theorem reducible_backForth (a : Ordinal.{0}) (ha : a < ω₁) : Reducible (BackForth a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have hc : Countable (Iio a) := countable_predecessors ⟨a, ha⟩
    have hagree : Reducible Agree := Reducible.forall_nat fun i ↦ Reducible.forall_nat fun j ↦
      reducible_eq (measurable_atom i j)
    let E : Option (Iio a) → Pointed → Pointed → Prop := fun b p q ↦
      match b with
      | none => Agree p q
      | some b => friedmanNCSRel (BackForth b.1) (fun c ↦ extend c p) (fun c ↦ extend c q)
    have hE : Reducible fun p q ↦ ∀ b, E b p q := by
      refine Reducible.forall_countable fun b ↦ ?_
      rcases b with _ | b
      · exact hagree
      · exact (ih b.1 b.2 (b.2.trans ha)).jump measurable_extend
    have hEq : (fun p q ↦ ∀ b, E b p q) = BackForth a := by
      funext p q
      rw [BackForth]
      exact propext ⟨fun h ↦ ⟨h none, fun b ↦ h (some b)⟩, fun h b ↦ by
        rcases b with _ | b
        exacts [h.1, h.2 b]⟩
    rwa [hEq] at hE

/-- Isomorphic relations are back-and-forth equivalent for every rank. -/
theorem backForth_of_isomorphism {R S : BinaryRelationCode} (e : Equiv.Perm ℕ)
    (he : ∀ i j, R (i, j) = S (e i, e j)) (a : Ordinal.{0}) (l : List ℕ) :
    BackForth a (R, code l) (S, code (l.map e)) := by
  induction a using WellFoundedLT.induction generalizing l with
  | ind a ih =>
    rw [BackForth]
    refine ⟨fun i j ↦ ?_, fun b ↦ ⟨fun c ↦ ⟨e c, ?_⟩, fun d ↦ ⟨e.symm d, ?_⟩⟩⟩
    · simp only [atom, tuple_code, List.getElem?_map]
      rcases l[i]? with _ | c
      · rfl
      · rcases l[j]? with _ | d
        · rfl
        · simp [he c d]
    · simpa [extend] using ih b.1 b.2 (c :: l)
    · simpa [extend] using ih b.1 b.2 (e.symm d :: l)

/-! ## The tree of the attempts to build an isomorphism -/

/-- The first tuple of a position. -/
def leftTuple (s : List (ℕ × ℕ)) : ℕ := code (s.map Prod.fst)

/-- The second tuple of a position. -/
def rightTuple (s : List (ℕ × ℕ)) : ℕ := code (s.map Prod.snd)

/-- The finite attempts to build an isomorphism from `R` to `S` back and forth. The last pair is in
front. -/
def Attempt (R S : BinaryRelationCode) : List (ℕ × ℕ) → Prop
  | [] => True
  | m :: s => Attempt R S s ∧ Agree (R, leftTuple (m :: s)) (S, rightTuple (m :: s)) ∧
      (Even s.length → m.1 = s.length / 2) ∧ (¬ Even s.length → m.2 = s.length / 2)

theorem isClosed_attempt (s : List (ℕ × ℕ)) :
    IsClosed {p : BinaryRelationCode × BinaryRelationCode | Attempt p.1 p.2 s} := by
  induction s with
  | nil => exact isClosed_univ
  | cons m s ih =>
    have h1 : IsClosed {p : BinaryRelationCode × BinaryRelationCode |
        Agree (p.1, leftTuple (m :: s)) (p.2, rightTuple (m :: s))} := by
      simp only [Agree, ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_eq ((continuous_atom i j _).comp continuous_fst)
          ((continuous_atom i j _).comp continuous_snd)
    exact ih.inter (h1.inter isClosed_const)

/-- The initial segments of a sequence, the last term in front. -/
def initial {Y : Type*} (w : ℕ → Y) : ℕ → List Y
  | 0 => []
  | n + 1 => w n :: initial w n

@[simp] theorem length_initial {Y : Type*} (w : ℕ → Y) (n : ℕ) : (initial w n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [initial, ih]

theorem map_initial {Y Z : Type*} (f : Y → Z) (w : ℕ → Y) (n : ℕ) :
    (initial w n).map f = initial (f ∘ w) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [initial, ih]

theorem getElem?_initial {Y : Type*} (w : ℕ → Y) {n j : ℕ} (hj : j < n) :
    (initial w n)[n - 1 - j]? = some (w j) := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    rcases (Nat.lt_succ_iff_lt_or_eq.mp hj) with hj | rfl
    · have h : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
      rw [h, initial, List.getElem?_cons_succ]
      exact ih hj
    · simp [initial]

theorem initial_congr {Y : Type*} {w w' : ℕ → Y} {n : ℕ} (h : ∀ i < n, w i = w' i) :
    initial w n = initial w' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [initial, initial, h n n.lt_succ_self, ih fun i hi ↦ h i (hi.trans n.lt_succ_self)]

theorem eq_of_initial_eq {Y : Type*} {w w' : ℕ → Y} {n : ℕ} (h : initial w n = initial w' n)
    {i : ℕ} (hi : i < n) : w i = w' i := by
  have h1 := getElem?_initial w hi
  rw [h, getElem?_initial w' hi] at h1
  exact (Option.some_injective _ h1).symm

theorem exists_eq_initial {Y : Type*} [Nonempty Y] (l : List Y) : ∃ w, l = initial w l.length := by
  induction l with
  | nil => exact ⟨fun _ ↦ Classical.arbitrary Y, rfl⟩
  | cons y l ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨fun i ↦ if i < l.length then w i else y, ?_⟩
    rw [List.length_cons, initial, if_neg (lt_irrefl _)]
    refine congrArg _ (hw.trans (initial_congr fun i hi ↦ (if_pos hi).symm))

theorem attempt_initial_of_le {R S : BinaryRelationCode} {w : ℕ → ℕ × ℕ} {m n : ℕ} (hmn : m ≤ n)
    (h : Attempt R S (initial w n)) : Attempt R S (initial w m) := by
  induction n with
  | zero => rwa [Nat.le_zero.mp hmn]
  | succ n ih =>
    rcases hmn.lt_or_eq with hmn | rfl
    · exact ih (Nat.lt_succ_iff.mp hmn) h.1
    · exact h

/-- An infinite attempt gives an isomorphism. -/
theorem isomorphic_of_attempt {R S : BinaryRelationCode} {w : ℕ → ℕ × ℕ}
    (h : ∀ n, Attempt R S (initial w n)) : BinaryRelationIsomorphic R S := by
  have hrel (i j : ℕ) : R ((w i).1, (w j).1) = S ((w i).2, (w j).2) ∧
      ((w i).1 = (w j).1 ↔ (w i).2 = (w j).2) := by
    let n := max i j
    have hi : i < n + 1 := Nat.lt_succ_of_le (le_max_left i j)
    have hj : j < n + 1 := Nat.lt_succ_of_le (le_max_right i j)
    have h1 := (h (n + 1)).2.1 (n + 1 - 1 - i) (n + 1 - 1 - j)
    change atom _ _ (R, leftTuple (initial w (n + 1))) =
      atom _ _ (S, rightTuple (initial w (n + 1))) at h1
    simp only [atom, leftTuple, rightTuple, tuple_code, List.getElem?_map, getElem?_initial w hi,
      getElem?_initial w hj, Option.map_some, Option.bind_some] at h1
    have h2 := Option.some_injective _ (Encodable.encode_injective h1)
    exact ⟨congrArg Prod.fst h2, decide_eq_decide.mp (congrArg Prod.snd h2)⟩
  have heven (k : ℕ) : (w (2 * k)).1 = k := by
    have h1 := (h (2 * k + 1)).2.2.1 (by simp)
    simpa using h1
  have hodd (k : ℕ) : (w (2 * k + 1)).2 = k := by
    have h1 := (h (2 * k + 1 + 1)).2.2.2 (by simp)
    rw [h1, length_initial]
    omega
  refine ⟨⟨fun k ↦ (w (2 * k)).2, fun k ↦ (w (2 * k + 1)).1, fun k ↦ ?_, fun k ↦ ?_⟩,
    fun i j ↦ ?_⟩
  · exact ((hrel _ _).2.mpr (hodd _)).trans (heven k)
  · exact ((hrel _ _).2.mp (heven _)).trans (hodd k)
  · have h1 := (hrel (2 * i) (2 * j)).1
    rwa [heven, heven] at h1

/-! ## Boundedness -/

theorem rank_lt_omega_one {Y : Type} [Countable Y] (r : Y → Y → Prop) [IsWellFounded Y r] (y : Y) :
    IsWellFounded.rank r y < ω₁ := by
  induction y using IsWellFounded.induction r with
  | ind y ih =>
    rw [IsWellFounded.rank_eq]
    exact Ordinal.iSup_lt_omega_one fun b ↦ by
      rw [Order.succ_eq_add_one]
      exact CountableOrdinal.add_lt_omega_one (ih b.1 b.2) CountableOrdinal.one.property

section Bound

variable (g : (ℕ → ℕ) → BinaryRelationCode × BinaryRelationCode)

/-- The finite approximations to a point of Baire space together with an attempt at an isomorphism
between the two relations that belong to it. -/
def Node (z : ℕ → ℕ) (p : List (ℕ × (ℕ × ℕ))) : Prop :=
  p.map Prod.fst = initial z p.length ∧ Attempt (g z).1 (g z).2 (p.map Prod.snd)

/-- The immediate extension of nodes. -/
def Extends (q p : List (ℕ × (ℕ × ℕ))) : Prop :=
  (∃ m, q = m :: p) ∧ ∃ z, Node g z q

variable {g}

theorem wellFounded_extends (hg : Continuous g)
    (hiso : ∀ z, ¬ BinaryRelationIsomorphic (g z).1 (g z).2) : WellFounded (Extends g) := by
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨?_⟩
  rintro ⟨f, hf⟩
  choose hext z hz using hf
  choose a ha using hext
  obtain ⟨w₀, hw₀⟩ := exists_eq_initial (f 0)
  let k := (f 0).length
  let w : ℕ → ℕ × (ℕ × ℕ) := fun i ↦ if i < k then w₀ i else a (i - k)
  have hw (n : ℕ) : f n = initial w (k + n) := by
    induction n with
    | zero => exact hw₀.trans (initial_congr fun i hi ↦ (if_pos hi).symm)
    | succ n ih =>
      rw [ha n, ih, ← add_assoc, initial]
      refine congrArg (· :: _) ?_
      simp [w]
  have hnode (n : ℕ) : initial (Prod.fst ∘ w) (k + (n + 1)) = initial (z n) (k + (n + 1)) ∧
      Attempt (g (z n)).1 (g (z n)).2 (initial (Prod.snd ∘ w) (k + (n + 1))) := by
    have h := hz n
    rwa [Node, hw, map_initial, map_initial, length_initial] at h
  have hlim : Filter.Tendsto z Filter.atTop (𝓝 (Prod.fst ∘ w)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop i] with n hn
    exact eq_of_initial_eq (hnode n).1 (by omega)
  refine hiso (Prod.fst ∘ w) (isomorphic_of_attempt (w := Prod.snd ∘ w) fun m ↦ ?_)
  refine (isClosed_attempt (initial (Prod.snd ∘ w) m)).mem_of_tendsto
    ((hg.tendsto _).comp hlim) ?_
  filter_upwards [Filter.eventually_ge_atTop m] with n hn
  exact attempt_initial_of_le (by omega) (hnode n).2

/-- A node of rank `a` is not back-and-forth equivalent of rank `a + 1`. -/
theorem not_backForth_of_node [IsWellFounded _ (Extends g)] (p : List (ℕ × (ℕ × ℕ))) (z : ℕ → ℕ)
    (hp : Node g z p) : ¬ BackForth (IsWellFounded.rank (Extends g) p + 1)
      ((g z).1, leftTuple (p.map Prod.snd)) ((g z).2, rightTuple (p.map Prod.snd)) := by
  induction p using IsWellFounded.induction (Extends g) with
  | ind p ih =>
    intro h
    rw [BackForth] at h
    have h1 := h.2 ⟨_, lt_add_one (IsWellFounded.rank (Extends g) p)⟩
    have key (m : ℕ × ℕ) (hm : BackForth (IsWellFounded.rank (Extends g) p)
        (extend m.1 ((g z).1, leftTuple (p.map Prod.snd)))
        (extend m.2 ((g z).2, rightTuple (p.map Prod.snd))))
        (h1 : Even p.length → m.1 = p.length / 2) (h2 : ¬ Even p.length → m.2 = p.length / 2) :
        False := by
      have hl : extend m.1 ((g z).1, leftTuple (p.map Prod.snd)) =
          ((g z).1, leftTuple (m :: p.map Prod.snd)) := by simp [extend, leftTuple]
      have hr : extend m.2 ((g z).2, rightTuple (p.map Prod.snd)) =
          ((g z).2, rightTuple (m :: p.map Prod.snd)) := by simp [extend, rightTuple]
      rw [hl, hr] at hm
      have hagree : Agree ((g z).1, leftTuple (m :: p.map Prod.snd))
          ((g z).2, rightTuple (m :: p.map Prod.snd)) := by
        rw [BackForth] at hm
        exact hm.1
      have hq : Node g z ((z p.length, m) :: p) := by
        refine ⟨?_, hp.2, hagree, ?_, ?_⟩
        · rw [List.map_cons, hp.1, List.length_cons, initial]
        · simpa only [List.length_map] using h1
        · simpa only [List.length_map] using h2
      have hr : Extends g ((z p.length, m) :: p) p := ⟨⟨_, rfl⟩, z, hq⟩
      exact ih _ hr hq (hm.mono (Order.add_one_le_of_lt (IsWellFounded.rank_lt_of_rel hr)))
    by_cases he : Even p.length
    · obtain ⟨d, hd⟩ := h1.1 (p.length / 2)
      exact key (p.length / 2, d) hd (fun _ ↦ rfl) fun h ↦ absurd he h
    · obtain ⟨c, hc⟩ := h1.2 (p.length / 2)
      exact key (c, p.length / 2) hc (fun h ↦ absurd h he) fun _ ↦ rfl

end Bound

/-- For an analytic set of pairs of relations that are not isomorphic, one countable rank separates
all the pairs. -/
theorem exists_not_backForth {A : Set (BinaryRelationCode × BinaryRelationCode)}
    (hA : AnalyticSet A) (hiso : ∀ p ∈ A, ¬ BinaryRelationIsomorphic p.1 p.2) :
    ∃ a < ω₁, ∀ p ∈ A, ¬ BackForth a (p.1, code []) (p.2, code []) := by
  rw [AnalyticSet] at hA
  obtain rfl | ⟨g, hg, rfl⟩ := hA
  · exact ⟨0, Ordinal.omega_pos 1, fun p hp ↦ absurd hp (notMem_empty p)⟩
  · have hwf : IsWellFounded _ (Extends g) :=
      ⟨wellFounded_extends hg fun z ↦ hiso _ (mem_range_self z)⟩
    refine ⟨IsWellFounded.rank (Extends g) [] + 1, CountableOrdinal.add_lt_omega_one
      (rank_lt_omega_one _ _) CountableOrdinal.one.property, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact not_backForth_of_node [] z ⟨rfl, trivial⟩

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.FriedmanBoundedness

namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures

open Set MeasureTheory FriedmanBoundedness

universe u

/-- **Friedman's boundedness theorem** (*Borel and Baire reducibility*, Fundamenta Mathematicae 164
(2000), 61–69, Theorem 1.5): a Borel equivalence relation on a Polish space that is Borel reducible
to the isomorphism of binary relations on `ℕ` is Borel reducible to `T(α)` for some countable
ordinal `α`. -/
theorem friedmanBoundedness : FriedmanBoundednessStatement.{u} := by
  intro X _ _ _ _ E _ hBorel hBR
  obtain ⟨f, hf, h⟩ := hBR
  let A : Set (BinaryRelationCode × BinaryRelationCode) :=
    (fun p : X × X ↦ (f p.1, f p.2)) '' {p | E p.1 p.2}ᶜ
  have hA : AnalyticSet A := hBorel.compl.analyticSet_image
    ((hf.comp measurable_fst).prodMk (hf.comp measurable_snd))
  obtain ⟨a, ha, hsep⟩ := exists_not_backForth hA (by
    rintro _ ⟨p, hp, rfl⟩
    exact fun hiso ↦ hp ((h _ _).mpr hiso))
  have hEq : E = fun x y ↦ BackForth a (f x, code []) (f y, code []) := by
    funext x y
    refine propext ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
    · obtain ⟨e, he⟩ := (h x y).mp hxy
      exact backForth_of_isomorphism e he a []
    · by_contra hne
      exact hsep _ ⟨(x, y), hne, rfl⟩ hxy
  have hred := (reducible_backForth a ha).comp (g := fun x ↦ (f x, code []))
    (hf.prodMk measurable_const)
  rw [← hEq] at hred
  exact hred

end Papers.ComplexityPolishSubgroups20261115.CountableStructures

#print axioms Papers.ComplexityPolishSubgroups20261115.CountableStructures.friedmanBoundedness
