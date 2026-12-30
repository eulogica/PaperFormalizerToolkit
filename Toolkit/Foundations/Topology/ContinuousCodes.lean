module

public import Toolkit.Foundations.Topology.ProjectionKeepingStages
public import Toolkit.Foundations.Topology.SacksReading
public import Mathlib.Logic.Equiv.Finset
public import Mathlib.Logic.Denumerable

/-!
# Codes of continuous maps of the Cantor space

A function a from a countable set to ℕ codes a continuous map of the Cantor space C as follows. The
value a(n) is a number m such that the n-th bit of the image of u depends only on the first m bits
of u, and a(n, s) says whether this bit is 1 if s is the set of the places p < m with u(p) = 1. We
also allow that the n-th bit can depend only on some places p, the visible ones. Then every a codes
some map, and this map depends continuously on a (`continuous_evalCode`). Every continuous map has a
code, even continuously in parameters from a compact space (`exists_mapCode`).

Let r be a well-order of ℕ, and let I be the well-order that is obtained from it by adding a least
element ⊥. We identify the points of C^I with the points of C. The projection-keeping maps of C^I
are coded by the elements of a closed set `testCodes r` (`isClosed_testCodes`, `exists_testCode`).

In this way we can express the reading principle of `SacksReading` for functions d by means of real
numbers and natural numbers only (`CodedReading`), and relative to an arbitrary set R of reals. The
coded principle for the set of all reals implies `SacksReading` (`sacksReading_of_coded`). -/

@[expose] public section

open Set Topology

namespace Toolkit.Foundations.Topology

universe u v

/-! ### Codes of continuous maps -/

/-- The places of a code of a continuous map: a place n for the number of the bits that the n-th bit
of the image depends on, and a place (n, s) for the value of the n-th bit. -/
abbrev MapPlace : Type := ℕ ⊕ (ℕ × Finset ℕ)

open scoped Classical in
/-- [The continuous map of the Cantor space with code a](goal), where the n-th bit of the image
depends only on the bits p with V n p. -/
noncomputable def evalCode (V : ℕ → ℕ → Prop) (a : MapPlace → ℕ) (u : ℕ → Bool) : ℕ → Bool :=
  fun n ↦ decide (a (.inr (n, (Finset.range (a (.inl n))).filter fun p ↦ V n p ∧ u p = true)) ≠ 0)

theorem evalCode_congr {V : ℕ → ℕ → Prop} (a : MapPlace → ℕ) {u v : ℕ → Bool} {n : ℕ}
    (h : ∀ p, V n p → u p = v p) : evalCode V a u n = evalCode V a v n := by
  classical
  have h1 : ((Finset.range (a (.inl n))).filter fun p ↦ V n p ∧ u p = true) =
      (Finset.range (a (.inl n))).filter fun p ↦ V n p ∧ v p = true :=
    Finset.filter_congr fun p _ ↦ and_congr_right fun hp ↦ by rw [h p hp]
  simp only [evalCode, h1]

/-- [The value of the map with code a at u depends continuously on a and u](goal). -/
theorem continuous_evalCode (V : ℕ → ℕ → Prop) :
    Continuous fun x : (MapPlace → ℕ) × (ℕ → Bool) ↦ evalCode V x.1 x.2 := by
  classical
  refine continuous_pi fun n ↦ continuous_iff_continuousAt.2 fun x ↦ ?_
  let s : Finset ℕ := (Finset.range (x.1 (.inl n))).filter fun p ↦ V n p ∧ x.2 p = true
  have h1 (q : MapPlace) : ∀ᶠ y : (MapPlace → ℕ) × (ℕ → Bool) in 𝓝 x, y.1 q = x.1 q :=
    ((isOpen_discrete {x.1 q}).preimage (f := fun y : (MapPlace → ℕ) × (ℕ → Bool) ↦ y.1 q)
      ((continuous_apply q).comp continuous_fst)).mem_nhds rfl
  have h2 (p : ℕ) : ∀ᶠ y : (MapPlace → ℕ) × (ℕ → Bool) in 𝓝 x, y.2 p = x.2 p :=
    ((isOpen_discrete {x.2 p}).preimage (f := fun y : (MapPlace → ℕ) × (ℕ → Bool) ↦ y.2 p)
      ((continuous_apply p).comp continuous_snd)).mem_nhds rfl
  have h3 : ∀ᶠ y : (MapPlace → ℕ) × (ℕ → Bool) in 𝓝 x,
      ∀ p ∈ Finset.range (x.1 (.inl n)), y.2 p = x.2 p :=
    (Finset.eventually_all _).2 fun p _ ↦ h2 p
  have h4 : ∀ᶠ y : (MapPlace → ℕ) × (ℕ → Bool) in 𝓝 x,
      evalCode V y.1 y.2 n = evalCode V x.1 x.2 n := by
    filter_upwards [h1 (.inl n), h1 (.inr (n, s)), h3] with y hy hy' hy''
    have h5 : ((Finset.range (y.1 (.inl n))).filter fun p ↦ V n p ∧ y.2 p = true) = s := by
      rw [hy]
      exact Finset.filter_congr fun p hp ↦ by rw [hy'' p hp]
    simp only [evalCode, h5, hy']
    rfl
  exact (Filter.tendsto_congr' h4).2 tendsto_const_nhds

/-- Let g be [a continuous map with a parameter in a compact space](hyp:hg), such that [the n-th bit
of the image depends only on the visible bits](hyp:hV). Then [g has a code, which depends
continuously on the parameter](goal). -/
theorem exists_mapCode {X : Type*} [TopologicalSpace X] [CompactSpace X] (V : ℕ → ℕ → Prop)
    {g : X → (ℕ → Bool) → ℕ → Bool} (hg : Continuous fun x : X × (ℕ → Bool) ↦ g x.1 x.2)
    (hV : ∀ x n u v, (∀ p, V n p → u p = v p) → g x u n = g x v n) :
    ∃ a : X → MapPlace → ℕ, Continuous a ∧ ∀ x u, evalCode V (a x) u = g x u := by
  classical
  have h1 (n : ℕ) : ∃ m, ∀ k : X × (ℕ → Bool) × (ℕ → Bool), (∀ p < m, k.2.1 p = k.2.2 p) →
      g k.1 k.2.1 n = g k.1 k.2.2 n := by
    have c1 : Continuous fun k : X × (ℕ → Bool) × (ℕ → Bool) ↦ g k.1 k.2.1 n :=
      (continuous_apply n).comp
        (hg.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    have c2 : Continuous fun k : X × (ℕ → Bool) × (ℕ → Bool) ↦ g k.1 k.2.2 n :=
      (continuous_apply n).comp
        (hg.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    refine exists_forall_imp_of_compact (K := X × (ℕ → Bool) × (ℕ → Bool))
      (P := fun m k ↦ ∀ p < m, k.2.1 p = k.2.2 p) (Q := fun k ↦ g k.1 k.2.1 n = g k.1 k.2.2 n)
      (fun m ↦ ?_) ((isOpen_discrete (diagonal Bool)).preimage (c1.prodMk c2))
      (fun m k h p hp ↦ h p (hp.trans (Nat.lt_succ_self m))) fun k h ↦ ?_
    · simp only [ofPred_forall]
      exact isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦ isClosed_eq
        ((continuous_apply p).comp (continuous_fst.comp continuous_snd))
        ((continuous_apply p).comp (continuous_snd.comp continuous_snd))
    · rw [show k.2.1 = k.2.2 from funext fun p ↦ h (p + 1) p (Nat.lt_succ_self p)]
  choose m hm using h1
  let a (x : X) : MapPlace → ℕ := Sum.elim m fun y ↦
    if g x (fun p ↦ decide (p ∈ y.2)) y.1 = true then 1 else 0
  refine ⟨a, continuous_pi fun q ↦ ?_, fun x u ↦ funext fun n ↦ ?_⟩
  · rcases q with n | ⟨n, s⟩
    · exact continuous_const
    · exact (continuous_of_discreteTopology (f := fun b : Bool ↦ if b = true then 1 else 0)).comp
        ((continuous_apply n).comp (hg.comp (continuous_id.prodMk continuous_const)))
  · let w : ℕ → Bool := fun p ↦
      decide (p ∈ (Finset.range (m n)).filter fun p ↦ V n p ∧ u p = true)
    have h2 : evalCode V (a x) u n = g x w n := by
      by_cases h : g x w n = true
      · rw [h]
        simpa [evalCode, a, w] using h
      · rw [Bool.not_eq_true] at h
        rw [h]
        simpa [evalCode, a, w] using h
    let w' : ℕ → Bool := fun p ↦ if V n p then u p else w p
    have h3 : g x w n = g x w' n := hm n (x, w, w') fun p hp ↦ by
      by_cases hp' : V n p
      · simp [w, w', hp, hp']
      · simp [w, w', hp']
    rw [h2, h3]
    exact hV x n w' u fun p hp ↦ if_pos hp

/-- [A continuous map of the Cantor space](hyp:hg) such that [the n-th bit of the image depends only
on the visible bits](hyp:hV) [has a code](goal). -/
theorem exists_mapCode_of_continuous (V : ℕ → ℕ → Prop) {g : (ℕ → Bool) → ℕ → Bool}
    (hg : Continuous g) (hV : ∀ n u v, (∀ p, V n p → u p = v p) → g u n = g v n) :
    ∃ a : MapPlace → ℕ, evalCode V a = g := by
  obtain ⟨a, -, ha⟩ := exists_mapCode (X := Unit) V (g := fun _ ↦ g) (hg.comp continuous_snd)
    fun _ ↦ hV
  exact ⟨a (), funext (ha ())⟩

/-! ### Codes of projection-keeping maps -/

/-- [The bijection between the places of a point of the Cantor space and the pairs of an index and a
place](goal). The index `none` stands for the least element. -/
noncomputable def placeEquiv : ℕ ≃ Option ℕ × ℕ := (Denumerable.eqv (Option ℕ × ℕ)).symm

/-- [The order of the indices that is given by a well-order r of ℕ, with the least element
`none`](goal). -/
def indexLE (r : ℕ → ℕ → Prop) : Option ℕ → Option ℕ → Prop
  | none, _ => True
  | some _, none => False
  | some k, some l => ¬ r l k

/-- [The n-th bit of the image can depend on the p-th bit of the point, if its index is not larger
than that of n](goal). -/
def Visible (r : ℕ → ℕ → Prop) (n p : ℕ) : Prop := indexLE r (placeEquiv p).1 (placeEquiv n).1

/-- [The coordinate at the least index](goal). -/
noncomputable def rootPart (u : ℕ → Bool) : ℕ → Bool := fun k ↦ u (placeEquiv.symm (none, k))

theorem continuous_rootPart : Continuous rootPart := continuous_pi fun _ ↦ continuous_apply _

/-- [The codes of the projection-keeping maps for the order r](goal): the codes of a continuous map
and of a left inverse, where both only use the visible bits. -/
def testCodes (r : ℕ → ℕ → Prop) : Set (MapPlace ⊕ MapPlace → ℕ) :=
  {c | ∀ u, evalCode (Visible r) (c ∘ .inr) (evalCode (Visible r) (c ∘ .inl) u) = u}

/-- [The set of the codes of projection-keeping maps is closed](goal). -/
theorem isClosed_testCodes (r : ℕ → ℕ → Prop) : IsClosed (testCodes r) := by
  simp only [testCodes, ofPred_forall]
  refine isClosed_iInter fun u ↦ isClosed_eq ?_ continuous_const
  have h1 : Continuous fun c : MapPlace ⊕ MapPlace → ℕ ↦ c ∘ Sum.inl :=
    continuous_pi fun _ ↦ continuous_apply _
  have h2 : Continuous fun c : MapPlace ⊕ MapPlace → ℕ ↦ c ∘ Sum.inr :=
    continuous_pi fun _ ↦ continuous_apply _
  exact (continuous_evalCode _).comp
    (h2.prodMk ((continuous_evalCode _).comp (h1.prodMk continuous_const)))

/-- [Whether c is a code of a projection-keeping map can be checked on a dense set of reals](goal).
Hence a model of set theory with standard natural numbers has the same codes as the real world. -/
theorem mem_testCodes_iff_of_dense {R : Set (ℕ → Bool)} (hR : Dense R) {r : ℕ → ℕ → Prop}
    {c : MapPlace ⊕ MapPlace → ℕ} : c ∈ testCodes r ↔
      ∀ u ∈ R, evalCode (Visible r) (c ∘ .inr) (evalCode (Visible r) (c ∘ .inl) u) = u := by
  refine ⟨fun h u _ ↦ h u, fun h u ↦ ?_⟩
  have h1 (a : MapPlace → ℕ) : Continuous (evalCode (Visible r) a) :=
    (continuous_evalCode _).comp (continuous_const.prodMk continuous_id)
  exact congrFun (Continuous.ext_on hR ((h1 _).comp (h1 _)) continuous_id fun u hu ↦ h u hu) u

/-- For [a code c of a projection-keeping map](hyp:hc) [the images of u and v agree at the bits that
are visible from n if and only if u and v do](goal), provided that [the relation is
transitive](hyp:ht). -/
theorem evalCode_agree_iff {r : ℕ → ℕ → Prop} {c : MapPlace ⊕ MapPlace → ℕ} (hc : c ∈ testCodes r)
    (ht : ∀ n p q, Visible r n p → Visible r p q → Visible r n q) (u v : ℕ → Bool) (n : ℕ) :
    (∀ p, Visible r n p → evalCode (Visible r) (c ∘ .inl) u p = evalCode (Visible r) (c ∘ .inl) v p)
      ↔ ∀ p, Visible r n p → u p = v p := by
  constructor
  · intro h p hp
    rw [← congrFun (hc u) p, ← congrFun (hc v) p]
    exact evalCode_congr _ fun q hq ↦ h q (ht n p q hp hq)
  · intro h p hp
    exact evalCode_congr _ fun q hq ↦ h q (ht n p q hp hq)

/-- Let q be [a continuous map](hyp:hq) of the Cantor space such that [the images of u and v agree
at the bits that are visible from n if and only if u and v do](hyp:hq'). Then [q has a code as a
projection-keeping map](goal). The relation must be [reflexive](hyp:hr). -/
theorem exists_testCode {r : ℕ → ℕ → Prop} (hr : ∀ n, Visible r n n) {q : (ℕ → Bool) → ℕ → Bool}
    (hq : Continuous q) (hq' : ∀ u v n,
      (∀ p, Visible r n p → q u p = q v p) ↔ ∀ p, Visible r n p → u p = v p) :
    ∃ c ∈ testCodes r, evalCode (Visible r) (c ∘ .inl) = q := by
  classical
  obtain ⟨a, ha⟩ := exists_mapCode_of_continuous (Visible r) hq
    fun n u v h ↦ (hq' u v n).2 h n (hr n)
  -- the code of a left inverse
  have h1 (n : ℕ) : ∃ m, ∀ k : (ℕ → Bool) × (ℕ → Bool),
      (∀ p < m, Visible r n p → q k.1 p = q k.2 p) → k.1 n = k.2 n := by
    have c1 : Continuous fun k : (ℕ → Bool) × (ℕ → Bool) ↦ k.1 n :=
      (continuous_apply n).comp continuous_fst
    have c2 : Continuous fun k : (ℕ → Bool) × (ℕ → Bool) ↦ k.2 n :=
      (continuous_apply n).comp continuous_snd
    refine exists_forall_imp_of_compact (K := (ℕ → Bool) × (ℕ → Bool))
      (P := fun m k ↦ ∀ p < m, Visible r n p → q k.1 p = q k.2 p) (Q := fun k ↦ k.1 n = k.2 n)
      (fun m ↦ ?_)
      ((isOpen_discrete (diagonal Bool)).preimage (c1.prodMk c2))
      (fun m k h p hp ↦ h p (hp.trans (Nat.lt_succ_self m))) fun k h ↦ ?_
    · simp only [ofPred_forall]
      exact isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_eq
        ((continuous_apply p).comp (hq.comp continuous_fst))
        ((continuous_apply p).comp (hq.comp continuous_snd))
    · exact (hq' k.1 k.2 n).1 (fun p hp ↦ h (p + 1) p (Nat.lt_succ_self p) hp) n (hr n)
  choose m hm using h1
  let trace (n : ℕ) (w : ℕ → Bool) : Finset ℕ :=
    (Finset.range (m n)).filter fun p ↦ Visible r n p ∧ w p = true
  let b : MapPlace → ℕ := Sum.elim m fun y ↦
    if ∃ u, trace y.1 (q u) = y.2 ∧ u y.1 = true then 1 else 0
  refine ⟨Sum.elim a b, fun u ↦ ?_, ha⟩
  change evalCode (Visible r) b (evalCode (Visible r) a u) = u
  rw [ha]
  funext n
  have h2 (v : ℕ → Bool) (hv : trace n (q v) = trace n (q u)) : v n = u n := by
    refine hm n (v, u) fun p hp hp' ↦ ?_
    have h3 : p ∈ trace n (q v) ↔ p ∈ trace n (q u) := by rw [hv]
    simp only [trace, Finset.mem_filter, Finset.mem_range, hp, hp', true_and] at h3
    exact Bool.eq_iff_iff.2 h3
  have h4 : evalCode (Visible r) b (q u) n =
      decide (∃ v, trace n (q v) = trace n (q u) ∧ v n = true) := by
    have h5 : evalCode (Visible r) b (q u) n = decide (b (.inr (n, trace n (q u))) ≠ 0) := rfl
    rw [h5]
    simp only [b, Sum.elim_inr]
    split_ifs with h6 <;> simp [h6]
  rw [h4]
  cases hu : u n with
  | true => exact decide_eq_true ⟨u, rfl, hu⟩
  | false =>
    refine decide_eq_false ?_
    rintro ⟨v, hv, hv'⟩
    rw [h2 v hv, hu] at hv'
    exact absurd hv' (by simp)

/-! ### The coded reading principle -/

/-- The places of a code of a triple (r, e, f) of a relation on ℕ and two continuous maps. -/
abbrev ReadPlace : Type := (ℕ × ℕ) ⊕ (MapPlace ⊕ MapPlace)

/-- [The relation of a triple (r, e, f)](goal). -/
def readRel (a : ReadPlace → ℕ) (k l : ℕ) : Prop := a (.inl (k, l)) ≠ 0

/-- [The map e of a triple (r, e, f)](goal). -/
noncomputable def readRoot (a : ReadPlace → ℕ) : (ℕ → Bool) → ℕ → Bool :=
  evalCode (fun _ _ ↦ True) fun q ↦ a (.inr (.inl q))

/-- [The map f of a triple (r, e, f)](goal). -/
noncomputable def readValue (a : ReadPlace → ℕ) : (ℕ → Bool) → ℕ → Bool :=
  evalCode (fun _ _ ↦ True) fun q ↦ a (.inr (.inr q))

/-- [The projection-keeping map with code c for the relation of a](goal). -/
noncomputable def testMap (a : ReadPlace → ℕ) (c : MapPlace ⊕ MapPlace → ℕ) :
    (ℕ → Bool) → ℕ → Bool := evalCode (Visible (readRel a)) (c ∘ .inl)

theorem continuous_readRoot :
    Continuous fun x : (ReadPlace → ℕ) × (ℕ → Bool) ↦ readRoot x.1 x.2 :=
  (continuous_evalCode fun _ _ ↦ True).comp (g := fun x ↦ evalCode (fun _ _ ↦ True) x.1 x.2)
    (f := fun x : (ReadPlace → ℕ) × (ℕ → Bool) ↦ (fun q ↦ x.1 (.inr (.inl q)), x.2))
    ((continuous_pi fun _ ↦ (continuous_apply _).comp continuous_fst).prodMk continuous_snd)

theorem continuous_readValue :
    Continuous fun x : (ReadPlace → ℕ) × (ℕ → Bool) ↦ readValue x.1 x.2 :=
  (continuous_evalCode fun _ _ ↦ True).comp (g := fun x ↦ evalCode (fun _ _ ↦ True) x.1 x.2)
    (f := fun x : (ReadPlace → ℕ) × (ℕ → Bool) ↦ (fun q ↦ x.1 (.inr (.inr q)), x.2))
    ((continuous_pi fun _ ↦ (continuous_apply _).comp continuous_fst).prodMk continuous_snd)

open scoped Classical in
/-- [The real that codes a function a from a countable set to ℕ](goal), namely the set of the codes
of the pairs (j, a(j)). -/
noncomputable def graphReal {J : Type} [Encodable J] (a : J → ℕ) : ℕ → Bool :=
  fun n ↦ decide (∃ j, Encodable.encode (j, a j) = n)

theorem graphReal_encode {J : Type} [Encodable J] (a : J → ℕ) (j : J) (k : ℕ) :
    graphReal a (Encodable.encode (j, k)) = true ↔ a j = k := by
  simp only [graphReal, decide_eq_true_eq, Encodable.encode_inj, Prod.mk.injEq]
  exact ⟨fun ⟨j', h, h'⟩ ↦ h ▸ h', fun h ↦ ⟨j, rfl, h⟩⟩

theorem graphReal_injective {J : Type} [Encodable J] :
    Function.Injective (graphReal : (J → ℕ) → ℕ → Bool) := fun a b h ↦ funext fun j ↦
  ((graphReal_encode b j (a j)).1 (h ▸ (graphReal_encode a j (a j)).2 rfl)).symm

/-- **The coded reading principle** for a relation P of reals, relative to a set R of reals. [There
is a code a in R of a well-order r of ℕ, a continuous injection e, and a continuous map f, such
that for each code c in R of a projection-keeping map q for r there is u in R such that e(q(u)(⊥))
and f(q(u)) are related](goal). -/
def CodedReading (R : Set (ℕ → Bool)) (P : (ℕ → Bool) → (ℕ → Bool) → Prop) : Prop :=
  ∃ a : ReadPlace → ℕ, graphReal a ∈ R ∧ IsWellOrder ℕ (readRel a) ∧
    Function.Injective (readRoot a) ∧ ∀ c ∈ testCodes (readRel a), graphReal c ∈ R →
      ∃ u ∈ R, P (readRoot a (rootPart (testMap a c u))) (readValue a (testMap a c u))

/-- [The set ℕ with an order](goal) that is given by a relation r. -/
def OrderedNat (_ : ℕ → ℕ → Prop) : Type := ℕ

open scoped Classical in
noncomputable instance (r : ℕ → ℕ → Prop) [h : IsWellOrder ℕ r] : LinearOrder (OrderedNat r) :=
  @linearOrderOfSTO ℕ r inferInstance (Classical.decRel _)

instance (r : ℕ → ℕ → Prop) [h : IsWellOrder ℕ r] : WellFoundedLT (OrderedNat r) :=
  ⟨h.toIsWellFounded.wf⟩

instance (r : ℕ → ℕ → Prop) : Countable (OrderedNat r) := inferInstanceAs (Countable ℕ)

/-- [The order of the indices agrees with the order of ℕ with a least element](goal). -/
theorem indexLE_iff (r : ℕ → ℕ → Prop) [IsWellOrder ℕ r] (i j : WithBot (OrderedNat r)) :
    indexLE r i j ↔ i ≤ j := by
  induction i using WithBot.recBotCoe with
  | bot => exact iff_of_true trivial bot_le
  | coe k =>
    induction j using WithBot.recBotCoe with
    | bot => exact iff_of_false (fun h ↦ h) (WithBot.not_coe_le_bot k)
    | coe l => exact (not_lt (a := l) (b := k)).trans WithBot.coe_le_coe.symm

/-- [If the coded reading principle holds for each function of the reals, and for the set of all
reals](hyp:h), [then the reading principle holds](goal). -/
theorem sacksReading_of_coded
    (h : ∀ d : (ℕ → Bool) → ℕ → Bool, CodedReading univ fun x y ↦ d x = y) : SacksReading := by
  classical
  intro d
  obtain ⟨a, -, hr, he, hac⟩ := h d
  let r := readRel a
  have : IsWellOrder ℕ r := hr
  let I : Type := OrderedNat r
  let ι : Option ℕ → WithBot I := fun i ↦ i
  have hle (i j : Option ℕ) : indexLE r i j ↔ ι i ≤ ι j := indexLE_iff r _ _
  -- the identification of the points
  let pull (x : CantorPower (WithBot I)) : ℕ → Bool :=
    fun n ↦ x (ι (placeEquiv n).1) (placeEquiv n).2
  let push (u : ℕ → Bool) : CantorPower (WithBot I) := fun i k ↦ u (placeEquiv.symm (i, k))
  have hpull : Continuous pull :=
    continuous_pi fun n ↦ (continuous_apply _).comp (continuous_apply _)
  have hpush : Continuous push := continuous_pi fun i ↦ continuous_pi fun k ↦ continuous_apply _
  have hpp (u : ℕ → Bool) : pull (push u) = u := funext fun n ↦ by
    exact congrArg u (placeEquiv.symm_apply_apply n)
  have hpp' (x : CantorPower (WithBot I)) : push (pull x) = x := funext fun i ↦ funext fun k ↦ by
    change x (ι (placeEquiv (placeEquiv.symm (i, k))).1) (placeEquiv (placeEquiv.symm (i, k))).2 = _
    rw [placeEquiv.apply_symm_apply]
  have hagree (x y : CantorPower (WithBot I)) (n : ℕ) :
      (∀ p, Visible r n p → pull x p = pull y p) ↔ ∀ j ≤ ι (placeEquiv n).1, x j = y j := by
    constructor
    · intro h j hj
      funext k
      have h1 := h (placeEquiv.symm (j, k)) (by
        rw [Visible, placeEquiv.apply_symm_apply]
        exact (hle _ _).2 hj)
      change x (ι (placeEquiv (placeEquiv.symm (j, k))).1) (placeEquiv (placeEquiv.symm (j, k))).2 =
        y (ι (placeEquiv (placeEquiv.symm (j, k))).1) (placeEquiv (placeEquiv.symm (j, k))).2 at h1
      rwa [placeEquiv.apply_symm_apply] at h1
    · intro h p hp
      exact congrFun (h _ ((hle _ _).1 hp)) _
  refine ⟨I, inferInstance, inferInstance, inferInstance, readRoot a, readValue a ∘ pull, ?_, he,
    ?_, fun q ↦ ?_⟩
  · exact continuous_readRoot.comp (continuous_const.prodMk continuous_id)
  · exact continuous_readValue.comp (continuous_const.prodMk hpull)
  · obtain ⟨c, hc, hcq⟩ := exists_testCode (r := r) (fun n ↦ (hle _ _).2 le_rfl)
      (q := pull ∘ q ∘ push) (hpull.comp (q.continuous.comp hpush)) fun u v n ↦ by
        rw [← hpp u, ← hpp v]
        simp only [Function.comp_apply, hpp' (push u), hpp' (push v), hagree]
        exact q.agree_iff _ _ _
    obtain ⟨u, -, hu⟩ := hac c hc (mem_univ _)
    have h1 : testMap a c u = pull (q (push u)) := congrFun hcq u
    refine ⟨push u, ?_⟩
    rw [h1] at hu
    have h2 : rootPart (pull (q (push u))) = q (push u) ⊥ := funext fun k ↦ by
      change q (push u) (ι (placeEquiv (placeEquiv.symm (none, k))).1)
        (placeEquiv (placeEquiv.symm (none, k))).2 = _
      rw [placeEquiv.apply_symm_apply]
      rfl
    rw [h2] at hu
    exact hu

end Toolkit.Foundations.Topology
