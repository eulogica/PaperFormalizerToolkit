module

public import Toolkit.Foundations.SetTheory.ClosedStage
public import Toolkit.Foundations.Topology.ContinuousCodes

/-!
# The reading stage of the iterated Sacks forcing

Let κ be the successor cardinal of 𝔠, and consider the monoid of the projection-keeping maps of C^κ
with countable support. Under the order p ∘ q ≤ p it is the countable-support iteration of Sacks
forcing of length κ. A continuous map h from C^κ to C and a condition p give a name of a real,
namely the value of h at the preimage under p of the generic point.

Let T(p, h, k) be a relation between conditions and names of reals, for instance that p forces that
the pair of h and k belongs to a given name of a function. We assume that T passes to stronger
conditions, and that below a condition p₀ each h has some k. The main theorem
(`exists_reading_stage`) finds a condition p₀ ∘ ψ₀ and names of a well-order r of ℕ, of a continuous
injection e, and of a continuous map f, for which the reading principle for T is forced. This is the
combinatorial part of the proof that the reading principle holds in the iterated Sacks model. The
theorem itself is a statement on continuous maps; it doesn't refer to forcing.

The proof uses a stage δ of the iteration that is closed under counterexamples, and the name of the
real with index δ. -/

@[expose] public section

open Set Topology Cardinal Toolkit.Foundations.SetTheory

namespace Toolkit.Foundations.Topology

universe u

/-- [A set of functions from a countable type to a type with at most 𝔠 elements](hyp:hT) [has at
most 𝔠 elements](goal). -/
theorem mk_fun_le_continuum {S T : Type} [Countable S] (hT : #T ≤ 𝔠) : #(S → T) ≤ 𝔠 := by
  rw [mk_arrow, lift_id, lift_id]
  calc #T ^ #S ≤ 𝔠 ^ #S := power_le_power_right hT
    _ ≤ 𝔠 ^ ℵ₀ := power_le_power_left continuum_ne_zero (mk_le_aleph0)
    _ = 𝔠 := continuum_power_aleph0

theorem mk_nat_fun_le_continuum {J : Type} [Countable J] : #(J → ℕ) ≤ 𝔠 :=
  mk_fun_le_continuum (mk_nat.trans_le aleph0_le_continuum)

namespace ProjectionKeeping

variable {κ : Type} [LinearOrder κ]

/-- [A map with support A](hyp:hp) [has a part below δ with support in the elements of A below
δ](goal). -/
theorem SupportedOn.below_inter {p : ProjectionKeeping κ} {A : Set κ} (hp : p.SupportedOn A)
    (δ : κ) : (p.below δ).SupportedOn (A ∩ Iio δ) := by
  classical
  refine ⟨fun u i hi ↦ ?_, fun u v h i hi ↦ ?_⟩
  · rcases lt_or_ge i δ with h | h
    · exact (hp.below δ).eq_of_notMem u i fun h' ↦ hi ⟨h', h⟩
    · exact below_apply_of_le p h u
  · let w : CantorPower κ := fun j ↦ if j < δ then v j else u j
    rw [below_apply_of_lt p hi.2, below_apply_of_lt p hi.2]
    have h1 : p v i = p w i :=
      (p.agree_below_iff δ v w).2 (fun j hj ↦ (if_pos hj).symm) i hi.2
    rw [h1]
    refine hp.congr u w (fun j hj ↦ ?_) i hi.1
    by_cases hj' : j < δ
    · exact (h j ⟨hj, hj'⟩).trans (if_pos hj').symm
    · exact (if_neg hj').symm

end ProjectionKeeping

/-- The data of a reading stage: a map ψ₀, a well-order r of ℕ, and a continuous map a with values
in the codes. -/
structure StageData (κ : Type) [LinearOrder κ] where
  /-- The condition. -/
  cond : ProjectionKeeping κ
  /-- The relation on ℕ. -/
  rel : ℕ → ℕ → Prop
  /-- The name of a code of (r, e, f). -/
  code : CantorPower κ → ReadPlace → ℕ
  /-- The name is continuous. -/
  continuous_code : Continuous code

/-- [The data depend only on the coordinates in A](goal). -/
def StageData.SupportedOn {κ : Type} [LinearOrder κ] (d : StageData κ) (A : Set κ) : Prop :=
  d.cond.SupportedOn A ∧ DependsOnly d.code A

/-- For [a countable set A](hyp:hA) [there are at most 𝔠 data with support A](goal). -/
theorem mk_stageData_le {κ : Type} [LinearOrder κ] {A : Set κ} (hA : A.Countable) :
    #{d : StageData κ // d.SupportedOn A} ≤ 𝔠 := by
  have : Countable A := hA
  let G : {d : StageData κ // d.SupportedOn A} → (Finset (A × ℕ) → A → ℕ → Bool) ×
      (ℕ → ℕ → Prop) × (Finset (A × ℕ) → ReadPlace → ℕ) := fun d ↦
    (fun s i ↦ d.1.cond (finitePoint s) i, d.1.rel, fun s ↦ d.1.code (finitePoint s))
  have hG : Function.Injective G := by
    rintro ⟨⟨p, r, a, ha⟩, hp, haA⟩ ⟨⟨p', r', a', ha'⟩, hp', haA'⟩ h
    simp only [G, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have h4 : a = a' := eq_of_eq_finitePoint ha ha' haA haA' fun s ↦ congrFun h3 s
    have h5 : p = p' := by
      ext1 u
      funext i
      by_cases hi : i ∈ A
      · have h6 : (fun u ↦ p u i) = fun u ↦ p' u i :=
          eq_of_eq_finitePoint ((continuous_apply i).comp p.continuous)
            ((continuous_apply i).comp p'.continuous) (fun u v h ↦ hp.congr u v h i hi)
            (fun u v h ↦ hp'.congr u v h i hi) fun s ↦ congrFun (congrFun h1 s) ⟨i, hi⟩
        exact congrFun h6 u
      · exact (hp.eq_of_notMem u i hi).trans (hp'.eq_of_notMem u i hi).symm
    subst h2 h4 h5
    rfl
  refine (mk_le_of_injective hG).trans ?_
  have hC : #(ℕ → Bool) ≤ 𝔠 := by simp
  have hP : #(ℕ → Prop) ≤ 𝔠 := by simp
  rw [mk_prod, mk_prod, lift_id, lift_id, lift_id, lift_id]
  exact mul_le_of_le aleph0_le_continuum (mk_fun_le_continuum (mk_fun_le_continuum hC))
    (mul_le_of_le aleph0_le_continuum (mk_fun_le_continuum hP)
      (mk_fun_le_continuum mk_nat_fun_le_continuum))

/-- [An infinite sequence of distinct elements above δ that contains all elements above δ of a given
countable set](goal). -/
theorem exists_enum_above {κ : Type} [LinearOrder κ] (hκ : 𝔠 < #κ) (hI : ∀ a : κ, #(Iic a) ≤ 𝔠)
    (δ : κ) {A : Set κ} (hA : A.Countable) :
    ∃ β : ℕ → κ, Function.Injective β ∧ (∀ n, δ < β n) ∧ ∀ i ∈ A, δ < i → i ∈ range β := by
  have hup (a : κ) : ∃ b, a < b := by
    obtain ⟨b, hb⟩ := exists_forall_lt_of_mk_le aleph0_le_continuum hκ hI (S := {a})
      (by simpa using one_le_aleph0.trans aleph0_le_continuum)
    exact ⟨b, hb a rfl⟩
  choose nx hnx using hup
  let s : ℕ → κ := fun n ↦ nx^[n + 1] δ
  have hs : StrictMono s := strictMono_nat_of_lt_succ fun n ↦ by
    change nx^[n + 1] δ < nx^[n + 1 + 1] δ
    rw [Function.iterate_succ_apply' nx (n + 1)]
    exact hnx _
  have hs' (n : ℕ) : δ < s n := (hnx δ).trans_le (hs.monotone (Nat.zero_le n))
  let B : Set κ := range s ∪ A ∩ Ioi δ
  have hB : B.Countable := (countable_range s).union (hA.mono inter_subset_left)
  have hB' : B.Infinite := (infinite_range_of_injective hs.injective).mono subset_union_left
  have : Countable B := hB
  have : Infinite B := hB'.to_subtype
  obtain ⟨E⟩ := nonempty_equiv_of_countable (α := ℕ) (β := B)
  refine ⟨fun n ↦ E n, Subtype.val_injective.comp E.injective, fun n ↦ ?_, fun i hi hi' ↦ ?_⟩
  · rcases (E n).2 with ⟨m, hm⟩ | h
    · exact (hs' m).trans_eq hm
    · exact h.2
  · exact ⟨E.symm ⟨i, .inr ⟨hi, hi'⟩⟩, by simp⟩

/-! ### The step at a stage δ -/

section Step

variable {κ : Type} [LinearOrder κ]

/-- [The indices from δ on that are given by a sequence β](goal), where the least index gives δ. -/
def stageIndex (δ : κ) (β : ℕ → κ) : Option ℕ → κ
  | none => δ
  | some k => β k

/-- [The point of C that is given by the coordinates of x at the indices](goal). -/
noncomputable def pullPoint (b : Option ℕ → κ) (x : CantorPower κ) : ℕ → Bool :=
  fun n ↦ x (b (placeEquiv n).1) (placeEquiv n).2

omit [LinearOrder κ] in
theorem pullPoint_symm (b : Option ℕ → κ) (x : CantorPower κ) (j : Option ℕ) (k : ℕ) :
    pullPoint b x (placeEquiv.symm (j, k)) = x (b j) k := by
  simp only [pullPoint, Equiv.apply_symm_apply]

omit [LinearOrder κ] in
theorem continuous_pullPoint (b : Option ℕ → κ) : Continuous (pullPoint b) :=
  continuous_pi fun _ ↦ (continuous_apply _).comp (continuous_apply _)

open scoped Classical in
/-- [The point of C^κ that agrees with x below δ, and has the coordinates given by v at the
indices](goal). -/
noncomputable def pushPoint (δ : κ) (b : Option ℕ → κ) (x : CantorPower κ) (v : ℕ → Bool) :
    CantorPower κ := fun i ↦
  if i < δ then x i else if h : ∃ j, b j = i then fun k ↦ v (placeEquiv.symm (h.choose, k))
    else fun _ ↦ false

theorem pushPoint_of_lt {δ i : κ} (b : Option ℕ → κ) (x : CantorPower κ) (v : ℕ → Bool)
    (h : i < δ) : pushPoint δ b x v i = x i := if_pos h

theorem pushPoint_index {δ : κ} {b : Option ℕ → κ} (hb : Function.Injective b) {j : Option ℕ}
    (hj : δ ≤ b j) (x : CantorPower κ) (v : ℕ → Bool) (k : ℕ) :
    pushPoint δ b x v (b j) k = v (placeEquiv.symm (j, k)) := by
  have h : ∃ l, b l = b j := ⟨j, rfl⟩
  simp only [pushPoint, hj.not_gt, if_false, dif_pos h, hb h.choose_spec]

theorem continuous_pushPoint (δ : κ) (b : Option ℕ → κ) :
    Continuous fun x : CantorPower κ × (ℕ → Bool) ↦ pushPoint δ b x.1 x.2 := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i < δ
  · simp only [pushPoint, hi, if_true]
    exact (continuous_apply i).comp continuous_fst
  · by_cases h : ∃ j, b j = i
    · simp only [pushPoint, hi, if_false, dif_pos h]
      exact continuous_pi fun k ↦ (continuous_apply _).comp continuous_snd
    · simp only [pushPoint, hi, if_false, dif_neg h]
      exact continuous_const

theorem pushPoint_congr {δ : κ} (b : Option ℕ → κ) {x y : CantorPower κ} (v : ℕ → Bool)
    (h : ∀ i < δ, x i = y i) : pushPoint δ b x v = pushPoint δ b y v := by
  funext i
  by_cases hi : i < δ
  · rw [pushPoint_of_lt b x v hi, pushPoint_of_lt b y v hi, h i hi]
  · simp only [pushPoint, hi, if_false]

/-- Let ψ be [a map with support below δ](hyp:hψ), and let c be [a continuous family](hyp:hc) of
[codes of projection-keeping maps](hyp:hc') that [depends only on the coordinates below
δ](hyp:hcδ). The indices b are [in the order that is given by r](hyp:hb) and [not below
δ](hyp:hbδ). [Then there is a projection-keeping map θ that agrees with ψ below δ and is given by
the maps with code c at the indices. The map θ has a countable support](goal) if [ψ
has](hyp:hψC). -/
theorem exists_stage_map {δ : κ} {b : Option ℕ → κ} {r : ℕ → ℕ → Prop}
    (hb : ∀ i j, indexLE r i j ↔ b i ≤ b j) (hbδ : ∀ j, δ ≤ b j) {ψ : ProjectionKeeping κ}
    (hψC : ψ.CountablySupported) (hψ : ψ.SupportedOn (Iio δ))
    {c : CantorPower κ → MapPlace ⊕ MapPlace → ℕ} (hc : Continuous c)
    (hc' : ∀ x, c x ∈ testCodes r) (hcδ : DependsOnly c (Iio δ)) (hbi : Function.Injective b) :
    ∃ θ : ProjectionKeeping κ, θ.CountablySupported ∧ (∀ x, ∀ i < δ, θ x i = ψ x i) ∧
      ∀ x j k, θ x (b j) k =
        evalCode (Visible r) (c x ∘ .inl) (pullPoint b x) (placeEquiv.symm (j, k)) := by
  classical
  let W (x : CantorPower κ) : ℕ → Bool := evalCode (Visible r) (c x ∘ .inl) (pullPoint b x)
  have hW : Continuous W := (continuous_evalCode (Visible r)).comp
    (f := fun x ↦ (c x ∘ Sum.inl, pullPoint b x))
    ((continuous_pi fun q ↦ (continuous_apply (Sum.inl q)).comp hc).prodMk (continuous_pullPoint b))
  let t (x : CantorPower κ) : CantorPower κ := fun i ↦
    if i ∈ range b then pushPoint δ b x (W x) i else ψ x i
  have ht_lt (x : CantorPower κ) {i : κ} (hi : i < δ) : t x i = ψ x i :=
    if_neg fun ⟨j, hj⟩ ↦ (hbδ j).not_gt (hj ▸ hi)
  have ht_b (x : CantorPower κ) (j : Option ℕ) (k : ℕ) :
      t x (b j) k = W x (placeEquiv.symm (j, k)) := by
    have h : t x (b j) = pushPoint δ b x (W x) (b j) := if_pos ⟨j, rfl⟩
    rw [h, pushPoint_index hbi (hbδ j)]
  have ht_ge (x : CantorPower κ) {i : κ} (hi : δ ≤ i) (hi' : i ∉ range b) : t x i = x i :=
    (if_neg hi').trans (hψ.eq_of_notMem x i hi.not_gt)
  have ht_cont : Continuous t := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i ∈ range b
    · simp only [t, hi, if_true]
      exact (continuous_apply i).comp ((continuous_pushPoint δ b).comp (continuous_id.prodMk hW))
    · simp only [t, hi, if_false]
      exact (continuous_apply i).comp ψ.continuous
  have hlow (x y : CantorPower κ) : (∀ i < δ, t x i = t y i) ↔ ∀ i < δ, x i = y i := by
    rw [← ψ.agree_below_iff δ x y]
    exact forall₂_congr fun i hi ↦ by rw [ht_lt x hi, ht_lt y hi]
  have htr : ∀ n p q, Visible r n p → Visible r p q → Visible r n q := fun n p q h h' ↦
    (hb _ _).2 (((hb _ _).1 h').trans ((hb _ _).1 h))
  -- the coordinates at the indices
  have hidx (x y : CantorPower κ) (h : ∀ i < δ, x i = y i) (l : Option ℕ) :
      (∀ j, b j ≤ b l → t x (b j) = t y (b j)) ↔ ∀ j, b j ≤ b l → x (b j) = y (b j) := by
    have hcxy : c x = c y := hcδ x y h
    have h1 := evalCode_agree_iff (hc' x) htr (pullPoint b x) (pullPoint b y)
      (placeEquiv.symm (l, 0))
    have h2 (p : ℕ) : Visible r (placeEquiv.symm (l, 0)) p ↔ b (placeEquiv p).1 ≤ b l := by
      rw [Visible, Equiv.apply_symm_apply]
      exact hb _ _
    have h3 (w w' : ℕ → Bool) : (∀ p, Visible r (placeEquiv.symm (l, 0)) p → w p = w' p) ↔
        ∀ j, b j ≤ b l → ∀ k, w (placeEquiv.symm (j, k)) = w' (placeEquiv.symm (j, k)) := by
      constructor
      · intro h j hj k
        exact h _ ((h2 _).2 (by rwa [Equiv.apply_symm_apply]))
      · intro h p hp
        have h4 := h (placeEquiv p).1 ((h2 p).1 hp) (placeEquiv p).2
        simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using h4
    rw [h3, h3] at h1
    refine Iff.trans (forall₂_congr fun j _ ↦ ?_) (h1.trans (forall₂_congr fun j _ ↦ ?_))
    · rw [funext_iff]
      refine forall_congr' fun k ↦ ?_
      rw [ht_b, ht_b]
      simp only [W, hcxy]
    · rw [funext_iff]
      exact forall_congr' fun k ↦ by rw [pullPoint_symm, pullPoint_symm]
  have ht_agree (i : κ) (x y : CantorPower κ) :
      (∀ j ≤ i, t x j = t y j) ↔ ∀ j ≤ i, x j = y j := by
    rcases lt_or_ge i δ with hi | hi
    · rw [← ψ.agree_iff i x y]
      exact forall₂_congr fun j hj ↦ by
        rw [ht_lt x (hj.trans_lt hi), ht_lt y (hj.trans_lt hi)]
    · constructor
      · intro h
        have h1 := (hlow x y).1 fun j hj ↦ h j (hj.le.trans hi)
        intro j hj
        rcases lt_or_ge j δ with hj' | hj'
        · exact h1 j hj'
        · by_cases hjb : j ∈ range b
          · obtain ⟨l, rfl⟩ := hjb
            exact (hidx x y h1 l).1 (fun j' hj'' ↦ h _ (hj''.trans hj)) l le_rfl
          · rw [← ht_ge x hj' hjb, ← ht_ge y hj' hjb, h j hj]
      · intro h
        have h1 : ∀ j < δ, x j = y j := fun j hj ↦ h j (hj.le.trans hi)
        intro j hj
        rcases lt_or_ge j δ with hj' | hj'
        · exact (hlow x y).2 h1 j hj'
        · by_cases hjb : j ∈ range b
          · obtain ⟨l, rfl⟩ := hjb
            exact (hidx x y h1 l).2 (fun j' hj'' ↦ h _ (hj''.trans hj)) l le_rfl
          · rw [ht_ge x hj' hjb, ht_ge y hj' hjb, h j hj]
  obtain ⟨B, hB, hψB⟩ := hψC
  obtain ⟨B', hB', hcB⟩ := exists_countable_support hc
  refine ⟨⟨t, ht_cont, ht_agree⟩, ⟨B ∪ B' ∪ range b, (hB.union hB').union (countable_range b),
    fun x i hi ↦ ?_, fun x y h i hi ↦ ?_⟩, fun x i hi ↦ ht_lt x hi, ht_b⟩
  · have h1 : i ∉ range b := fun h ↦ hi (.inr h)
    exact (if_neg h1).trans (hψB.eq_of_notMem x i fun h ↦ hi (.inl (.inl h)))
  · by_cases hib : i ∈ range b
    · obtain ⟨j, rfl⟩ := hib
      funext k
      have h1 : c x = c y := hcB x y fun i hi ↦ h i (.inl (.inr hi))
      have h2 : pullPoint b x = pullPoint b y := funext fun n ↦ by
        simp only [pullPoint, h _ (.inr ⟨_, rfl⟩)]
      change t x (b j) k = t y (b j) k
      rw [ht_b, ht_b]
      simp only [W, h1, h2]
    · refine (if_neg hib).trans (Eq.trans ?_ (if_neg hib).symm)
      exact (hψB.mono (subset_union_left.trans subset_union_left)).congr x y h i hi

end Step

/-- **The reading stage**: let κ be a well-order with [more than 𝔠 elements](hyp:hκ) in which [each
element has at most 𝔠 predecessors](hyp:hI). Let T be a relation between projection-keeping maps
with countable support and pairs of names of reals. Suppose that [T passes to
compositions](hyp:hT), and that [below p₀ each name h is related to some name k](hyp:hT'). [Then
there are ψ₀ and a name a of a code of a well-order r of ℕ, a continuous injection e and a
continuous map f with the following property. For each map ψ and each name c of a code of a
projection-keeping map q for r there are a map χ and a name u of a real such that T holds below p₀ ∘
ψ₀ ∘ ψ ∘ χ for the names of e(q(u)(⊥)) and f(q(u))](goal). -/
theorem exists_reading_stage {κ : Type} [LinearOrder κ] [WellFoundedLT κ] (hκ : 𝔠 < #κ)
    (hI : ∀ a : κ, #(Iic a) ≤ 𝔠)
    {T : ProjectionKeeping κ → (CantorPower κ → ℕ → Bool) → (CantorPower κ → ℕ → Bool) → Prop}
    {p₀ : ProjectionKeeping κ}
    (hT : ∀ (p q : ProjectionKeeping κ) (h k : CantorPower κ → ℕ → Bool), q.CountablySupported →
      Continuous h → Continuous k → T p h k → T (p.comp q) (h ∘ q) (k ∘ q))
    (hT' : ∀ h : CantorPower κ → ℕ → Bool, Continuous h → ∃ q : ProjectionKeeping κ,
      q.CountablySupported ∧ ∃ k, Continuous k ∧ T (p₀.comp q) (h ∘ q) k) :
    ∃ ψ₀ : ProjectionKeeping κ, ψ₀.CountablySupported ∧ ∃ (r : ℕ → ℕ → Prop)
      (a : CantorPower κ → ReadPlace → ℕ), IsWellOrder ℕ r ∧ Continuous a ∧
      (∀ x, readRel (a x) = r) ∧ (∀ x, Function.Injective (readRoot (a x))) ∧
      ∀ ψ : ProjectionKeeping κ, ψ.CountablySupported →
        ∀ c : CantorPower κ → MapPlace ⊕ MapPlace → ℕ, Continuous c → (∀ x, c x ∈ testCodes r) →
          ∃ χ : ProjectionKeeping κ, χ.CountablySupported ∧
            ∃ u : CantorPower κ → ℕ → Bool, Continuous u ∧ T (((p₀.comp ψ₀).comp ψ).comp χ)
              (fun x ↦ readRoot (a (ψ (χ x))) (rootPart (testMap (a (ψ (χ x))) (c (χ x)) (u x))))
              (fun x ↦ readValue (a (ψ (χ x))) (testMap (a (ψ (χ x))) (c (χ x)) (u x))) := by
  classical
  by_contra! hcon
  -- a counterexample for each admissible datum
  let Adm (d : StageData κ) : Prop := d.cond.CountablySupported ∧ IsWellOrder ℕ d.rel ∧
    (∀ x, readRel (d.code x) = d.rel) ∧ ∀ x, Function.Injective (readRoot (d.code x))
  have hbad (d : StageData κ) : ∃ (ψ : ProjectionKeeping κ)
      (c : CantorPower κ → MapPlace ⊕ MapPlace → ℕ), ψ.CountablySupported ∧ Continuous c ∧
      (Adm d → (∀ x, c x ∈ testCodes d.rel) ∧ ∀ χ : ProjectionKeeping κ, χ.CountablySupported →
        ∀ u : CantorPower κ → ℕ → Bool, Continuous u → ¬ T (((p₀.comp d.cond).comp ψ).comp χ)
          (fun x ↦ readRoot (d.code (ψ (χ x)))
            (rootPart (testMap (d.code (ψ (χ x))) (c (χ x)) (u x))))
          (fun x ↦ readValue (d.code (ψ (χ x))) (testMap (d.code (ψ (χ x))) (c (χ x)) (u x)))) := by
    by_cases hd : Adm d
    · obtain ⟨ψ, hψ, c, hc, hc', h⟩ := hcon d.cond hd.1 d.rel d.code hd.2.1 d.continuous_code
        hd.2.2.1 hd.2.2.2
      exact ⟨ψ, c, hψ, hc, fun _ ↦ ⟨hc', h⟩⟩
    · exact ⟨.id κ, fun _ _ ↦ 0, .id, continuous_const, fun h ↦ absurd h hd⟩
  choose bψ bc hbψ hbc hbT using hbad
  have hsup (d : StageData κ) : ∃ B : Set κ, B.Countable ∧ (bψ d).SupportedOn B ∧
      DependsOnly (bc d) B := by
    obtain ⟨B, hB, h⟩ := hbψ d
    obtain ⟨B', hB', h'⟩ := exists_countable_support (hbc d)
    exact ⟨B ∪ B', hB.union hB', h.mono subset_union_left, h'.mono subset_union_right⟩
  choose B hB hBψ hBc using hsup
  -- a stage that is closed under the choice of the counterexamples
  have hF (A : Set κ) :
      ∃ b, A.Countable → ∀ d : StageData κ, d.SupportedOn A → ∀ i ∈ B d, i < b := by
    by_cases hA : A.Countable
    · obtain ⟨b, hb⟩ := exists_forall_lt_of_mk_le aleph0_le_continuum hκ hI
        (S := ⋃ d : {d : StageData κ // d.SupportedOn A}, B d.1) (by
          refine (mk_iUnion_le _).trans ((mul_le_mul' (mk_stageData_le hA)
            (ciSup_le' fun d ↦ ?_)).trans_eq (mul_eq_self aleph0_le_continuum))
          exact (le_aleph0_iff_set_countable.2 (hB d.1)).trans aleph0_le_continuum)
      exact ⟨b, fun _ d hd i hi ↦ hb i (mem_iUnion.2 ⟨⟨d, hd⟩, hi⟩)⟩
    · obtain ⟨b, -⟩ := exists_forall_lt_of_mk_le aleph0_le_continuum hκ hI (S := ∅) (by simp)
      exact ⟨b, fun h ↦ absurd h hA⟩
  choose F hF using hF
  obtain ⟨δ, -, hδ⟩ := exists_closed_stage hκ hI F (F ∅)
  -- the name of the real with index δ
  obtain ⟨p, hp, k, hk, hTp⟩ := hT' (fun x ↦ x δ) (continuous_apply δ)
  obtain ⟨A₀, hA₀, hpA₀⟩ := hp
  obtain ⟨A₁, hA₁, hkA₁⟩ := exists_countable_support hk
  let A : Set κ := insert δ (A₀ ∪ A₁)
  have hA : A.Countable := (hA₀.union hA₁).insert δ
  have hpA : p.SupportedOn A := hpA₀.mono (subset_union_left.trans (subset_insert _ _))
  have hkA : DependsOnly k A := hkA₁.mono (subset_union_right.trans (subset_insert _ _))
  obtain ⟨β, hβ, hβδ, hβA⟩ := exists_enum_above hκ hI δ hA
  let b : Option ℕ → κ := stageIndex δ β
  have hbi : Function.Injective b := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd h (hβδ j).ne
    · exact absurd h (hβδ i).ne'
    · exact congrArg some (hβ h)
  have hbδ (j : Option ℕ) : δ ≤ b j := by
    rcases j with _ | j
    · exact le_rfl
    · exact (hβδ j).le
  have hbA (i : κ) (hi : i ∈ A) (hi' : δ ≤ i) : ∃ j, b j = i := by
    rcases hi'.eq_or_lt with rfl | hi'
    · exact ⟨none, rfl⟩
    · obtain ⟨n, hn⟩ := hβA i hi hi'
      exact ⟨some n, hn⟩
  let r : ℕ → ℕ → Prop := fun k l ↦ β k < β l
  have hr : IsWellOrder ℕ r :=
    (RelEmbedding.preimage ⟨β, hβ⟩ ((· < ·) : κ → κ → Prop)).isWellOrder
  have hb (i j : Option ℕ) : indexLE r i j ↔ b i ≤ b j := by
    rcases i with _ | i
    · exact iff_of_true trivial (hbδ j)
    · rcases j with _ | j
      · exact iff_of_false (fun h ↦ h) (hβδ i).not_ge
      · exact not_lt
  -- the names of the injection and of the value
  let cut (x : CantorPower κ) : CantorPower κ := fun i ↦
    if i ∈ A ∩ Iio δ then x i else fun _ ↦ false
  have hcut : Continuous cut := continuous_pi fun i ↦ by
    by_cases hi : i ∈ A ∩ Iio δ
    · simp only [cut, hi, if_true]
      exact continuous_apply i
    · simp only [cut, hi, if_false]
      exact continuous_const
  let rt (z : ℕ → Bool) : ℕ → Bool := fun n ↦
    if (placeEquiv n).1 = none then z (placeEquiv n).2 else false
  have hrt : Continuous rt := continuous_pi fun n ↦ by
    by_cases hn : (placeEquiv n).1 = none
    · simp only [rt, hn, if_true]
      exact continuous_apply _
    · simp only [rt, hn, if_false]
      exact continuous_const
  have hrt' (z : ℕ → Bool) (k : ℕ) : rt z (placeEquiv.symm (none, k)) = z k := by simp [rt]
  let ge (x : CantorPower κ) (z : ℕ → Bool) : ℕ → Bool := p (pushPoint δ b (cut x) (rt z)) δ
  let gf (x : CantorPower κ) (v : ℕ → Bool) : ℕ → Bool := k (pushPoint δ b (cut x) v)
  have hge : Continuous fun x : CantorPower κ × (ℕ → Bool) ↦ ge x.1 x.2 :=
    (continuous_apply δ).comp (p.continuous.comp ((continuous_pushPoint δ b).comp
      (f := fun x : CantorPower κ × (ℕ → Bool) ↦ (cut x.1, rt x.2))
      ((hcut.comp continuous_fst).prodMk (hrt.comp continuous_snd))))
  have hgf : Continuous fun x : CantorPower κ × (ℕ → Bool) ↦ gf x.1 x.2 :=
    hk.comp ((continuous_pushPoint δ b).comp
      (f := fun x : CantorPower κ × (ℕ → Bool) ↦ (cut x.1, x.2))
      ((hcut.comp continuous_fst).prodMk continuous_snd))
  have hall {u v : ℕ → Bool} (h : ∀ p, (fun _ _ ↦ True : ℕ → ℕ → Prop) 0 p → u p = v p) : u = v :=
    funext fun p ↦ h p trivial
  obtain ⟨ae, hae, hae'⟩ := exists_mapCode (fun _ _ ↦ True) hge fun x n u v h ↦ by rw [hall h]
  obtain ⟨af, haf, haf'⟩ := exists_mapCode (fun _ _ ↦ True) hgf fun x n u v h ↦ by rw [hall h]
  let a (x : CantorPower κ) : ReadPlace → ℕ := Sum.elim (fun y ↦ if r y.1 y.2 then 1 else 0)
    (Sum.elim (ae (cut x)) (af (cut x)))
  have ha : Continuous a := by
    refine continuous_pi fun q ↦ ?_
    rcases q with q | q | q
    · exact continuous_const
    · exact (continuous_apply q).comp (hae.comp hcut)
    · exact (continuous_apply q).comp (haf.comp hcut)
  have hcc (x : CantorPower κ) : cut (cut x) = cut x := funext fun i ↦ by
    by_cases hi : i ∈ A ∩ Iio δ
    · simp only [cut, hi, if_true]
    · simp only [cut, hi, if_false]
  have hae'' (x : CantorPower κ) (z : ℕ → Bool) :
      readRoot (a x) z = p (pushPoint δ b (cut x) (rt z)) δ := by
    refine (hae' (cut x) z).trans ?_
    simp only [ge, hcc]
  have haf'' (x : CantorPower κ) (v : ℕ → Bool) :
      readValue (a x) v = k (pushPoint δ b (cut x) v) := by
    refine (haf' (cut x) v).trans ?_
    simp only [gf, hcc]
  have har (x : CantorPower κ) : readRel (a x) = r := by
    funext i j
    by_cases h : r i j
    · simp [readRel, a, h]
    · simp [readRel, a, h]
  -- the datum
  let d : StageData κ := ⟨p.below δ, r, a, ha⟩
  have hdA : d.SupportedOn (A ∩ Iio δ) := by
    refine ⟨hpA.below_inter δ, fun x y h ↦ ?_⟩
    have h1 : cut x = cut y := funext fun i ↦ by
      by_cases hi : i ∈ A ∩ Iio δ
      · simp only [cut, hi, if_true, h i hi]
      · simp only [cut, hi, if_false]
    change a x = a y
    simp only [a, h1]
  have hdAdm : Adm d := by
    refine ⟨⟨_, hA.mono inter_subset_left, hdA.1⟩, hr, har, fun x z z' h ↦ ?_⟩
    change readRoot (a x) z = readRoot (a x) z' at h
    rw [hae'', hae''] at h
    have h1 : ∀ j ≤ δ,
        p (pushPoint δ b (cut x) (rt z)) j = p (pushPoint δ b (cut x) (rt z')) j := by
      intro j hj
      rcases hj.eq_or_lt with rfl | hj
      · exact h
      · refine (p.agree_below_iff δ _ _).2 (fun i hi ↦ ?_) j hj
        rw [pushPoint_of_lt b _ _ hi, pushPoint_of_lt b _ _ hi]
    have h2 := (p.agree_iff δ _ _).1 h1 δ le_rfl
    funext m
    have h3 := congrFun h2 m
    have h4 (w : ℕ → Bool) : pushPoint δ b (cut x) (rt w) δ m = w m :=
      (pushPoint_index hbi (hbδ none) (cut x) (rt w) m).trans (hrt' w m)
    rwa [h4, h4] at h3
  have hBδ : B d ⊆ Iio δ := fun i hi ↦ (hF _ (hA.mono inter_subset_left) d hdA i hi).trans
    (hδ _ inter_subset_right (hA.mono inter_subset_left))
  obtain ⟨hcd, hTd⟩ := hbT d hdAdm
  have hψδ : (bψ d).SupportedOn (Iio δ) := (hBψ d).mono hBδ
  have hcδ : DependsOnly (bc d) (Iio δ) := (hBc d).mono hBδ
  -- the composition that contradicts the choice of the counterexample
  obtain ⟨θ, hθC, hθ, hθb⟩ := exists_stage_map hb hbδ (hbψ d) hψδ (hbc d) hcd hcδ hbi
  have hpC : p.CountablySupported := ⟨A, hA, hpA⟩
  let χ : ProjectionKeeping κ := (p.comp θ).above δ
  have hχC : χ.CountablySupported := (hpC.comp hθC).above δ
  have hfac : ((p₀.comp (p.below δ)).comp (bψ d)).comp χ = (p₀.comp p).comp θ := by
    have h1 : (p.comp θ).below δ = (p.below δ).comp (bψ d) := by
      rw [ProjectionKeeping.below_comp, ProjectionKeeping.below_eq_of_supportedOn hψδ hθ]
    have h2 := (p.comp θ).below_comp_above δ
    rw [h1] at h2
    rw [ProjectionKeeping.comp_assoc p₀ p θ, ← h2]
    rfl
  have hχ (x : CantorPower κ) (i : κ) (hi : i < δ) : χ x i = x i :=
    ProjectionKeeping.above_apply_of_lt _ hi x
  have hy (x : CantorPower κ) (i : κ) (hi : i < δ) : bψ d (χ x) i = θ x i := by
    rw [hθ x i hi]
    exact ((bψ d).agree_below_iff δ _ _).2 (hχ x) i hi
  refine hTd χ hχC (pullPoint b) (continuous_pullPoint b) ?_
  have hTθ := hT (p₀.comp p) θ _ _ hθC ((continuous_apply δ).comp p.continuous) hk hTp
  have hmap (x : CantorPower κ) : testMap (a (bψ d (χ x))) (bc d (χ x)) (pullPoint b x) =
      evalCode (Visible r) (bc d x ∘ .inl) (pullPoint b x) := by
    rw [testMap, har, hcδ (χ x) x (hχ x)]
  have hpoint (x : CantorPower κ) (i : κ) (hi : i ∈ A) :
      pushPoint δ b (cut (bψ d (χ x)))
        (evalCode (Visible r) (bc d x ∘ .inl) (pullPoint b x)) i = θ x i := by
    rcases lt_or_ge i δ with hi' | hi'
    · rw [pushPoint_of_lt b _ _ hi', ← hy x i hi']
      exact if_pos ⟨hi, hi'⟩
    · obtain ⟨j, rfl⟩ := hbA i hi hi'
      funext m
      rw [pushPoint_index hbi (hbδ j), hθb]
  have hroot (x : CantorPower κ) : readRoot (a (bψ d (χ x)))
      (rootPart (testMap (a (bψ d (χ x))) (bc d (χ x)) (pullPoint b x))) = p (θ x) δ := by
    rw [hmap, hae'']
    let w : ℕ → Bool := evalCode (Visible r) (bc d x ∘ .inl) (pullPoint b x)
    have h1 : p (pushPoint δ b (cut (bψ d (χ x))) (rt (rootPart w))) δ =
        p (pushPoint δ b (cut (bψ d (χ x))) w) δ := by
      refine (p.agree_iff δ _ _).2 (fun j hj ↦ ?_) δ le_rfl
      rcases hj.eq_or_lt with rfl | hj
      · funext m
        refine (pushPoint_index hbi (hbδ none) _ _ m).trans (Eq.trans ?_
          (pushPoint_index hbi (hbδ none) _ _ m).symm)
        rw [hrt']
        rfl
      · rw [pushPoint_of_lt b _ _ hj, pushPoint_of_lt b _ _ hj]
    exact h1.trans (hpA.congr _ _ (hpoint x) δ (mem_insert _ _))
  have hval (x : CantorPower κ) : readValue (a (bψ d (χ x)))
      (testMap (a (bψ d (χ x))) (bc d (χ x)) (pullPoint b x)) = k (θ x) := by
    rw [hmap, haf'']
    exact hkA _ _ (hpoint x)
  change T (((p₀.comp (p.below δ)).comp (bψ d)).comp χ) (fun x ↦ readRoot (a (bψ d (χ x)))
    (rootPart (testMap (a (bψ d (χ x))) (bc d (χ x)) (pullPoint b x)))) (fun x ↦
      readValue (a (bψ d (χ x))) (testMap (a (bψ d (χ x))) (bc d (χ x)) (pullPoint b x)))
  rw [hfac]
  simp only [hroot, hval]
  exact hTθ

end Toolkit.Foundations.Topology
