module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Algebra
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.ValueSpaces
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Topology.Algebra.Monoid

/-! Finite syntactic value codes, fixed before the value being evaluated. -/

@[expose] public section

set_option linter.unusedVariables false

set_option linter.style.openClassical false
set_option warn.classDefReducibility false
open scoped Classical

namespace Papers.NiemiecUniversalGroups260925151v1

universe u

-- @node: def:generic-completion-formal-expressions
/-- For [a type of variable labels](hyp:G), [a formal expression](goal) is a pair
consisting of a nonnegative rational constant and a finite list of labels, allowing
repetitions and the empty list.

@realizes \mathcal{P}(nonnegative rational constant and a list of variable occurrences)
@realizes a(nonnegative rational constant) @realizes m(list length, including zero) -/
def formalExpressions (G : Type u) := {a : ℚ // 0 ≤ a} × List G

-- @node: def:generic-completion-code-evaluation
/-- Given [a norm on an abelian group](hyp:lam) and [a formal expression consisting
of a rational constant and a list of group elements](hyp:P), [its evaluated
value](goal) is the constant plus the sum of the norms of all listed elements,
counting repetitions. -/
def evaluateCode {G : Type u} [AddCommGroup G] (lam : AddGroupNorm G)
    (P : formalExpressions G) : ℝ := (P.1.val : ℝ) + (P.2.map (fun x ↦ lam x)).sum

/-- [A formal expression](hyp:P) [is syntactically positive](goal) when its rational
constant is positive or its list contains a nonzero element. -/
def PositiveCode {G : Type u} [Zero G] (P : formalExpressions G) : Prop :=
  0 < P.1.val ∨ ∃ x ∈ P.2, x ≠ 0

/-- [A family of formal expressions indexed by a group with zero](hyp:P) [is
valid](goal) when [the expression assigned to zero has constant zero and an empty
list](step:1), and [every nonzero index is assigned a syntactically positive
expression](step:2). -/
def ValidCodes {H G : Type u} [Zero H] [Zero G] (P : H → formalExpressions G) : Prop :=
  P 0 = (⟨0, le_refl 0⟩, []) ∧ -- @realizes P_h(zero code at zero)
  ∀ h, h ≠ 0 → PositiveCode (P h) -- @realizes P_h(syntactically positive off zero)

-- @node: def:generic-completion-evaluated-value
/-- Given [a group norm](hyp:lam), [a family of codes on another group](hyp:P),
and [the zero and positivity requirements for that family](hyp:hP), [the evaluated
code function](goal) assigns to each source element the evaluation of its code.

@realizes q_\lambda(evaluation on fixed codes; not necessarily a group value) -/
def evaluatedCodeFunction {H G : Type u} [AddCommGroup H] [AddCommGroup G]
    (lam : AddGroupNorm G) (P : H → formalExpressions G) (hP : ValidCodes P) : H → ℝ :=
  fun h ↦ evaluateCode lam (P h)

-- @node: def:generic-completion-coded-embedding-conditions
/-- For [a source subgroup](hyp:K), [a real-valued source size function](hyp:qlam),
[a target group norm](hyp:lam), [a prescribed additive map on the subgroup](hyp:φ),
[a candidate additive map on the whole source](hyp:ψ) that [is injective](hyp:hψ),
and [a real tolerance](hyp:ε), [the coded embedding conditions](goal) require
[every nonzero element's image norm to lie strictly between one minus and one plus
the tolerance times its source size](step:1), and [the norm of the difference from
the prescribed map to be strictly below the tolerance at every subgroup
element](step:2). -/
def codedEmbeddingConditions {H G : Type u} [AddCommGroup H] [AddCommGroup G]
    (K : AddSubgroup H) (qlam : H → ℝ) (lam : AddGroupNorm G) (φ : K →+ G)
    (ψ : H →+ G) -- @realizes \psi(fixed additive map)
    (hψ : Function.Injective ψ) (ε : ℝ) : Prop := -- @realizes \psi(injective embedding)
  (∀ h : H, h ≠ 0 → (1 - ε) * qlam h < lam (ψ h) ∧ lam (ψ h) < (1 + ε) * qlam h) ∧
  (∀ k : K, lam (ψ k - φ k) < ε)
    -- @realizes \psi(additive candidate with strict distortion and subgroup error bounds)

-- @node: evaluateCode_nonneg
/-- [Every formal expression evaluates to a nonnegative number under a group
norm](goal). -/
lemma evaluateCode_nonneg {G : Type u} [AddCommGroup G] (lam : AddGroupNorm G)
    (P : formalExpressions G) : 0 ≤ evaluateCode lam P := by
  apply add_nonneg (by exact_mod_cast P.1.property)
  exact List.sum_nonneg (by
    simp only [List.mem_map]
    rintro _ ⟨x, _, rfl⟩
    exact apply_nonneg lam x)

-- @node: evaluateCode_pos_iff
/-- [A formal expression has positive evaluated value exactly when its constant
is positive or its list contains a nonzero group element](goal). -/
lemma evaluateCode_pos_iff {G : Type u} [AddCommGroup G] (lam : AddGroupNorm G)
    (P : formalExpressions G) : 0 < evaluateCode lam P ↔ PositiveCode P := by
  have hs : 0 ≤ (P.2.map (fun x ↦ lam x)).sum := by
    exact List.sum_nonneg (by
      simp only [List.mem_map]
      rintro _ ⟨x, _, rfl⟩
      exact apply_nonneg lam x)
  constructor
  · intro hp
    by_contra hn
    have ha : P.1.val = 0 := le_antisymm (not_lt.mp (fun h ↦ hn (Or.inl h))) P.1.property
    have hz : ∀ x ∈ P.2, lam x = 0 := by
      intro x hx
      have hx0 : x = 0 := by
        by_contra hx0
        exact hn (Or.inr ⟨x, hx, hx0⟩)
      simp [hx0]
    have hsum : (P.2.map (fun x ↦ lam x)).sum = 0 := by
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hz x hx
    simp [evaluateCode, ha, hsum] at hp
  · rintro (ha | ⟨x, hx, hx0⟩)
    · exact add_pos_of_pos_of_nonneg (by exact_mod_cast ha) hs
    · have hxpos := map_pos_of_ne_zero lam hx0
      have hle : lam x ≤ (P.2.map (fun x ↦ lam x)).sum := by
        apply List.single_le_sum
        · intro y hy
          obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
          exact apply_nonneg lam z
        · exact List.mem_map.mpr ⟨x, hx, rfl⟩
      exact lt_of_lt_of_le hxpos
        (hle.trans (le_add_of_nonneg_left (by exact_mod_cast P.1.property)))

-- @node: continuous_evaluateCode
/-- [The evaluation of a fixed formal expression varies continuously with the
group norm among norms satisfying the prescribed diameter bound](goal). -/
@[fun_prop] lemma continuous_evaluateCode {G : Type u} [AddCommGroup G] (r : ENNReal)
    (P : formalExpressions G) :
    Continuous (fun lam : invariantValues G r ↦ evaluateCode lam.val P) := by
  have hev (x : G) : Continuous (fun lam : invariantValues G r ↦ lam.val x) :=
    (continuous_apply x).comp continuous_induced_dom
  unfold evaluateCode
  apply continuous_const.add
  induction P.2 with
  | nil => simpa using (continuous_const : Continuous (fun _ : invariantValues G r ↦ (0 : ℝ)))
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact continuous_add.comp ((hev x).prodMk ih)

-- @node: codedExtensionParameters
/-- Given [a diameter parameter](hyp:r), [a source subgroup](hyp:K), [an additive
map from that subgroup into the target](hyp:φ), and [a family of source
codes](hyp:P) with [valid zero and positivity properties](hyp:hP), [the coded
extension parameter set](goal) consists of target norms for which there exists a
source group norm such that [its values are the code evaluations](step:1), [it is
bounded by one if the diameter parameter is one](step:2), and [it agrees with the
target norm along the subgroup map](step:3). -/
def codedExtensionParameters {H G : Type u} [AddCommGroup H] [AddCommGroup G]
    (r : ENNReal) (K : AddSubgroup H) (φ : K →+ G)
    (P : H → formalExpressions G) (hP : ValidCodes P) : Set (invariantValues G r) :=
  {lam | ∃ q : AddGroupNorm H, (∀ h, q h = evaluateCode lam.val (P h)) ∧
    (r = 1 → ∀ h, q h ≤ 1) ∧ ∀ k : K, q k = lam.val (φ k)}

-- @node: isClosed_codedExtensionParameters
/-- If [the code family has the required zero and positivity properties](hyp:hP),
then [the target norms for which its evaluations define a source group norm with
the prescribed diameter bound and agreement along the subgroup map form a closed
set](goal). -/
lemma isClosed_codedExtensionParameters {H G : Type u} [AddCommGroup H] [AddCommGroup G]
    (r : ENNReal) (K : AddSubgroup H) (φ : K →+ G)
    (P : H → formalExpressions G) (hP : ValidCodes P) :
    IsClosed (codedExtensionParameters r K φ P hP) := by
  let e (h : H) (lam : invariantValues G r) := evaluateCode lam.val (P h)
  have he (h : H) : Continuous (e h) := by fun_prop
  have hev (g : G) : Continuous (fun lam : invariantValues G r ↦ lam.val g) :=
    (continuous_apply g).comp continuous_induced_dom
  have hset : codedExtensionParameters r K φ P hP =
      {lam | e 0 lam = 0 ∧ (∀ x y, e (x + y) lam ≤ e x lam + e y lam) ∧
        (∀ x, e (-x) lam = e x lam) ∧ (r = 1 → ∀ x, e x lam ≤ 1) ∧
        ∀ k : K, e k lam = lam.val (φ k)} := by
    ext lam
    constructor
    · rintro ⟨q, hq, hb, hi⟩
      change ∀ h, q h = e h lam at hq
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact (hq 0).symm.trans (map_zero q)
      · intro x y
        simpa only [← hq] using map_add_le_add q x y
      · intro x
        simpa only [← hq] using map_neg_eq_map q x
      · intro hr x
        rw [← hq x]
        exact hb hr x
      · intro k
        exact (hq k).symm.trans (hi k)
    · rintro ⟨hz, ha, hn, hb, hi⟩
      let q : AddGroupNorm H :=
        { toFun := fun h ↦ e h lam
          map_zero' := hz
          add_le' := ha
          neg' := hn
          eq_zero_of_map_eq_zero' := by
            intro h hh
            by_contra hne
            have hp := (evaluateCode_pos_iff lam.val (P h)).mpr (hP.2 h hne)
            exact (ne_of_gt hp) hh }
      exact ⟨q, fun _ ↦ rfl, hb, hi⟩
  rw [hset]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_eq (he 0) continuous_const).inter
    ((isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_le (he (x + y)) ((he x).add (he y))).inter
    ((isClosed_iInter fun x ↦ isClosed_eq (he (-x)) (he x)).inter
    ((isClosed_iInter fun _ : r = 1 ↦ isClosed_iInter fun x ↦
      isClosed_le (he x) continuous_const).inter
      (isClosed_iInter fun k : K ↦ isClosed_eq (he k) (hev (φ k))))))

-- @node: isOpen_codedEmbeddingConditions
/-- For a finite source group, if [the code family has valid zero and positivity
properties](hyp:hP) and [the candidate additive map is injective](hyp:hψ), then
[the target norms satisfying the strict coded distortion and subgroup error bounds
at the given tolerance form an open set](goal). -/
lemma isOpen_codedEmbeddingConditions {H G : Type u} [AddCommGroup H] [AddCommGroup G]
    [Finite H] (r : ENNReal) (K : AddSubgroup H) (φ : K →+ G)
    (P : H → formalExpressions G) (hP : ValidCodes P)
    (ψ : H →+ G) (hψ : Function.Injective ψ) (ε : ℝ) :
    IsOpen {lam : invariantValues G r |
      codedEmbeddingConditions K (evaluatedCodeFunction lam.val P hP) lam.val φ ψ hψ ε} := by
  have he (h : H) : Continuous (fun lam : invariantValues G r ↦
      evaluateCode lam.val (P h)) := by fun_prop
  have hev (g : G) : Continuous (fun lam : invariantValues G r ↦ lam.val g) :=
    (continuous_apply g).comp continuous_induced_dom
  unfold codedEmbeddingConditions evaluatedCodeFunction
  simp only [Set.ofPred_and, Set.ofPred_forall]
  apply IsOpen.inter
  · apply isOpen_iInter_of_finite
    intro h
    apply isOpen_iInter_of_finite
    intro _
    exact (isOpen_lt (continuous_const.mul (he h)) (hev (ψ h))).inter
      (isOpen_lt (hev (ψ h)) (continuous_const.mul (he h)))
  · exact isOpen_iInter_of_finite fun k ↦ isOpen_lt (hev (ψ k - φ k)) continuous_const

-- @node: codedExtensionTest
/-- For [a diameter parameter](hyp:r), [a source subgroup](hyp:K), [a prescribed
additive subgroup map](hyp:φ), [a source code family](hyp:P) with [valid zero and
positivity properties](hyp:hP), and [a real tolerance](hyp:ε), [the coded extension
test](goal) accepts a target norm if either the codes fail to define a compatible
source norm, or an injective additive map on the whole source satisfies the strict
coded distortion and subgroup error bounds. -/
def codedExtensionTest {H G : Type u} [AddCommGroup H] [AddCommGroup G]
    (r : ENNReal) (K : AddSubgroup H) (φ : K →+ G)
    (P : H → formalExpressions G) (hP : ValidCodes P) (ε : ℝ) :
    Set (invariantValues G r) :=
  (codedExtensionParameters r K φ P hP)ᶜ ∪
    {lam | ∃ (ψ : H →+ G) (hψ : Function.Injective ψ),
      codedEmbeddingConditions K (evaluatedCodeFunction lam.val P hP) lam.val φ ψ hψ ε}

-- @node: isOpen_codedExtensionTest
/-- For a finite source group, if [the code family has valid zero and positivity
properties](hyp:hP), then [the target norms that pass the coded extension test at
the given tolerance form an open set](goal). -/
lemma isOpen_codedExtensionTest {H G : Type u} [AddCommGroup H] [AddCommGroup G]
    [Finite H] (r : ENNReal) (K : AddSubgroup H) (φ : K →+ G)
    (P : H → formalExpressions G) (hP : ValidCodes P) (ε : ℝ) :
    IsOpen (codedExtensionTest r K φ P hP ε) := by
  apply (isClosed_codedExtensionParameters r K φ P hP).isOpen_compl.union
  simp only [Set.ofPred_exists]
  exact isOpen_iUnion fun ψ ↦ isOpen_iUnion fun hψ ↦
    isOpen_codedEmbeddingConditions r K φ P hP ψ hψ ε

-- @node: constantExtensionValue
/-- Given [a subgroup](hyp:K), [a norm on it](hyp:p), and [a real bound](hyp:M)
that [is positive](hyp:hM) and [bounds every subgroup norm value from
above](hyp:hp), [the constant extension norm](goal) assigns [the original norm
on the subgroup and the constant bound outside it](step:1). -/
noncomputable def constantExtensionValue {G : Type u} [AddCommGroup G]
    (K : AddSubgroup G) (p : AddGroupNorm K) (M : ℝ) (hM : 0 < M)
    (hp : ∀ k, p k ≤ M) : AddGroupNorm G := by
  classical
  let q : G → ℝ := fun x ↦ if hx : x ∈ K then p ⟨x, hx⟩ else M
  refine
    { toFun := q
      map_zero' := ?_
      add_le' := ?_
      neg' := ?_
      eq_zero_of_map_eq_zero' := ?_ }
  · dsimp only [q]
    rw [dif_pos K.zero_mem]
    convert map_zero p using 1
    congr 1
  · intro x y
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
    · dsimp only [q]
      rw [dif_pos hx, dif_pos hy, dif_pos (K.add_mem hx hy)]
      convert map_add_le_add p (⟨x, hx⟩ : K) ⟨y, hy⟩ using 1
      · rfl
      · congr 1
    · have hxy : x + y ∉ K := fun h ↦ hy (by
        simpa using K.sub_mem h hx)
      simp only [q, dif_pos hx, dif_neg hy, dif_neg hxy]
      exact le_add_of_nonneg_left (apply_nonneg p _)
    · have hxy : x + y ∉ K := fun h ↦ hx (by
        simpa using K.sub_mem h hy)
      simp only [q, dif_neg hx, dif_pos hy, dif_neg hxy]
      exact le_add_of_nonneg_right (apply_nonneg p _)
    · simp only [q, dif_neg hx, dif_neg hy]
      split_ifs with hxy
      · exact (hp ⟨x + y, hxy⟩).trans (le_add_of_nonneg_right hM.le)
      · exact le_add_of_nonneg_right hM.le
  · intro x
    by_cases hx : x ∈ K
    · dsimp only [q]
      rw [dif_pos hx, dif_pos (K.neg_mem hx)]
      convert map_neg_eq_map p (⟨x, hx⟩ : K) using 1
      congr 1
    · have hn : -x ∉ K := fun h ↦ hx (by simpa using K.neg_mem h)
      simp only [q, dif_neg hx, dif_neg hn]
  · intro x hx
    by_cases hk : x ∈ K
    · have hz : p ⟨x, hk⟩ = 0 := by simpa only [q, dif_pos hk] using hx
      exact congrArg Subtype.val (eq_zero_of_map_eq_zero p hz)
    · exact False.elim (hM.ne' (by simpa only [q, dif_neg hk] using hx))

-- @node: constantExtensionValue_apply_subgroup
/-- If [the extension constant is positive](hyp:hM) and [bounds every value of
the subgroup norm](hyp:hp), then [the constant extension norm agrees with the
original norm at each subgroup element](goal). -/
lemma constantExtensionValue_apply_subgroup {G : Type u} [AddCommGroup G]
    (K : AddSubgroup G) (p : AddGroupNorm K) (M : ℝ) (hM : 0 < M)
    (hp : ∀ k, p k ≤ M) (k : K) :
    constantExtensionValue K p M hM hp k = p k := by
  change (if hx : (k : G) ∈ K then p ⟨k, hx⟩ else M) = p k
  rw [dif_pos k.property]

-- @node: constantExtensionValue_le
/-- If [the extension constant is positive](hyp:hM) and [bounds every value of
the subgroup norm](hyp:hp), then [the extended norm is bounded by that constant
at every element of the whole group](goal). -/
lemma constantExtensionValue_le {G : Type u} [AddCommGroup G]
    (K : AddSubgroup G) (p : AddGroupNorm K) (M : ℝ) (hM : 0 < M)
    (hp : ∀ k, p k ≤ M) (x : G) : constantExtensionValue K p M hM hp x ≤ M := by
  classical
  change (if hx : x ∈ K then p ⟨x, hx⟩ else M) ≤ M
  split_ifs
  · exact hp _
  · exact le_refl M

-- @node: evaluateCode_eq_of_agree
/-- If [two group norms agree on every element in a formal expression's
list](hyp:h), then [they give the same evaluation of that expression](goal). -/
lemma evaluateCode_eq_of_agree {G : Type u} [AddCommGroup G]
    (lam mu : AddGroupNorm G) (P : formalExpressions G)
    (h : ∀ x ∈ P.2, lam x = mu x) : evaluateCode lam P = evaluateCode mu P := by
  unfold evaluateCode
  congr 1
  exact congrArg List.sum (List.map_congr_left h)

-- @node: codedEmbeddingConditions_of_exact
/-- If [an additive map on the whole source is injective](hyp:hψ), [preserves
the source norm exactly](hyp:hisom), and [equals the prescribed map on the
subgroup](hyp:hext), then for [any positive tolerance](hyp:hε), [it satisfies the
strict coded distortion and subgroup error bounds](goal). -/
lemma codedEmbeddingConditions_of_exact {H G : Type u} [AddCommGroup H] [AddCommGroup G]
    (K : AddSubgroup H) (q : AddGroupNorm H) (lam : AddGroupNorm G)
    (φ : K →+ G) (ψ : H →+ G) (hψ : Function.Injective ψ)
    (hisom : ∀ h, lam (ψ h) = q h) (hext : ∀ k : K, ψ k = φ k)
    (ε : ℝ) (hε : 0 < ε) : codedEmbeddingConditions K q lam φ ψ hψ ε := by
  constructor
  · intro h hh
    rw [hisom h]
    have hp := map_pos_of_ne_zero q hh
    constructor <;> nlinarith [mul_pos hε hp]
  · intro k
    simpa only [hext k, sub_self, map_zero] using hε

-- @node: finiteSubgroupValue_extension
/-- For a finite subgroup with a norm, if [that norm is bounded by one whenever
the diameter parameter is one](hyp:hb), then [there is a norm on the whole group
satisfying the prescribed diameter bound and agreeing with the subgroup norm at
every subgroup element](goal). -/
lemma finiteSubgroupValue_extension {G : Type u} [AddCommGroup G]
    (D : AddSubgroup G) [Finite D] (p : AddGroupNorm D) (r : ENNReal)
    (hb : r = 1 → ∀ d, p d ≤ 1) :
    ∃ lam : invariantValues G r, ∀ d : D, lam.val d = p d := by
  classical
  by_cases hr : r = 1
  · refine ⟨⟨constantExtensionValue D p 1 zero_lt_one (hb hr), ?_⟩, ?_⟩
    · intro _ x
      exact constantExtensionValue_le D p 1 zero_lt_one (hb hr) x
    · exact constantExtensionValue_apply_subgroup D p 1 zero_lt_one (hb hr)
  · obtain ⟨M, hM⟩ := (Set.finite_range (fun d : D ↦ p d)).bddAbove
    have hp : ∀ d, p d ≤ max 1 M := fun d ↦
      (hM (Set.mem_range_self d)).trans (le_max_right 1 M)
    have hpos : 0 < max 1 M := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
    refine ⟨⟨constantExtensionValue D p (max 1 M) hpos hp, ?_⟩, ?_⟩
    · exact fun h ↦ (hr h).elim
    · exact constantExtensionValue_apply_subgroup D p (max 1 M) hpos hp

-- @node: codedExtensionTest_of_finite_realization
/-- Suppose [the source codes have valid zero and positivity properties](hyp:hP)
and [their evaluations under the initial target norm equal the source
norm](hyp:hq). If [the subgroup on which values must be preserved lies inside a
finite subgroup](hyp:hCD), [a norm on that finite subgroup is bounded by one when
the diameter parameter is one](hyp:hb), [agrees with the initial norm on the
subgroup to be preserved](hyp:hagree), and [every variable appearing in a source
code lies in that preserved subgroup](hyp:hsupport), and if [an additive map from
the source into the finite subgroup](hyp:ψ) [is injective](hyp:hψ), [preserves the
source norm](hyp:hisom), and [extends the prescribed subgroup map](hyp:hext), then
for [any positive tolerance](hyp:hε), [there exists a target norm with the prescribed
diameter bound that agrees with the initial norm on the preserved subgroup and
passes the coded extension test](goal). -/
lemma codedExtensionTest_of_finite_realization {H G : Type u}
    [AddCommGroup H] [AddCommGroup G] (r : ENNReal)
    (K : AddSubgroup H) (φ : K →+ G) (P : H → formalExpressions G)
    (hP : ValidCodes P) (lam₀ : invariantValues G r)
    (q : AddGroupNorm H) (hq : ∀ h, q h = evaluateCode lam₀.val (P h))
    (C D : AddSubgroup G) (hCD : C ≤ D) [Finite D]
    (p : AddGroupNorm D) (hb : r = 1 → ∀ d, p d ≤ 1)
    (hagree : ∀ c : C, p ⟨c, hCD c.property⟩ = lam₀.val c)
    (hsupport : ∀ h x, x ∈ (P h).2 → x ∈ C)
    (ψ : H →+ D) (hψ : Function.Injective ψ)
    (hisom : ∀ h, p (ψ h) = q h) (hext : ∀ k : K, (ψ k : G) = φ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ lam : invariantValues G r,
      (∀ c : C, lam.val c = lam₀.val c) ∧ lam ∈ codedExtensionTest r K φ P hP ε := by
  obtain ⟨lam, hlam⟩ := finiteSubgroupValue_extension D p r hb
  have hc : ∀ c : C, lam.val c = lam₀.val c := fun c ↦
    (hlam ⟨c, hCD c.property⟩).trans (hagree c)
  have heval : ∀ h, evaluateCode lam.val (P h) = q h := by
    intro h
    rw [hq h]
    apply evaluateCode_eq_of_agree
    intro x hx
    exact hc ⟨x, hsupport h x hx⟩
  let ψG : H →+ G := D.subtype.comp ψ
  have hi : Function.Injective ψG := D.subtype_injective.comp hψ
  have hnorm : ∀ h, lam.val (ψG h) = q h := fun h ↦
    (hlam (ψ h)).trans (hisom h)
  refine ⟨lam, hc, Or.inr ⟨ψG, hi, ?_⟩⟩
  have hsolve := codedEmbeddingConditions_of_exact K q lam.val φ ψG hi hnorm hext ε hε
  have hfun : evaluatedCodeFunction lam.val P hP = q := funext heval
  rw [hfun]
  exact hsolve

end Papers.NiemiecUniversalGroups260925151v1

