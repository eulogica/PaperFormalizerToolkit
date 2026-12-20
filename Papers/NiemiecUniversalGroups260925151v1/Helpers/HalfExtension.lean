module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.ValueTruncation
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Algebra

/-! The finite twisted extension adjoining an exact half, with its word value. -/

@[expose] public section

namespace Papers.NiemiecUniversalGroups260925151v1

open scoped ENNReal

variable {A : Type*} [AddCommGroup A]

-- @node: HalfExtension
/-- For [an additive commutative group](hyp:A) and [an element a](hyp:a), the
[half extension](goal) consists of a base element and a parity flag, representing a base
element plus either zero or one copy of a formal half of a. -/
@[ext] structure HalfExtension (a : A) where
  base : A
  parity : Bool

/-- If two elements of the same half extension have equal base coordinates and equal parity
flags, [the two elements are equal](goal). -/
add_decl_doc HalfExtension.ext

/-- [Two elements of the same half extension are equal if and only if their base elements
are equal and their parity flags are equal](goal). -/
add_decl_doc HalfExtension.ext_iff

-- @node: halfExtensionZero
/-- For [an additive commutative group](hyp:A) and [an element a](hyp:a), the
[zero of the half extension](goal) has base zero and even parity. -/
instance halfExtensionZero (a : A) : Zero (HalfExtension a) := ⟨⟨0, false⟩⟩

-- @node: halfExtensionAdd
/-- For [an additive commutative group](hyp:A) and [an element a](hyp:a),
[addition in the half extension](goal) adds the bases, adds a when both inputs are odd,
and makes the result odd exactly when the input parities differ. -/
instance halfExtensionAdd (a : A) : Add (HalfExtension a) :=
  ⟨fun x y ↦ ⟨x.base + y.base + if x.parity && y.parity then a else 0,
    xor x.parity y.parity⟩⟩

-- @node: halfExtensionNeg
/-- For [an additive commutative group](hyp:A) and [an element a](hyp:a),
[negation in the half extension](goal) preserves parity and negates the base,
subtracting a as well when the element is odd. -/
instance halfExtensionNeg (a : A) : Neg (HalfExtension a) :=
  ⟨fun x ↦ ⟨-x.base - if x.parity then a else 0, x.parity⟩⟩

-- @node: halfExtension_zero
/-- [The zero element of the half extension has base zero and even parity](goal). -/
@[simp] lemma halfExtension_zero (a : A) :
    (0 : HalfExtension a) = ⟨0, false⟩ := rfl

-- @node: halfExtension_mk_add
/-- [Adding elements with bases x and y and parity flags b and d gives base x + y,
with a added when both flags are odd, and parity odd exactly when the flags differ](goal). -/
@[simp] lemma halfExtension_mk_add (a x y : A) (b d : Bool) :
    (HalfExtension.mk x b : HalfExtension a) + ⟨y, d⟩ =
      ⟨x + y + if b && d then a else 0, xor b d⟩ := rfl

-- @node: halfExtension_mk_neg
/-- [The negative of an element with base x and parity b has the same parity and
base minus x, with a further subtraction of a when b is odd](goal). -/
@[simp] lemma halfExtension_mk_neg (a x : A) (b : Bool) :
    -(HalfExtension.mk x b : HalfExtension a) =
      ⟨-x - if b then a else 0, b⟩ := rfl

-- @node: halfExtensionAddCommGroup
/-- For [an additive commutative group](hyp:A) and [an element a](hyp:a), the
[half extension is an additive commutative group](goal) under the parity-based operations. -/
instance halfExtensionAddCommGroup (a : A) : AddCommGroup (HalfExtension a) where
  zero := (0 : HalfExtension a)
  add := (· + ·)
  neg := Neg.neg
  nsmul := nsmulRec
  zsmul := zsmulRec
  zero_add := by
    rintro ⟨x, b⟩
    cases b <;> simp
  add_zero := by
    rintro ⟨x, b⟩
    cases b <;> simp
  add_comm := by
    rintro ⟨x, b⟩ ⟨y, d⟩
    cases b <;> cases d <;> simp [add_comm]
  add_assoc := by
    rintro ⟨x, b⟩ ⟨y, d⟩ ⟨z, e⟩
    cases b <;> cases d <;> cases e <;>
      simp only [halfExtension_mk_add] <;> congr 1 <;> dsimp <;> abel
  neg_add_cancel := by
    rintro ⟨x, b⟩
    cases b <;> simp <;> abel

-- @node: halfExtensionFinite
/-- For [a finite additive commutative group](hyp:A) and [an element a](hyp:a),
[the half extension is finite](goal), since each element is specified by a base and a parity. -/
instance halfExtensionFinite (a : A) [Finite A] : Finite (HalfExtension a) :=
  Finite.of_injective (fun x : HalfExtension a ↦ (x.base, x.parity))
    (fun _ _ h ↦ HalfExtension.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

-- @node: halfEven
/-- For [an additive commutative group](hyp:A) and [an element a](hyp:a), the
[even embedding](goal) sends each base element to the element with that base and even parity. -/
def halfEven (a : A) : A →+ HalfExtension a where
  toFun x := ⟨x, false⟩
  map_zero' := rfl
  map_add' x y := by simp

-- @node: halfGenerator
/-- For [an additive commutative group](hyp:A) and [an element a](hyp:a), the
[half generator](goal) is the element with base zero and odd parity. -/
def halfGenerator (a : A) : HalfExtension a := ⟨0, true⟩

-- @node: halfGenerator_double
/-- [Twice the half generator equals the even embedding of a](goal). -/
lemma halfGenerator_double (a : A) : 2 • halfGenerator a = halfEven a a := by
  rw [two_nsmul]
  simp [halfGenerator, halfEven]

-- @node: halfWordValue
/-- For [an additive commutative group](hyp:A), [a group norm p](hyp:p),
[an element a](hyp:a), and [an element x of its half extension](hyp:x), the
[word value](goal) is half the norm of a plus the smaller of the norms of the base
and the base plus a when x is odd, and the norm of the base when x is even. -/
noncomputable def halfWordValue (p : AddGroupNorm A) (a : A) (x : HalfExtension a) : ℝ :=
  if x.parity then p a / 2 + min (p x.base) (p (x.base + a)) else p x.base

-- @node: halfWordValue_nonneg
/-- [The word value of every element of the half extension is nonnegative](goal). -/
lemma halfWordValue_nonneg (p : AddGroupNorm A) (a : A) (x : HalfExtension a) :
    0 ≤ halfWordValue p a x := by
  unfold halfWordValue
  split
  · exact add_nonneg (div_nonneg (apply_nonneg p a) (by norm_num))
      (le_min (apply_nonneg p _) (apply_nonneg p _))
  · exact apply_nonneg p _

-- @node: halfWordValue_neg
/-- [Negating an element of the half extension leaves its word value unchanged](goal). -/
lemma halfWordValue_neg (p : AddGroupNorm A) (a : A) (x : HalfExtension a) :
    halfWordValue p a (-x) = halfWordValue p a x := by
  rcases x with ⟨x, b⟩
  cases b
  · change p (-x - 0) = p x
    simp
  · change p a / 2 + min (p (-x - a)) (p (-x - a + a)) =
      p a / 2 + min (p x) (p (x + a))
    rw [sub_add_cancel, sub_eq_add_neg, ← neg_add, map_neg_eq_map, map_neg_eq_map,
      min_comm]

-- @node: halfWordValue_add_even_odd
/-- [Half the norm of a plus the smaller of the norms of x + y and x + y + a
is at most the norm of x plus half the norm of a plus the smaller of the norms
of y and y + a](goal). -/
lemma halfWordValue_add_even_odd (p : AddGroupNorm A) (a x y : A) :
    p a / 2 + min (p (x + y)) (p (x + y + a)) ≤
      p x + (p a / 2 + min (p y) (p (y + a))) := by
  apply le_trans (add_le_add (le_refl (p a / 2))
    (min_le_min (map_add_le_add p x y) (by
      simpa only [add_assoc] using map_add_le_add p x (y + a))))
  rw [← add_min]
  linarith

-- @node: halfWordValue_add_odd_odd
/-- [The norm of x + y + a is at most the sum of the two odd word values:
half the norm of a plus the smaller of the norms of x and x + a, and half the
norm of a plus the smaller of the norms of y and y + a](goal). -/
lemma halfWordValue_add_odd_odd (p : AddGroupNorm A) (a x y : A) :
    p (x + y + a) ≤
      (p a / 2 + min (p x) (p (x + a))) +
        (p a / 2 + min (p y) (p (y + a))) := by
  have h₀ := apply_nonneg p a
  have h₁ : p (x + y + a) ≤ p x + p y + p a :=
    (map_add_le_add p (x + y) a).trans (add_le_add (map_add_le_add p x y) (le_refl _))
  have h₂ : p (x + y + a) ≤ p x + p (y + a) := by
    simpa only [add_assoc] using map_add_le_add p x (y + a)
  have h₃ : p (x + y + a) ≤ p (x + a) + p y := by
    convert map_add_le_add p (x + a) y using 1 <;> congr 1 <;> abel
  have h₄ : p (x + y + a) ≤ p (x + a) + p (y + a) + p a := by
    calc
      p (x + y + a) = p ((x + a) + (y + a) + -a) := by congr 1; abel
      _ ≤ p ((x + a) + (y + a)) + p (-a) := map_add_le_add p _ _
      _ ≤ p (x + a) + p (y + a) + p a := by
        simpa using add_le_add (map_add_le_add p (x + a) (y + a)) (le_refl (p a))
  rcases le_total (p x) (p (x + a)) with hx | hx <;>
    rcases le_total (p y) (p (y + a)) with hy | hy
  · rw [min_eq_left hx, min_eq_left hy]; linarith
  · rw [min_eq_left hx, min_eq_right hy]; linarith
  · rw [min_eq_right hx, min_eq_left hy]; linarith
  · rw [min_eq_right hx, min_eq_right hy]; linarith

-- @node: halfWordValue_add
/-- [The word value of a sum is at most the sum of the word values](goal). -/
lemma halfWordValue_add (p : AddGroupNorm A) (a : A) (x y : HalfExtension a) :
    halfWordValue p a (x + y) ≤ halfWordValue p a x + halfWordValue p a y := by
  rcases x with ⟨x, b⟩
  rcases y with ⟨y, d⟩
  cases b <;> cases d
  · change p (x + y + 0) ≤ p x + p y
    simpa using map_add_le_add p x y
  · change p a / 2 + min (p (x + y + 0)) (p (x + y + 0 + a)) ≤
      p x + (p a / 2 + min (p y) (p (y + a)))
    simpa using halfWordValue_add_even_odd p a x y
  · change p a / 2 + min (p (x + y + 0)) (p (x + y + 0 + a)) ≤
      (p a / 2 + min (p x) (p (x + a))) + p y
    simpa only [add_zero, add_comm x y, add_comm (p y)] using
      halfWordValue_add_even_odd p a y x
  · exact halfWordValue_add_odd_odd p a x y

-- @node: halfExtensionNorm
/-- For [an additive commutative group](hyp:A), [a group norm p](hyp:p), and
[an element a](hyp:a) [that is nonzero](hyp:ha), the [half-extension norm](goal)
assigns each element its word value. -/
noncomputable def halfExtensionNorm (p : AddGroupNorm A) (a : A) (ha : a ≠ 0) :
    AddGroupNorm (HalfExtension a) where
  toFun := halfWordValue p a
  map_zero' := by change p 0 = 0; simp
  neg' := halfWordValue_neg p a
  add_le' := halfWordValue_add p a
  eq_zero_of_map_eq_zero' := by
    rintro ⟨x, b⟩ hx
    cases b
    · have h : x = 0 := eq_zero_of_map_eq_zero p hx
      subst x
      rfl
    · have hp : 0 < p a := lt_of_le_of_ne (apply_nonneg p a)
        (Ne.symm (fun h ↦ ha (eq_zero_of_map_eq_zero p h)))
      have hm := le_min (apply_nonneg p x) (apply_nonneg p (x + a))
      change p a / 2 + min (p x) (p (x + a)) = 0 at hx
      linarith

-- @node: halfExtensionNorm_even
/-- If [a is nonzero](hyp:ha), [the half-extension norm of the even embedding of x
equals the original norm of x](goal). -/
lemma halfExtensionNorm_even (p : AddGroupNorm A) (a : A) (ha : a ≠ 0) (x : A) :
    halfExtensionNorm p a ha (halfEven a x) = p x := rfl

-- @node: halfExtensionNorm_generator
/-- If [a is nonzero](hyp:ha), [the half generator has half the original norm of a](goal). -/
lemma halfExtensionNorm_generator (p : AddGroupNorm A) (a : A) (ha : a ≠ 0) :
    halfExtensionNorm p a ha (halfGenerator a) = p a / 2 := by
  change p a / 2 + min (p 0) (p (0 + a)) = p a / 2
  simp

-- @node: halfExtension_bounded_value
/-- For [a diameter parameter](hyp:r), if [a is nonzero](hyp:ha) and
[the original norm is bounded by one whenever
the diameter parameter equals one](hyp:hp), [there is a norm on the half extension
with the same conditional bound, preserving the norm of every even embedding and
assigning the half generator half the norm of a](goal). -/
lemma halfExtension_bounded_value (p : AddGroupNorm A) (a : A) (ha : a ≠ 0)
    (r : ℝ≥0∞) (hp : r = 1 → ∀ x, p x ≤ 1) :
    ∃ q : AddGroupNorm (HalfExtension a),
      (r = 1 → ∀ x, q x ≤ 1) ∧
      (∀ x, q (halfEven a x) = p x) ∧ q (halfGenerator a) = p a / 2 := by
  by_cases hr : r = 1
  · refine ⟨truncateValue (halfExtensionNorm p a ha), fun _ _ ↦ min_le_left _ _, ?_, ?_⟩
    · intro x
      rw [truncateValue_apply, halfExtensionNorm_even, min_eq_right (hp hr x)]
    · rw [truncateValue_apply, halfExtensionNorm_generator]
      exact min_eq_right (by have := hp hr a; linarith)
  · exact ⟨halfExtensionNorm p a ha, fun h ↦ (hr h).elim,
      halfExtensionNorm_even p a ha, halfExtensionNorm_generator p a ha⟩

-- @node: finiteValue_classOZero
/-- On a finite additive commutative group, [the norm of the n-fold multiple of
each element, divided by n, tends to zero as n grows](goal). -/
lemma finiteValue_classOZero [Finite A] (p : AddGroupNorm A) : ClassOZero A p := by
  classical
  let _ := Fintype.ofFinite A
  refine ⟨fun x ↦ ?_⟩
  apply tendsto_bdd_div_atTop_nhds_zero (b := 0) (B := ∑ y : A, p y)
  · exact Filter.Eventually.of_forall (fun n ↦ apply_nonneg p (n • x))
  · exact Filter.Eventually.of_forall (fun n ↦
      Finset.single_le_sum (fun y _ ↦ apply_nonneg p y) (Finset.mem_univ (n • x)))
  · exact tendsto_natCast_atTop_atTop

-- @node: finiteValue_inClassZero
/-- For [a diameter parameter](hyp:r), if a norm on a finite additive commutative group
[is bounded by one whenever
the diameter parameter equals one](hyp:hp), [the resulting valued group belongs
to the class with that diameter parameter and exponent parameter zero](goal). -/
lemma finiteValue_inClassZero [Finite A] (p : AddGroupNorm A) (r : ℝ≥0∞)
    (hp : r = 1 → ∀ x, p x ≤ 1) : InValuedClass A p r 0 := by
  have : Finite (WithValue A p) := inferInstanceAs (Finite A)
  simpa only [InValuedClass, show ¬ 2 ≤ (0 : ℕ) by omega, ↓reduceDIte] using
    (show ValuedGroupClassZero A p r from
      ⟨⟨inferInstance⟩, finiteValue_classOZero p, hp⟩)

end Papers.NiemiecUniversalGroups260925151v1
