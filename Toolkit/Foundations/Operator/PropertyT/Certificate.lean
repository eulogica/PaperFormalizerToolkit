module

public import Toolkit.Foundations.Operator.PropertyT.SpectralGap
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Checking sums of squares in a group ring

Let u be a finite family of vectors, and let the real parts of their inner products be known linear
combinations of nonnegative numbers θ(k), where k runs over a type of keys. A certificate consists
of an integer matrix Q; it claims that N ‖Σ d(x) u(x)‖² - Σ ‖Σ Q(r, x) u(x)‖² - e Σ d(x) θ(x) is a
combination of the numbers θ(k) with nonnegative coefficients. The function `certificateTree`
computes these coefficients in integers, and `le_of_certificate` proves the resulting inequality.
For vectors π(g) v - v in a unitary representation, the keys are group elements and θ(g) = ‖π(g) v -
v‖². -/

@[expose] public section

namespace Toolkit.Foundations.Operator.PropertyT

open scoped InnerProductSpace

/-- The sum of the products of the entries of two lists. -/
def dot : List ℤ → List ℤ → ℤ
  | a :: c, b :: d => a * b + dot c d
  | [], _ => 0
  | _ :: _, [] => 0

lemma dot_nil_right (c : List ℤ) : dot c [] = 0 := by cases c <;> rfl

lemma dot_comm (c d : List ℤ) : dot c d = dot d c := by
  induction c generalizing d with
  | nil => rw [dot, dot_nil_right]
  | cons a c ih =>
    cases d with
    | nil => rfl
    | cons b d => rw [dot, dot, ih, mul_comm]

lemma dot_eq (c d : List ℤ) : dot c d = c.headD 0 * d.headD 0 + dot c.tail d.tail := by
  cases c with
  | nil => simp [dot]
  | cons a c =>
    cases d with
    | nil => simp [dot, dot_nil_right]
    | cons b d => rfl

section Positivity

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma sum_sum_mul_inner [Fintype ι] (a : ι → ℝ) (u : ι → E) :
    ∑ x, ∑ y, a x * a y * (⟪u x, u y⟫_ℂ).re = ‖∑ x, (a x : ℂ) • u x‖ ^ 2 := by
  have h1 : (⟪∑ x, (a x : ℂ) • u x, ∑ x, (a x : ℂ) • u x⟫_ℂ).re = ‖∑ x, (a x : ℂ) • u x‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [← h1, sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, mul_assoc]

/-- [The quadratic form of a Gram matrix of integer vectors is positive](goal). -/
lemma sum_sum_dot_mul_inner_nonneg [Finite ι] (u : ι → E) (n : ℕ) :
    ∀ c : ι → List ℤ, (∀ x, (c x).length ≤ n) →
      let _ := Fintype.ofFinite ι
      0 ≤ ∑ x, ∑ y, (dot (c x) (c y) : ℝ) * (⟪u x, u y⟫_ℂ).re := by
  let _ := Fintype.ofFinite ι
  induction n with
  | zero =>
    intro c hc
    have h1 : ∀ x, c x = [] := fun x ↦ List.length_eq_zero_iff.mp (Nat.le_zero.mp (hc x))
    refine (Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_).ge
    rw [h1 x, dot, Int.cast_zero, zero_mul]
  | succ n ih =>
    intro c hc
    have h1 := ih (fun x ↦ (c x).tail) fun x ↦ by
      rw [List.length_tail]
      exact Nat.sub_le_of_le_add (hc x)
    have h2 := sum_sum_mul_inner (fun x ↦ (((c x).headD 0 : ℤ) : ℝ)) u
    have h3 : ∑ x, ∑ y, (dot (c x) (c y) : ℝ) * (⟪u x, u y⟫_ℂ).re =
        ∑ x, ∑ y, (((c x).headD 0 : ℤ) : ℝ) * (((c y).headD 0 : ℤ) : ℝ) * (⟪u x, u y⟫_ℂ).re +
          ∑ x, ∑ y, (dot (c x).tail (c y).tail : ℝ) * (⟪u x, u y⟫_ℂ).re := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [dot_eq (c x) (c y)]
      push_cast
      ring
    change 0 ≤ ∑ x, ∑ y, (dot (c x) (c y) : ℝ) * (⟪u x, u y⟫_ℂ).re
    rw [h3, h2]
    exact add_nonneg (sq_nonneg _) h1

end Positivity

/-- A term of a linear combination of keys: the key `k` with the coefficient `v`; `n` is a numerical
code of the key, used for sorting. -/
structure KeyTerm (M : Type*) where
  /-- The code of the key. -/
  n : ℕ
  /-- The key. -/
  k : M
  /-- The coefficient. -/
  v : ℤ

namespace KeyTerm

variable {M : Type*}

/-- Insert the first term of a sorted list, given the function f that merges the rest of it. -/
def mergeCons (a : KeyTerm M) (f : List (KeyTerm M) → List (KeyTerm M)) :
    List (KeyTerm M) → List (KeyTerm M)
  | [] => a :: f []
  | b :: r => bif Nat.ble a.n b.n then a :: f (b :: r) else b :: mergeCons a f r

/-- Merge two sorted lists of terms. -/
def merge : List (KeyTerm M) → List (KeyTerm M) → List (KeyTerm M)
  | [] => fun r ↦ r
  | a :: l => mergeCons a (merge l)

/-- Split a list into two halves. -/
def halves {A : Type*} : List A → List A × List A
  | [] => ([], [])
  | a :: l => (a :: (halves l).2, (halves l).1)

/-- Sort the terms f(x) of all entries x of a list; 2 ^ n should be at least the length of the list.
-/
def sortWith {A : Type*} (f : A → List (KeyTerm M)) : ℕ → List A → List (KeyTerm M)
  | 0, l => l.flatMap f
  | n + 1, l => merge (sortWith f n (halves l).1) (sortWith f n (halves l).2)

/-- The value of a list of terms at a function on the keys. -/
noncomputable def eval (θ : M → ℝ) (l : List (KeyTerm M)) : ℝ := (l.map fun a ↦ a.v * θ a.k).sum

lemma eval_nil (θ : M → ℝ) : eval θ [] = 0 := rfl

lemma eval_cons (θ : M → ℝ) (a : KeyTerm M) (l : List (KeyTerm M)) :
    eval θ (a :: l) = a.v * θ a.k + eval θ l := rfl

lemma eval_append (θ : M → ℝ) (l r : List (KeyTerm M)) :
    eval θ (l ++ r) = eval θ l + eval θ r := by
  rw [eval, List.map_append, List.sum_append]
  rfl

lemma eval_flatMap {A : Type*} (θ : M → ℝ) (f : A → List (KeyTerm M)) (l : List A) :
    eval θ (l.flatMap f) = (l.map fun x ↦ eval θ (f x)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, eval_append, ih, List.map_cons, List.sum_cons]

lemma eval_merge (θ : M → ℝ) (l r : List (KeyTerm M)) :
    eval θ (merge l r) = eval θ l + eval θ r := by
  induction l generalizing r with
  | nil => rw [eval_nil, zero_add]; rfl
  | cons a l ih =>
    rw [merge]
    induction r with
    | nil => rw [mergeCons, eval_cons, ih, eval_cons]; ring
    | cons b r ihr =>
      rw [mergeCons]
      cases Nat.ble a.n b.n with
      | true => rw [cond_true, eval_cons, ih, eval_cons, eval_cons]; ring
      | false => rw [cond_false, eval_cons, ihr, eval_cons, eval_cons]; ring

lemma sum_halves {A : Type*} (f : A → ℝ) (l : List A) :
    ((halves l).1.map f).sum + ((halves l).2.map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp [halves]
  | cons a l ih =>
    rw [halves, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih]
    ring

lemma eval_sortWith {A : Type*} (θ : M → ℝ) (f : A → List (KeyTerm M)) (n : ℕ) (l : List A) :
    eval θ (sortWith f n l) = (l.map fun x ↦ eval θ (f x)).sum := by
  induction n generalizing l with
  | zero => exact eval_flatMap θ f l
  | succ n ih => rw [sortWith, eval_merge, ih, ih, sum_halves]

variable [DecidableEq M]

/-- The coefficient of the term is nonnegative, or its key is k₀. -/
def check (k₀ : M) (a : KeyTerm M) : Bool := decide (0 ≤ a.v) || decide (a.k = k₀)

/-- Collect neighbouring terms with the same key; the collected coefficients of all keys other than
k₀ are nonnegative. -/
def checkFrom (k₀ : M) (a : KeyTerm M) : List (KeyTerm M) → Bool
  | [] => a.check k₀
  | b :: l =>
    bif Nat.beq a.n b.n && decide (a.k = b.k) then checkFrom k₀ ⟨a.n, a.k, a.v + b.v⟩ l
    else a.check k₀ && checkFrom k₀ b l

/-- The collected coefficients of all keys other than k₀ are nonnegative. -/
def checkAll (k₀ : M) : List (KeyTerm M) → Bool
  | [] => true
  | a :: l => checkFrom k₀ a l

lemma nonneg_of_check {θ : M → ℝ} (hθ : ∀ k, 0 ≤ θ k) {k₀ : M} (h0 : θ k₀ = 0) {a : KeyTerm M}
    (h : a.check k₀ = true) : 0 ≤ a.v * θ a.k := by
  rw [check, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  rcases h with h | h
  · exact mul_nonneg (Int.cast_nonneg h) (hθ _)
  · rw [h, h0, mul_zero]

lemma eval_nonneg_of_checkFrom {θ : M → ℝ} (hθ : ∀ k, 0 ≤ θ k) {k₀ : M} (h0 : θ k₀ = 0)
    (a : KeyTerm M) (l : List (KeyTerm M)) (h : checkFrom k₀ a l = true) :
    0 ≤ a.v * θ a.k + eval θ l := by
  induction l generalizing a with
  | nil => rw [eval_nil, add_zero]; exact nonneg_of_check hθ h0 h
  | cons b l ih =>
    rw [checkFrom] at h
    rw [eval_cons]
    cases hab : Nat.beq a.n b.n && decide (a.k = b.k) with
    | true =>
      rw [hab, cond_true] at h
      have h1 := ih _ h
      rw [Bool.and_eq_true, decide_eq_true_eq] at hab
      have h2 : ((a.v + b.v : ℤ) : ℝ) * θ a.k = a.v * θ a.k + b.v * θ b.k := by
        rw [← hab.2]
        push_cast
        ring
      change 0 ≤ ((a.v + b.v : ℤ) : ℝ) * θ a.k + eval θ l at h1
      linarith
    | false =>
      rw [hab, cond_false, Bool.and_eq_true] at h
      exact add_nonneg (nonneg_of_check hθ h0 h.1) (ih _ h.2)

lemma eval_nonneg {θ : M → ℝ} (hθ : ∀ k, 0 ≤ θ k) {k₀ : M} (h0 : θ k₀ = 0) {l : List (KeyTerm M)}
    (h : checkAll k₀ l = true) : 0 ≤ eval θ l := by
  cases l with
  | nil => exact le_rfl
  | cons a l => exact eval_nonneg_of_checkFrom hθ h0 a l h

end KeyTerm

/-- An entry of a certificate: a key, its inverse, the coefficient d and a column of the matrix Q.
-/
structure CertificateEntry (M : Type*) where
  /-- The key. -/
  key : M
  /-- The inverse of the key. -/
  inv : M
  /-- The coefficient of the key in the Laplacian. -/
  d : ℤ
  /-- The column of the matrix of the certificate. -/
  col : List ℤ

section Certificate

variable {M : Type*} [DecidableEq M] (mul : M → M → M) (code : M → ℕ) (N e : ℤ)

/-- The coefficient of the inner product of the vectors of two entries. -/
def entryCoeff (x y : CertificateEntry M) : ℤ := N * (x.d * y.d) - dot x.col y.col

/-- The sum of the coefficients of the inner products of [an entry](hyp:x) with the entries of a
list. -/
def rowSum (x : CertificateEntry M) : List (CertificateEntry M) → ℤ
  | [] => 0
  | y :: ys => entryCoeff N x y + rowSum x ys

/-- The terms with the keys of the entries and with their inverses. -/
def linearTerms (n : ℕ) (L : List (CertificateEntry M)) : List (KeyTerm M) :=
  KeyTerm.merge
    (KeyTerm.sortWith (fun x ↦ [⟨code x.key, x.key, rowSum N x L - e * x.d⟩]) n L)
    (KeyTerm.sortWith (fun x ↦ [⟨code x.inv, x.inv, rowSum N x L - e * x.d⟩]) n L)

/-- The terms of the products of the inverse of [an entry](hyp:x) with all entries. -/
def productTerms (n : ℕ) (L : List (CertificateEntry M)) (x : CertificateEntry M) :
    List (KeyTerm M) :=
  KeyTerm.sortWith (fun y ↦ [⟨code (mul x.inv y.key), mul x.inv y.key, -entryCoeff N x y⟩]) n L

/-- The coefficients of a certificate with at most 2 ^ n entries. -/
def certificateTerms (n : ℕ) (L : List (CertificateEntry M)) : List (KeyTerm M) :=
  KeyTerm.merge (linearTerms code N e n L)
    (KeyTerm.sortWith (productTerms mul code N n L) n L)

variable {mul code N e}

omit [DecidableEq M] in
lemma rowSum_eq (x : CertificateEntry M) (ys : List (CertificateEntry M)) :
    (rowSum N x ys : ℝ) = (ys.map fun y ↦ (entryCoeff N x y : ℝ)).sum := by
  induction ys with
  | nil => simp [rowSum]
  | cons y ys ih => rw [rowSum, Int.cast_add, ih, List.map_cons, List.sum_cons]

omit [DecidableEq M] in
lemma eval_certificateTerms (θ : M → ℝ) (n : ℕ) (L : List (CertificateEntry M))
    (h : ∀ x ∈ L, θ x.inv = θ x.key) :
    KeyTerm.eval θ (certificateTerms mul code N e n L) = (L.map fun x ↦
      -(2 * e * x.d * θ x.key) + (L.map fun y ↦ (entryCoeff N x y : ℝ) *
        (2 * θ x.key - θ (mul x.inv y.key))).sum).sum := by
  rw [certificateTerms, KeyTerm.eval_merge, linearTerms, KeyTerm.eval_merge, KeyTerm.eval_sortWith,
    KeyTerm.eval_sortWith, KeyTerm.eval_sortWith, ← List.sum_map_add, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun x hx ↦ ?_)
  have h1 : (L.map fun y ↦ (entryCoeff N x y : ℝ) * (2 * θ x.key - θ (mul x.inv y.key))).sum =
      rowSum N x L * (2 * θ x.key) +
        (L.map fun y ↦ -(entryCoeff N x y : ℝ) * θ (mul x.inv y.key)).sum := by
    rw [rowSum_eq, ← List.sum_map_mul_right, ← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left fun y _ ↦ by ring)
  have h2 : KeyTerm.eval θ (productTerms mul code N n L x) =
      (L.map fun y ↦ -(entryCoeff N x y : ℝ) * θ (mul x.inv y.key)).sum := by
    rw [productTerms, KeyTerm.eval_sortWith]
    refine congrArg List.sum (List.map_congr_left fun y _ ↦ ?_)
    rw [KeyTerm.eval_cons, KeyTerm.eval_nil, add_zero, Int.cast_neg]
  rw [h1, h2, KeyTerm.eval_cons, KeyTerm.eval_cons, KeyTerm.eval_nil, add_zero, add_zero, h x hx]
  push_cast
  ring

/-- **Correctness of certificates**: let [the inner products of the vectors be given by the numbers
θ(k)](hyp:hu), where [θ is nonnegative](hyp:hθ), [zero at k₀](hyp:h0) and [takes the same value at
an entry's key and its inverse](hyp:hinv). If [the computed coefficients are nonnegative](hyp:h),
then [e Σ d(x) θ(x) ≤ N ‖Σ d(x) u(x)‖²](goal). -/
theorem le_of_certificate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {θ : M → ℝ}
    (hθ : ∀ k, 0 ≤ θ k) {k₀ : M} (h0 : θ k₀ = 0) (L : List (CertificateEntry M)) (u : M → E)
    (hu : ∀ x ∈ L, ∀ y ∈ L, 2 * (⟪u x.key, u y.key⟫_ℂ).re =
      θ x.key + θ y.key - θ (mul x.inv y.key))
    (hinv : ∀ x ∈ L, θ x.inv = θ x.key) {n : ℕ}
    (h : KeyTerm.checkAll k₀ (certificateTerms mul code N e n L) = true) :
    e * (L.map fun x ↦ (x.d : ℝ) * θ x.key).sum ≤
      N * ‖(L.map fun x ↦ (x.d : ℂ) • u x.key).sum‖ ^ 2 := by
  have h1 := KeyTerm.eval_nonneg hθ h0 h
  rw [eval_certificateTerms θ n L hinv] at h1
  let I : Fin L.length → CertificateEntry M := fun i ↦ L[i.1]
  have hs1 : ∀ f : CertificateEntry M → ℝ, (L.map f).sum = ∑ i, f (I i) :=
    fun f ↦ (Fin.sum_univ_fun_getElem L f).symm
  have hs2 : ∀ f : CertificateEntry M → E, (L.map f).sum = ∑ i, f (I i) :=
    fun f ↦ (Fin.sum_univ_fun_getElem L f).symm
  have hI : ∀ i, I i ∈ L := fun i ↦ List.getElem_mem _
  let G : Fin L.length → Fin L.length → ℝ := fun i j ↦ (⟪u (I i).key, u (I j).key⟫_ℂ).re
  have h2 : ∀ i j, θ (mul (I i).inv (I j).key) = θ (I i).key + θ (I j).key - 2 * G i j :=
    fun i j ↦ by linarith [hu _ (hI i) _ (hI j)]
  let R : Fin L.length → Fin L.length → ℝ := fun i j ↦
    N * ((I i).d * (I j).d) - dot (I i).col (I j).col
  have hR : ∀ i j, R i j = R j i := fun i j ↦ by
    change (N * ((I i).d * (I j).d) - dot (I i).col (I j).col : ℝ) =
      N * ((I j).d * (I i).d) - dot (I j).col (I i).col
    rw [dot_comm, mul_comm ((I i).d : ℝ)]
  have h3 : ∑ i, ∑ j, R i j * (2 * θ (I i).key - θ (mul (I i).inv (I j).key)) =
      2 * ∑ i, ∑ j, R i j * G i j := by
    have h4 : ∑ i, ∑ j, R i j * θ (I i).key = ∑ i, ∑ j, R i j * θ (I j).key := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hR]
    have h5 : ∑ i, ∑ j, R i j * (2 * θ (I i).key - θ (mul (I i).inv (I j).key)) =
        ∑ i, ∑ j, R i j * θ (I i).key - ∑ i, ∑ j, R i j * θ (I j).key +
          2 * ∑ i, ∑ j, R i j * G i j := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [h2]
      ring
    rw [h5, h4, sub_self, zero_add]
  have h6 : ∑ i, ∑ j, R i j * G i j = N * ‖∑ i, ((I i).d : ℂ) • u (I i).key‖ ^ 2 -
      ∑ i, ∑ j, (dot (I i).col (I j).col : ℝ) * G i j := by
    have h7 := sum_sum_mul_inner (fun i ↦ ((I i).d : ℝ)) fun i ↦ u (I i).key
    simp only [Complex.ofReal_intCast] at h7
    rw [← h7, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (N * ((I i).d * (I j).d) - dot (I i).col (I j).col : ℝ) * G i j =
      N * ((I i).d * (I j).d * G i j) - _
    ring
  have h8 : 0 ≤ ∑ i, ∑ j, (dot (I i).col (I j).col : ℝ) * G i j := by
    convert sum_sum_dot_mul_inner_nonneg (fun i ↦ u (I i).key)
      (∑ i, (I i).col.length) (fun i ↦ (I i).col)
      (fun i ↦ Finset.single_le_sum (f := fun i ↦ (I i).col.length) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i))
  have h9 : 0 ≤ -(2 * (e * ∑ i, ((I i).d : ℝ) * θ (I i).key)) +
      ∑ i, ∑ j, R i j * (2 * θ (I i).key - θ (mul (I i).inv (I j).key)) := by
    refine h1.trans_eq ?_
    rw [hs1, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hs1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [entryCoeff]
      push_cast
      rfl
  rw [hs1, hs2]
  rw [h3, h6] at h9
  linarith

end Certificate

end Toolkit.Foundations.Operator.PropertyT
