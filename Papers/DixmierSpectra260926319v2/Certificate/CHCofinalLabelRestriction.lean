module

public import Papers.DixmierSpectra260926319v2.Certificate.CHCountableLabelPaths
import Mathlib.Tactic

/-!
# Restricting compatible label paths to a cofinal sequence

An ordered history of measurable bonding maps induces a measurable
restriction from full compatible paths to any increasing cofinal subsequence.
The selected coordinates determine the full path, and the same factor laws
show that a representative realizing those coordinates realizes every one.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory

variable {T : ℕ → Type*} [∀ n, MeasurableSpace (T n)] [∀ n, StandardBorelSpace (T n)]

/-- Adjacent bonds together with the ordered composite bonds from a history.
`composite_step` is the composition law supplied by the old history: a map
to stage `m` from stage `n + 1` is the map from `n` to `m` after the adjacent
map from `n + 1` to `n`. -/
structure CHLabelBondHistory where
  adjacent : ∀ n, T (n + 1) → T n
  composite : ∀ m n, m ≤ n → T n → T m
  measurable_adjacent : ∀ n, Measurable (adjacent n)
  measurable_composite : ∀ m n (h : m ≤ n), Measurable (composite m n h)
  composite_refl : ∀ n (x : T n), composite n n (Nat.le_refl n) x = x
  composite_step : ∀ m n (hmn : m ≤ n) (x : T (n + 1)),
    composite m (n + 1) (hmn.trans (Nat.le_succ n)) x =
      composite m n hmn (adjacent n x)

/-- Adjacent compatibility implies compatibility with every ordered
composite bond in the history. -/
theorem compatibleLabelPath_composite (S : CHLabelBondHistory (T := T))
    (x : CompatibleLabelPath S.adjacent) (m n : ℕ) (h : m ≤ n) :
    S.composite m n h (x.val n) = x.val m := by
  induction n generalizing m with
  | zero =>
      have hm : m = 0 := by omega
      subst m
      simpa using S.composite_refl 0 (x.val 0)
  | succ n ih =>
      by_cases hEq : m = n + 1
      · subst m
        simpa using S.composite_refl (n + 1) (x.val (n + 1))
      · have hmn : m ≤ n := by omega
        rw [S.composite_step m n hmn (x.val (n + 1))]
        rw [x.property n]
        exact ih m hmn

/-- The composite bond between successive terms of a cofinal subsequence. -/
def cofinalLabelPathBond (S : CHLabelBondHistory (T := T))
    (k : ℕ → ℕ) (hk : StrictMono k) (n : ℕ) : T (k (n + 1)) → T (k n) :=
  S.composite (k n) (k (n + 1))
    (Nat.le_of_lt (hk (Nat.lt_succ_self n)))

theorem measurable_cofinalLabelPathBond (S : CHLabelBondHistory (T := T))
    (k : ℕ → ℕ) (hk : StrictMono k) (n : ℕ) :
    Measurable (cofinalLabelPathBond S k hk n) :=
  S.measurable_composite (k n) (k (n + 1))
    (Nat.le_of_lt (hk (Nat.lt_succ_self n)))

/-- Restriction of a compatible path to the selected coordinates. -/
def cofinalCompatibleLabelRestriction (S : CHLabelBondHistory (T := T))
    (k : ℕ → ℕ) (hk : StrictMono k)
    (x : CompatibleLabelPath S.adjacent) :
    CompatibleLabelPath (T := fun n => T (k n)) (cofinalLabelPathBond S k hk) :=
  ⟨fun n ↦ x.val (k n), fun n =>
    compatibleLabelPath_composite S x (k n) (k (n + 1))
      (Nat.le_of_lt (hk (Nat.lt_succ_self n)))⟩

theorem measurable_cofinalCompatibleLabelRestriction
    (S : CHLabelBondHistory (T := T)) (k : ℕ → ℕ) (hk : StrictMono k) :
    Measurable (cofinalCompatibleLabelRestriction S k hk) := by
  have hRaw : Measurable
      (fun x : CompatibleLabelPath S.adjacent ↦ fun n ↦ x.val (k n)) := by
    apply measurable_pi_lambda
    intro n
    exact (measurable_pi_apply (k n)).comp measurable_subtype_coe
  unfold cofinalCompatibleLabelRestriction
  exact hRaw.subtype_mk (h := fun x n =>
    compatibleLabelPath_composite S x (k n) (k (n + 1))
      (Nat.le_of_lt (hk (Nat.lt_succ_self n))))

/-- A cofinal restriction is injective: every omitted coordinate is recovered
by the ordered composite map from any later selected coordinate. -/
theorem injective_cofinalCompatibleLabelRestriction
    (S : CHLabelBondHistory (T := T)) (k : ℕ → ℕ) (hk : StrictMono k)
    (hCofinal : ∀ m, ∃ n, m ≤ k n) :
    Function.Injective (cofinalCompatibleLabelRestriction S k hk) := by
  intro x y hxy
  apply Subtype.ext
  funext m
  obtain ⟨n, hmn⟩ := hCofinal m
  have hSelected : x.val (k n) = y.val (k n) :=
    congrFun (congrArg Subtype.val hxy) n
  calc
    x.val m = S.composite m (k n) hmn (x.val (k n)) :=
      (compatibleLabelPath_composite S x m (k n) hmn).symm
    _ = S.composite m (k n) hmn (y.val (k n)) := congrArg _ hSelected
    _ = y.val m := compatibleLabelPath_composite S y m (k n) hmn

/-- If a representative's labels factor through every old-history bond,
agreement with a compatible path on a cofinal subsequence forces agreement
at every stage. This is the coordinate step used to recover intervening
artificial stages from the actual active subsequence. -/
theorem representative_realizes_cofinal_path
    (S : CHLabelBondHistory (T := T))
    (k : ℕ → ℕ) (hk : StrictMono k) (hCofinal : ∀ m, ∃ n, m ≤ k n)
    {Q : Type*} (q : Q) (label : ∀ n, Q → T n)
    (hFactor : ∀ m n (h : m ≤ n),
      S.composite m n h (label n q) = label m q)
    (x : CompatibleLabelPath S.adjacent)
    (hSelected : ∀ n, label (k n) q = x.val (k n)) :
    ∀ m, label m q = x.val m := by
  intro m
  obtain ⟨n, hmn⟩ := hCofinal m
  calc
    label m q = S.composite m (k n) hmn (label (k n) q) :=
      (hFactor m (k n) hmn).symm
    _ = S.composite m (k n) hmn (x.val (k n)) := congrArg _ (hSelected n)
    _ = x.val m := compatibleLabelPath_composite S x m (k n) hmn

/-- The path space on the cofinal subsequence is standard Borel. -/
theorem standardBorelSpace_cofinalCompatibleLabelPath
    (S : CHLabelBondHistory (T := T)) (k : ℕ → ℕ) (hk : StrictMono k) :
    StandardBorelSpace (CompatibleLabelPath (T := fun n => T (k n)) (cofinalLabelPathBond S k hk)) :=
  standardBorelSpace_compatibleLabelPath (T := fun n => T (k n)) (cofinalLabelPathBond S k hk)
    (measurable_cofinalLabelPathBond S k hk)

end Papers.DixmierSpectra260926319v2.Certificate
