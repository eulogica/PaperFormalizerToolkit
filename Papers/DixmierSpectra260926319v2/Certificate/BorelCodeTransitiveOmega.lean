module

public import Papers.DixmierSpectra260926319v2.Helpers.MembershipModel
public import Mathlib.SetTheory.ZFC.Basic

/-!
# Standard natural numbers and graphs in transitive carriers

The natural-number sort is the von Neumann `omega` of Mathlib's set
universe. A transitive carrier containing that set contains exactly
its displayed natural numbers as members of `omega`.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Papers.DixmierSpectra260926319v2.ModelTheory

universe u

/-- The finite von Neumann ordinal for the external natural number. -/
def setNumeral (n : ℕ) : ZFSet.{u} :=
  ZFSet.mk (PSet.ofNat n)

@[simp] theorem setNumeral_zero : setNumeral.{u} 0 = ∅ := rfl

@[simp] theorem setNumeral_succ (n : ℕ) :
    setNumeral.{u} (n + 1) = insert (setNumeral n) (setNumeral n) := rfl

theorem setNumeral_mem_of_lt {m n : ℕ} (h : m < n) :
    setNumeral.{u} m ∈ setNumeral n := by
  induction n with
  | zero => exact (Nat.not_lt_zero m h).elim
  | succ n ih =>
      rw [setNumeral_succ, ZFSet.mem_insert_iff]
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | he
      · exact Or.inr (ih hlt)
      · exact Or.inl (congrArg setNumeral he)

theorem setNumeral_injective : Function.Injective (setNumeral.{u}) := by
  intro m n he
  rcases lt_trichotomy m n with h | h | h
  · have hMem := setNumeral_mem_of_lt.{u} h
    rw [he] at hMem
    exact (ZFSet.mem_irrefl _ hMem).elim
  · exact h
  · have hMem := setNumeral_mem_of_lt.{u} h
    rw [he] at hMem
    exact (ZFSet.mem_irrefl _ hMem).elim

@[simp] theorem setNumeral_mem_iff {m n : ℕ} :
    setNumeral.{u} m ∈ setNumeral n ↔ m < n := by
  induction n with
  | zero => simp [setNumeral_zero, ZFSet.notMem_empty]
  | succ n ih =>
      rw [setNumeral_succ, ZFSet.mem_insert_iff, ih, setNumeral_injective.eq_iff]
      exact or_comm.trans Nat.lt_succ_iff_lt_or_eq.symm

theorem mem_setOmega_iff (x : ZFSet.{u}) :
    x ∈ ZFSet.omega ↔ ∃ n : ℕ, setNumeral.{u} n = x := by
  induction x using Quotient.inductionOn with
  | _ x =>
      change (∃ n : ULift.{u} ℕ, PSet.Equiv x (PSet.ofNat n.down)) ↔
        ∃ n : ℕ, setNumeral.{u} n = ZFSet.mk x
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n.down, ZFSet.sound hn.symm⟩
      · rintro ⟨n, hn⟩
        exact ⟨⟨n⟩, (ZFSet.exact hn).symm⟩

/-- The induced membership structure on a carrier of actual ZF sets. -/
def setMembershipModel (carrier : Set ZFSet.{u}) : MembershipModel.{u + 1} :=
  ⟨carrier, fun x y => x.val ∈ y.val⟩

/-- A standard natural-number sort inside a membership structure. -/
structure StandardOmega (M : MembershipModel.{u}) where
  omega : M.Carrier
  numeral : ℕ → M.Carrier
  numeral_mem : ∀ n, M.mem (numeral n) omega
  numeral_injective : Function.Injective numeral
  covers_omega : ∀ x, M.mem x omega → ∃ n, numeral n = x
  numeral_mem_iff : ∀ m n, M.mem (numeral m) (numeral n) ↔ m < n

namespace StandardOmega

variable {M : MembershipModel.{u}}

abbrev Numbers (N : StandardOmega M) := {x : M.Carrier // M.mem x N.omega}

def fromNat (N : StandardOmega M) (n : ℕ) : N.Numbers :=
  ⟨N.numeral n, N.numeral_mem n⟩

/-- The members of the designated omega correspond exactly to the naturals. -/
noncomputable def numberEquiv (N : StandardOmega M) : ℕ ≃ N.Numbers :=
  Equiv.ofBijective N.fromNat
    ⟨fun _ _ h => N.numeral_injective (congrArg Subtype.val h),
      fun x => by
        obtain ⟨n, hn⟩ := N.covers_omega x.val x.property
        exact ⟨n, Subtype.ext hn⟩⟩

@[simp] theorem numberEquiv_val (N : StandardOmega M) (n : ℕ) :
    (N.numberEquiv n).val = N.numeral n := rfl

end StandardOmega

/-- Every transitive carrier containing the actual omega has its standard
natural-number sort. -/
def standardOmegaOfTransitive (carrier : Set ZFSet.{u})
    (hTrans : ∀ ⦃x y : ZFSet.{u}⦄, y ∈ carrier → x ∈ y → x ∈ carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) : StandardOmega (setMembershipModel carrier) where
  omega := ⟨ZFSet.omega, hOmega⟩
  numeral := fun n =>
    ⟨setNumeral n, hTrans hOmega ((mem_setOmega_iff _).mpr ⟨n, rfl⟩)⟩
  numeral_mem := fun n => (mem_setOmega_iff _).mpr ⟨n, rfl⟩
  numeral_injective := fun _ _ h => setNumeral_injective (congrArg Subtype.val h)
  covers_omega := fun x h => by
    obtain ⟨n, hn⟩ := (mem_setOmega_iff x.val).mp h
    exact ⟨n, Subtype.ext hn⟩
  numeral_mem_iff := fun _ _ => setNumeral_mem_iff

/-- The actual set graph of a function on natural numbers. -/
noncomputable def unarySetGraph (f : ℕ → ℕ) : ZFSet.{u} :=
  ZFSet.range (fun n : ℕ => ZFSet.pair (setNumeral n) (setNumeral (f n)))

/-- The actual set graph of a two-variable function on natural numbers. -/
noncomputable def binarySetGraph (f : ℕ → ℕ → ℕ) : ZFSet.{u} :=
  ZFSet.range (fun p : ℕ × ℕ =>
    ZFSet.pair (ZFSet.pair (setNumeral p.1) (setNumeral p.2)) (setNumeral (f p.1 p.2)))

theorem mem_unarySetGraph_iff (f : ℕ → ℕ) (i j : ℕ) :
    ZFSet.pair (setNumeral.{u} i) (setNumeral j) ∈ unarySetGraph f ↔ f i = j := by
  rw [unarySetGraph, ZFSet.mem_range]
  simp only [ZFSet.pair_inj, setNumeral_injective.eq_iff]
  constructor
  · rintro ⟨n, rfl, h⟩
    exact h
  · intro h
    exact ⟨i, rfl, h⟩

theorem mem_binarySetGraph_iff (f : ℕ → ℕ → ℕ) (i j k : ℕ) :
    ZFSet.pair (ZFSet.pair (setNumeral.{u} i) (setNumeral j)) (setNumeral k) ∈
      binarySetGraph f ↔ f i j = k := by
  rw [binarySetGraph, ZFSet.mem_range]
  simp only [ZFSet.pair_inj, setNumeral_injective.eq_iff]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨rfl, rfl⟩, h⟩
    exact h
  · intro h
    exact ⟨(i, j), ⟨rfl, rfl⟩, h⟩

/-- A real is uniquely determined by its set graph on omega. -/
theorem unarySetGraph_injective : Function.Injective (unarySetGraph.{u}) := by
  intro f g he
  funext n
  have hEntry := (mem_unarySetGraph_iff.{u} f n (f n)).mpr rfl
  rw [he] at hEntry
  exact ((mem_unarySetGraph_iff g n (f n)).mp hEntry).symm

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
