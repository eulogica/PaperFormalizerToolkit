/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fin.Basic
import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.Data.Finsupp.Multiset

/-!
# Basic lemmas for symmetric powers

This file records small API extensions for Mathlib's symmetric powers, and the map
`Sym.ofFn` reading an ordered `n`-tuple `f : Fin n → α` as an unordered one.

`ofFn` presents `Sym α n` as a quotient of `Fin n → α`: it is surjective, and its fibres are the
orbits of the permutation action, by `Sym.ofFn_eq_ofFn_iff`. Nothing here is topological;
`TauCeti/Topology/Sym/Basic.lean` uses this to give `Sym α n` the quotient topology coinduced along
`ofFn`.

## Main declarations

* `Sym.ofFn`: the ordered tuple `f : Fin n → α` read as a point of `Sym α n`, and
  `Sym.ofFn_surjective`, that every unordered tuple arises this way.
* `Sym.map_ofFn`, `Sym.map_comp_ofFn` and `Sym.ofFn_fin_append`: `ofFn` intertwines
  postcomposition with `Sym.map`, and concatenation of ordered tuples with `Sym.append`.
* `Sym.ofFn_eq_ofFn_iff`: two ordered tuples have the same underlying unordered tuple exactly when
  one is a reindexing of the other by a permutation.
* `Sym.count_coe_ofFn`: the multiplicity of a value in an unordered tuple is the number of entries
  of the ordered tuple taking that value.
* `Sym.sum_single_eq_sum_single_iff`: two ordered tuples have the same letter counts
  `∑ₜ single (f t) 1` exactly when they have the same underlying unordered tuple.
* `Sym.basepointDivisor` is the set of unordered tuples containing a fixed point;
  `Sym.range_cons` identifies it with the range of adjoining that point.
* `TauCeti.symFinTwoEquiv`: an unordered `d`-tuple over `Fin 2` is determined by how many of its
  entries are `0`, so there are `d + 1` of them.
-/

public section

namespace Sym

variable {X Y : Type*} {d e : ℕ}

/-- [Applying a function to a concatenation of two unordered tuples gives the same unordered
tuple as applying it to each tuple separately and then concatenating the results](goal). -/
@[simp]
theorem map_append (f : X → Y) (s : Sym X d) (t : Sym X e) :
    Sym.map f (s.append t) = (Sym.map f s).append (Sym.map f t) :=
  Subtype.ext <| by simp [Multiset.map_add]

variable {α β : Type*} {m n : ℕ}

/-! ### Ordered tuples as unordered ones -/

/-- From [an ordered tuple with n entries](hyp:f), form [the unordered tuple with the same
entries and multiplicities](goal).

This is Mathlib's quotient map `Sym.ofVector` precomposed with `List.Vector.ofFn`; the `Fin n → α`
form is the one that carries a product topology, so it is the map that `Sym α n` carries the
quotient topology along in `TauCeti/Topology/Sym/Basic.lean`. -/
def ofFn (f : Fin n → α) : Sym α n :=
  Sym.ofVector (List.Vector.ofFn f)

/-- [The multiset underlying the unordered tuple obtained from an ordered tuple is the multiset
of that ordered tuple's entries](goal). -/
@[simp]
theorem coe_ofFn (f : Fin n → α) : (ofFn f : Multiset α) = ↑(List.ofFn f) :=
  congrArg _ (List.Vector.toList_ofFn f)

/-- [The multiplicity of a value in the unordered tuple obtained from an ordered tuple equals
the number of positions in the ordered tuple holding that value](goal). -/
theorem count_coe_ofFn [DecidableEq α] (f : Fin n → α) (a : α) :
    Multiset.count a (ofFn f : Multiset α) = (Finset.univ.filter fun i => f i = a).card := by
  have hfin : (↑(List.finRange n) : Multiset (Fin n)) = Finset.univ.val := by
    ext i
    simp
  rw [coe_ofFn, List.ofFn_eq_map]
  change Multiset.count a ((↑(List.finRange n) : Multiset (Fin n)).map f) = _
  rw [Multiset.count_map, hfin]
  simp only [Finset.card, Finset.filter_val, eq_comm]

/-- [A value belongs to the unordered tuple obtained from an ordered tuple if and only if some
position in the ordered tuple holds that value](goal). -/
@[simp]
theorem mem_ofFn {a : α} {f : Fin n → α} : a ∈ ofFn f ↔ ∃ i, f i = a := by
  rw [← Sym.mem_coe, coe_ofFn]
  simp

/-- [Every unordered tuple with n entries is obtained by forgetting the order of some ordered
tuple with n entries](goal). -/
theorem ofFn_surjective : Function.Surjective (ofFn : (Fin n → α) → Sym α n) := by
  rintro ⟨s, hs⟩
  obtain ⟨l, rfl⟩ : ∃ l : List α, (l : Multiset α) = s := ⟨s.toList, s.coe_toList⟩
  obtain rfl : l.length = n := by simpa using hs
  exact ⟨l.get, Subtype.ext (by simp)⟩

/-- [Forgetting the order after prepending a value to an ordered tuple gives the same result as
adjoining that value to the unordered tuple obtained from the original tuple](goal). -/
@[simp]
theorem ofFn_cons (a : α) (f : Fin n → α) : ofFn (Fin.cons a f) = a ::ₛ ofFn f :=
  Subtype.ext <| by simp [Sym.coe_cons, List.ofFn_succ]

/-- [Applying a function to the unordered tuple obtained from an ordered tuple gives the same
result as applying the function to each ordered entry and then forgetting the order](goal). -/
@[simp]
theorem map_ofFn (f : α → β) (g : Fin n → α) : Sym.map f (ofFn g) = ofFn (f ∘ g) :=
  Sym.coe_injective <| by simp [Sym.coe_map]

-- keep: Preserve map_comp_ofFn as public API of the recorded TauCeti proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- [The operation that first forgets the order of a tuple and then applies a function to its
entries equals the operation that first applies the function at each position and then forgets
the order](goal). -/
theorem map_comp_ofFn (f : α → β) :
    (Sym.map f : Sym α n → Sym β n) ∘ ofFn = ofFn ∘ Pi.map fun _ : Fin n => f :=
  funext (map_ofFn f)

-- keep: Preserve mem_range_map as public API of the recorded TauCeti proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- [An unordered tuple is obtained by applying a function to some unordered tuple if and only
if every value in it lies in the range of that function](goal). -/
theorem mem_range_map (f : α → β) {w : Sym β n} :
    w ∈ Set.range (Sym.map f) ↔ ∀ b ∈ w, b ∈ Set.range f := by
  refine ⟨?_, fun hw => ?_⟩
  · rintro ⟨s, rfl⟩ b hb
    obtain ⟨a, -, rfl⟩ := Sym.mem_map.1 hb
    exact Set.mem_range_self a
  · choose g hg using fun b : {b // b ∈ w} => hw b b.2
    exact ⟨Sym.map g w.attach,
      (Sym.map_map _ _ _).trans ((Sym.map_congr fun b _ => hg b).trans w.attach_map_coe)⟩

/-- [Forgetting the order of the concatenation of two ordered tuples gives the same result as
concatenating their corresponding unordered tuples](goal). -/
@[simp]
theorem ofFn_fin_append (f : Fin m → α) (g : Fin n → α) :
    ofFn (Fin.append f g) = (ofFn f).append (ofFn g) :=
  Sym.coe_injective <| by simp [Sym.coe_append, List.ofFn_fin_append]

/-! ### The fibres of the quotient map -/

/-- [Reindexing an ordered tuple by a permutation of its positions leaves its corresponding
unordered tuple unchanged](goal). -/
theorem ofFn_comp_perm (σ : Equiv.Perm (Fin n)) (f : Fin n → α) : ofFn (f ∘ σ) = ofFn f :=
  Sym.coe_injective <| by simpa using Multiset.coe_eq_coe.2 (σ.ofFn_comp_perm f)

/-- [Two ordered tuples give the same unordered tuple if and only if there is a permutation of
positions that reindexes the first ordered tuple into the second](goal). -/
theorem ofFn_eq_ofFn_iff {f g : Fin n → α} :
    ofFn f = ofFn g ↔ ∃ σ : Equiv.Perm (Fin n), f ∘ σ = g := by
  classical
  refine ⟨fun h => ?_, ?_⟩
  · -- the two tuples take each value the same number of times, so their fibres are equinumerous
    have hcard : ∀ c : α, Fintype.card {i // g i = c} = Fintype.card {i // f i = c} := fun c => by
      rw [Fintype.card_subtype, Fintype.card_subtype, ← count_coe_ofFn g c, ← count_coe_ofFn f c, h]
    exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hcard c),
      funext fun i => Equiv.ofFiberEquiv_map _ i⟩
  · rintro ⟨σ, rfl⟩
    exact (ofFn_comp_perm σ f).symm

/-! ### Letter counts -/

-- keep: Preserve sum_single_eq_sum_single_iff as public API of the recorded TauCeti proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- [The sums that assign one unit to the value at each position of two ordered tuples are equal
if and only if the tuples give the same unordered tuple](goal). -/
theorem sum_single_eq_sum_single_iff {f g : Fin n → α} :
    (∑ t, Finsupp.single (f t) 1 : α →₀ ℕ) = ∑ t, Finsupp.single (g t) 1 ↔ ofFn f = ofFn g := by
  classical
  refine ⟨fun h => Sym.coe_injective (Multiset.ext.mpr fun a => ?_),
    fun h => Finsupp.ext fun a => ?_⟩
  · simpa only [count_coe_ofFn, Finsupp.sum_single_one_apply] using DFunLike.congr_fun h a
  · simpa only [count_coe_ofFn, Finsupp.sum_single_one_apply] using
      congrArg (fun s : Sym α n => Multiset.count a (s : Multiset α)) h

/-! ### Adjoining a fixed point -/

/-- For [a fixed value](hyp:a), define [the set of unordered tuples with n entries that contain
that value](goal). -/
def basepointDivisor (a : α) : Set (Sym α n) := {s | a ∈ s}

/-- [An unordered tuple belongs to the set of tuples containing a fixed value if and only if
that value is an entry of the tuple](goal). -/
@[simp]
theorem mem_basepointDivisor {a : α} {s : Sym α n} :
    s ∈ basepointDivisor a ↔ a ∈ s := Iff.rfl

/-- [The set of unordered tuples of length zero containing a given value is empty](goal). -/
@[simp]
theorem basepointDivisor_zero (a : α) : (basepointDivisor a : Set (Sym α 0)) = ∅ :=
  Set.eq_empty_of_forall_notMem fun s => by simp [Sym.eq_nil_of_card_zero s]

/-- [The range of adjoining a fixed value to unordered tuples of length n is exactly the set of
unordered tuples of length n + 1 that contain that value](goal). -/
@[simp]
theorem range_cons (a : α) :
    Set.range (Sym.cons a : Sym α n → Sym α (n + 1)) = basepointDivisor a := by
  ext s
  exact ⟨fun ⟨t, ht⟩ => ht ▸ Sym.mem_cons_self a t,
    fun hs => (Sym.exists_cons_of_mem hs).imp fun _ => Eq.symm⟩

end Sym

namespace TauCeti

/-! ### Unordered tuples over a two-element type -/

/-- For [a nonnegative integer d specifying the number of entries](hyp:d), define [a bijection
between unordered tuples of zeros and ones with d entries and the integers from zero through d,
given by counting the zeros](goal). -/
noncomputable def symFinTwoEquiv (d : ℕ) : Sym (Fin 2) d ≃ Fin (d + 1) :=
  (Sym.equivNatSumOfFintype (Fin 2) d).trans <|
    ((finTwoArrowEquiv ℕ).subtypeEquiv fun _ => by
      simp [Fin.sum_univ_two, Finset.mem_antidiagonal]).trans
        (Finset.Nat.antidiagonalEquivFin d)

/-- [The integer assigned to an unordered tuple of zeros and ones by the counting bijection
equals the multiplicity of zero in that tuple](goal). -/
@[simp]
theorem coe_symFinTwoEquiv_apply (d : ℕ) (s : Sym (Fin 2) d) :
    (symFinTwoEquiv d s : ℕ) = Multiset.count 0 (s : Multiset (Fin 2)) := (rfl)

/-- [The unordered tuple assigned to an integer i between zero and d by the inverse counting
bijection consists of i copies of zero and d minus i copies of one](goal). -/
@[simp]
theorem coe_symFinTwoEquiv_symm_apply (d : ℕ) (i : Fin (d + 1)) :
    (((symFinTwoEquiv d).symm i : Sym (Fin 2) d) : Multiset (Fin 2))
      = Multiset.replicate (i : ℕ) 0 + Multiset.replicate (d - (i : ℕ)) 1 := by
  simp [symFinTwoEquiv, Fin.sum_univ_two, Multiset.nsmul_singleton]

end TauCeti
