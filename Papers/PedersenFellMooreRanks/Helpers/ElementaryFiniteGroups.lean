module
public import Papers.PedersenFellMooreRanks.Helpers.Semidirect
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Topology.Instances.ZMod

/-!
# The finite cyclic permutation factors
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


/-- [The cyclic group of residues modulo k acts by group automorphisms on binary-valued
functions on those residues, with a shift s sending the value at i to the original value
at i plus s](goal). -/
lemma gammaAction_exists (k : ℕ) :
    ∃ a : Multiplicative (ZMod k) →* MulAut (Multiplicative (ZMod k → ZMod 2)),
      ∀ s n i, (a s n).toAdd i = n.toAdd (i + s.toAdd) := by
  let a : Multiplicative (ZMod k) →* MulAut (Multiplicative (ZMod k → ZMod 2)) := {
    toFun := fun s => {
      toFun := fun n => Multiplicative.ofAdd (fun i => n.toAdd (i + s.toAdd))
      invFun := fun n => Multiplicative.ofAdd (fun i => n.toAdd (i - s.toAdd))
      left_inv := by
        intro n
        ext i
        simp [add_assoc]
      right_inv := by
        intro n
        ext i
        simp [add_assoc]
      map_mul' := by
        intro n m
        ext i
        rfl
    }
    map_one' := by
      ext n i
      simp
    map_mul' := by
      intro s t
      ext n i
      simp [add_assoc]
  }
  exact ⟨a, fun s n i => rfl⟩
/-- For [a natural number k](hyp:k), the [cyclic shift action](goal) is a chosen action
of the residues modulo k on binary-valued functions on those residues, where a shift s
replaces the value at i by the original value at i plus s. -/
noncomputable def gammaAction (k : ℕ) := Classical.choose (gammaAction_exists k)

-- @node: def:gamma
/-- For [a natural number k](hyp:k) [at least one](hyp:_hk), the [group Gamma k](goal)
is the semidirect product of binary-valued functions on the residues modulo k with the
cyclic group of those residues, acting by cyclic shifts. -/
noncomputable def gammaGroup (k : ℕ) (_hk : 1 ≤ k) :=
  SemidirectProduct (Multiplicative (ZMod k → ZMod 2)) (Multiplicative (ZMod k)) (gammaAction k)
  -- @realizes \Gamma_k(actual cyclic permutation semidirect product)

/-- For [a natural number k](hyp:k) [at least one](hyp:hk), the [group structure on
Gamma k](goal) is inherited from its cyclic-shift semidirect product. -/
noncomputable instance gammaGroupGroup (k : ℕ) (hk : 1 ≤ k) : Group (gammaGroup k hk) :=
  inferInstanceAs (Group (SemidirectProduct _ _ (gammaAction k)))
/-- For [a natural number k](hyp:k) [at least one](hyp:hk), the [topology on Gamma k](goal)
is the discrete topology, in which every subset is open. -/
instance gammaGroupTopology (k : ℕ) (hk : 1 ≤ k) : TopologicalSpace (gammaGroup k hk) := ⊥
/-- If [k is at least one](hyp:hk), then [Gamma k has the discrete topology](goal). -/
lemma gammaGroup_discrete (k : ℕ) (hk : 1 ≤ k) : DiscreteTopology (gammaGroup k hk) :=
  discreteTopology_bot (gammaGroup k hk)
/-- For [a natural number k](hyp:k) [at least one](hyp:hk), the [discreteness certificate
for Gamma k](goal) records that every subset is open. -/
instance gammaGroupDiscrete (k : ℕ) (hk : 1 ≤ k) : DiscreteTopology (gammaGroup k hk) :=
  gammaGroup_discrete k hk
/-- If [k is at least one](hyp:hk), then [Gamma k has finitely many elements](goal). -/
lemma gammaGroup_finite (k : ℕ) (hk : 1 ≤ k) : Finite (gammaGroup k hk) := by
  classical
  have hk0 : k ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hk)
  let : NeZero k := ⟨hk0⟩
  let : Fintype (Multiplicative (ZMod k → ZMod 2)) := inferInstance
  let : Fintype (Multiplicative (ZMod k)) := inferInstance
  let : Fintype (gammaGroup k hk) := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
  exact Finite.of_fintype (gammaGroup k hk)
/-- For [a natural number k](hyp:k) [at least one](hyp:hk), the [finiteness certificate
for Gamma k](goal) records that its set of elements is finite. -/
instance gammaGroupFinite (k : ℕ) (hk : 1 ≤ k) : Finite (gammaGroup k hk) := gammaGroup_finite k hk


end Papers.PedersenFellMooreRanks
