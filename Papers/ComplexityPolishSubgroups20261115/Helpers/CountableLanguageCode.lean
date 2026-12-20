module

public import Mathlib.ModelTheory.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Topology.Order

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures

open FirstOrder TopologicalSpace

/-- A structure on ℕ is coded by the discrete coordinate of each interpretation
at each symbol and each finite tuple. Relations have Boolean coordinates. -/
abbrev LanguageCode (L : Language) :=
  (∀ n, L.Functions n → (Fin n → ℕ) → ℕ) ×
    (∀ n, L.Relations n → (Fin n → ℕ) → Bool)

variable {L : Language}

/-- Read the actual coordinate code as a mathlib first-order structure. -/
@[instance_reducible]
def LanguageCode.toStructure (c : LanguageCode L) : L.Structure ℕ where
  funMap := fun {n} f t ↦ c.1 n f t
  RelMap := fun {n} r t ↦ c.2 n r t = true

/-- The coding space is Polish for a countable language, with the discrete product topology. -/
theorem LanguageCode.polish (hFunctions : ∀ n, Countable (L.Functions n))
    (hRelations : ∀ n, Countable (L.Relations n)) : PolishSpace (LanguageCode L) := by
  letI : ∀ n, Countable (L.Functions n) := hFunctions
  letI : ∀ n, Countable (L.Relations n) := hRelations
  letI : ∀ n, Countable (Fin n → ℕ) := fun n => inferInstance
  have hSecond : SecondCountableTopology (LanguageCode L) := inferInstance
  have hComplete : IsCompletelyMetrizableSpace (LanguageCode L) := inferInstance
  letI : SecondCountableTopology (LanguageCode L) := hSecond
  letI : IsCompletelyMetrizableSpace (LanguageCode L) := hComplete
  infer_instance

/-- Relabel every coordinate by the same permutation of ℕ. -/
def LanguageCode.relabel (σ : Equiv.Perm ℕ) (c : LanguageCode L) : LanguageCode L :=
  (fun n f t ↦ σ (c.1 n f fun i ↦ σ⁻¹ (t i)),
    fun n r t ↦ c.2 n r fun i ↦ σ⁻¹ (t i))

instance : MulAction (Equiv.Perm ℕ) (LanguageCode L) where
  smul := LanguageCode.relabel
  one_smul c := by
    apply Prod.ext
    · funext n f t
      change (1 : Equiv.Perm ℕ) (c.1 n f (fun i => (1 : Equiv.Perm ℕ)⁻¹ (t i))) = c.1 n f t
      simp
    · funext n r t
      change c.2 n r (fun i => (1 : Equiv.Perm ℕ)⁻¹ (t i)) = c.2 n r t
      simp
  mul_smul σ τ c := by
    apply Prod.ext
    · funext n f t
      change σ (τ (c.1 n f (fun i => τ⁻¹ (σ⁻¹ (t i))))) =
        (σ * τ) (c.1 n f (fun i => (σ * τ)⁻¹ (t i)))
      simp only [Equiv.Perm.mul_apply, mul_inv_rev]
    · funext n r t
      change c.2 n r (fun i => τ⁻¹ (σ⁻¹ (t i))) =
        c.2 n r (fun i => (σ * τ)⁻¹ (t i))
      have ht : (fun i => τ⁻¹ (σ⁻¹ (t i))) = fun i => (σ * τ)⁻¹ (t i) := by
        funext i
        simp only [mul_inv_rev, Equiv.Perm.mul_apply]
      rw [ht]

@[simp] theorem LanguageCode.smul_eq_relabel (σ : Equiv.Perm ℕ) (c : LanguageCode L) :
    σ • c = LanguageCode.relabel σ c := rfl

/-- A relabeling is an actual isomorphism of mathlib first-order interpretations. -/
def LanguageCode.relabelEquiv (c : LanguageCode L) (σ : Equiv.Perm ℕ) :
    @FirstOrder.Language.Equiv L ℕ ℕ c.toStructure (LanguageCode.relabel σ c).toStructure := by
  refine @FirstOrder.Language.Equiv.mk L ℕ ℕ c.toStructure (LanguageCode.relabel σ c).toStructure σ ?_ ?_
  ·
    intro n f t
    change σ (c.1 n f t) = σ (c.1 n f fun i ↦ σ⁻¹ (σ (t i)))
    simp
  ·
    intro n r t
    change (c.2 n r (fun i ↦ σ⁻¹ (σ (t i))) = true) ↔ c.2 n r t = true
    simp

/-- Two codes lie in the same relabeling orbit exactly when their associated structures are
isomorphic.  The permutation is the underlying map of the structure equivalence. -/
theorem LanguageCode.relabelOrbit_iff_structureEquiv (c d : LanguageCode L) :
    (∃ σ : Equiv.Perm ℕ, σ • c = d) ↔
      Nonempty (@FirstOrder.Language.Equiv L ℕ ℕ c.toStructure d.toStructure) := by
  constructor
  · rintro ⟨σ, hσ⟩
    have hCode : LanguageCode.relabel σ c = d := by simpa using hσ
    refine ⟨@FirstOrder.Language.Equiv.mk L ℕ ℕ c.toStructure d.toStructure σ ?_ ?_⟩
    · intro n f t
      have h := congrArg (fun q : LanguageCode L => q.1 n f (fun i => σ (t i))) hCode
      change σ (c.1 n f t) = d.1 n f (fun i => σ (t i))
      simpa [LanguageCode.relabel] using h
    · intro n r t
      have h := congrArg (fun q : LanguageCode L => q.2 n r (fun i => σ (t i))) hCode
      change d.2 n r (fun i => σ (t i)) = true ↔ c.2 n r t = true
      have hEq : c.2 n r t = d.2 n r (fun i => σ (t i)) := by
        simpa [LanguageCode.relabel] using h
      rw [← hEq]
  · rintro ⟨e⟩
    let σ : Equiv.Perm ℕ :=
      @FirstOrder.Language.Equiv.toEquiv L ℕ ℕ c.toStructure d.toStructure e
    refine ⟨σ, ?_⟩
    apply Prod.ext
    · funext n f t
      have h := @FirstOrder.Language.Equiv.map_fun' L ℕ ℕ c.toStructure d.toStructure
        e n f (fun i => σ.symm (t i))
      change σ (c.1 n f (fun i => σ.symm (t i))) =
        d.1 n f (fun i => σ (σ.symm (t i))) at h
      have hinv : (fun i => σ (σ.symm (t i))) = t := by
        funext i
        simp
      rw [hinv] at h
      rw [LanguageCode.smul_eq_relabel]
      change σ (c.1 n f (fun i => σ.symm (t i))) = d.1 n f t
      exact h
    · funext n r t
      have h := @FirstOrder.Language.Equiv.map_rel' L ℕ ℕ c.toStructure d.toStructure
        e n r (fun i => σ.symm (t i))
      change (d.2 n r (fun i => σ (σ.symm (t i))) = true) ↔
        c.2 n r (fun i => σ.symm (t i)) = true at h
      have hinv : (fun i => σ (σ.symm (t i))) = t := by
        funext i
        simp
      rw [hinv] at h
      rw [LanguageCode.smul_eq_relabel]
      change c.2 n r (fun i => σ.symm (t i)) = d.2 n r t
      cases hd : d.2 n r t <;>
        cases hc : c.2 n r (fun i => σ.symm (t i)) <;> simp_all

#check @FirstOrder.Language.Equiv
#check @FirstOrder.Language.Equiv.mk
#check LanguageCode.relabelOrbit_iff_structureEquiv
#print axioms LanguageCode.relabelOrbit_iff_structureEquiv

end Papers.ComplexityPolishSubgroups20261115.CountableStructures
