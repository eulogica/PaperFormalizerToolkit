module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountablePermTopology
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableLanguageCode

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures

open Filter FirstOrder TopologicalSpace Topology

variable {L : Language}

/-- Joint evaluation is continuous when the index type is discrete. -/
theorem continuous_eval_of_continuous_discrete {X I Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace I] [DiscreteTopology I]
    {f : X → I → Y} {g : X → I}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => f x (g x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hnear : ∀ᶠ y in 𝓝 x, g y ∈ ({g x} : Set I) :=
    hg.continuousAt.eventually ((isOpen_discrete ({g x} : Set I)).mem_nhds (by simp))
  have heq : (fun y => f y (g y)) =ᶠ[𝓝 x] fun y => f y (g x) := by
    filter_upwards [hnear] with y hy
    exact congrArg (f y) (Set.mem_singleton_iff.mp hy)
  exact ((continuous_apply (g x)).comp hf).continuousAt.congr_of_eventuallyEq heq

private theorem continuous_functionCodeSlice (n : ℕ) (f : L.Functions n) :
    Continuous (fun p : Equiv.Perm ℕ × LanguageCode L => p.2.1 n f) := by
  exact (continuous_apply f).comp
    ((continuous_apply n).comp (continuous_fst.comp continuous_snd))

private theorem continuous_relationCodeSlice (n : ℕ) (r : L.Relations n) :
    Continuous (fun p : Equiv.Perm ℕ × LanguageCode L => p.2.2 n r) := by
  exact (continuous_apply r).comp
    ((continuous_apply n).comp (continuous_snd.comp continuous_snd))

private theorem continuous_relabelTuple (n : ℕ) (t : Fin n → ℕ) :
    Continuous (fun p : Equiv.Perm ℕ × LanguageCode L =>
      fun i : Fin n => p.1.symm (t i)) := by
  apply continuous_pi
  intro i
  exact (continuous_perm_symm_apply (t i)).comp continuous_fst

/-- Relabeling is jointly continuous for the Polish code topology and the pointwise topology on
`Equiv.Perm ℕ`. Its proof checks each function and relation coordinate; the tuple domain is finite
and hence discrete. -/
theorem continuous_relabel :
    Continuous (fun p : Equiv.Perm ℕ × LanguageCode L =>
      LanguageCode.relabel p.1 p.2) := by
  change Continuous (fun p : Equiv.Perm ℕ × LanguageCode L =>
    ((fun (n : ℕ) (f : L.Functions n) (t : Fin n → ℕ) =>
        p.1 (p.2.1 n f (fun i => p.1.symm (t i)))),
      (fun (n : ℕ) (r : L.Relations n) (t : Fin n → ℕ) =>
        p.2.2 n r (fun i => p.1.symm (t i)))))
  have hFunction : Continuous (fun p : Equiv.Perm ℕ × LanguageCode L =>
      fun (n : ℕ) (f : L.Functions n) (t : Fin n → ℕ) =>
        p.1 (p.2.1 n f (fun i => p.1.symm (t i)))) := by
    apply continuous_pi
    intro n
    apply continuous_pi
    intro f
    apply continuous_pi
    intro t
    have hCodeValue : Continuous (fun p : Equiv.Perm ℕ × LanguageCode L =>
        p.2.1 n f (fun i => p.1.symm (t i))) :=
      continuous_eval_of_continuous_discrete (continuous_functionCodeSlice n f)
        (continuous_relabelTuple n t)
    exact continuous_eval_of_continuous_discrete
      (continuous_perm_toFun.comp continuous_fst) hCodeValue
  have hRelation : Continuous (fun p : Equiv.Perm ℕ × LanguageCode L =>
      fun (n : ℕ) (r : L.Relations n) (t : Fin n → ℕ) =>
        p.2.2 n r (fun i => p.1.symm (t i))) := by
    apply continuous_pi
    intro n
    apply continuous_pi
    intro r
    apply continuous_pi
    intro t
    exact continuous_eval_of_continuous_discrete (continuous_relationCodeSlice n r)
      (continuous_relabelTuple n t)
  exact hFunction.prodMk hRelation

/-- The corresponding group action map is jointly continuous. -/
theorem continuous_relabel_smul :
    Continuous (fun p : Equiv.Perm ℕ × LanguageCode L => p.1 • p.2) := by
  simpa [LanguageCode.smul_eq_relabel] using continuous_relabel

#print axioms continuous_relabel
#print axioms continuous_relabel_smul
#print axioms LanguageCode.relabelOrbit_iff_structureEquiv

end Papers.ComplexityPolishSubgroups20261115.CountableStructures
