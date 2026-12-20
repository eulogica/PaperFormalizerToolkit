module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.MembershipCodeCollapse
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableLanguageCode

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.MembershipCode

open FirstOrder

/-- The symbols for the root, active domain and membership relation. -/
inductive RootSymbol : ℕ → Type
  | root : RootSymbol 0

inductive MembershipRelationSymbol : ℕ → Type
  | active : MembershipRelationSymbol 1
  | edge : MembershipRelationSymbol 2

def language : Language where
  Functions := RootSymbol
  Relations := MembershipRelationSymbol

theorem polish_languageCodes : PolishSpace (LanguageCode language) := by
  apply LanguageCode.polish
  · intro n
    let : Subsingleton (RootSymbol n) := ⟨by intro x y; cases x; cases y; rfl⟩
    change Countable (RootSymbol n)
    infer_instance
  · intro n
    let : Subsingleton (MembershipRelationSymbol n) := ⟨by intro x y; cases x <;> cases y <;> rfl⟩
    change Countable (MembershipRelationSymbol n)
    infer_instance

/-- Read the three coordinates as an actual first-order structure code on ℕ. -/
def toLanguageCode (c : MembershipCode) : LanguageCode language :=
  (fun n f _ ↦ by cases f; exact c.root,
    fun n r t ↦ by
      cases r with
      | active => exact c.1.1 (t 0)
      | edge => exact c.2 (t 0) (t 1))

theorem continuous_toLanguageCode : Continuous toLanguageCode := by
  apply Continuous.prodMk
  · refine continuous_pi fun n ↦ continuous_pi fun f ↦ continuous_pi fun t ↦ ?_
    cases f
    exact continuous_snd.comp continuous_fst
  · refine continuous_pi fun n ↦ continuous_pi fun r ↦ continuous_pi fun t ↦ ?_
    cases r with
    | active => exact (continuous_apply (t 0)).comp (continuous_fst.comp continuous_fst)
    | edge => exact (continuous_apply (t 1)).comp ((continuous_apply (t 0)).comp continuous_snd)

/-- The data isomorphism by a given permutation is exactly relabeling in the common
first-order language code space. -/
theorem relabeledBy_iff_smul_toLanguageCode (c d : MembershipCode) (σ : Equiv.Perm ℕ) :
    relabeledBy c d σ ↔ σ • toLanguageCode c = toLanguageCode d := by
  classical
  constructor
  · rintro ⟨hDom, hRoot, hEdge⟩
    apply Prod.ext
    · funext n f t
      cases f
      exact hRoot
    · funext n r t
      cases r with
      | active =>
          change c.1.1 (σ.symm (t 0)) = d.1.1 (t 0)
          apply Bool.eq_iff_iff.mpr
          have h := hDom (σ.symm (t 0))
          simpa only [Equiv.apply_symm_apply, active] using h
      | edge =>
          change c.2 (σ.symm (t 0)) (σ.symm (t 1)) = d.2 (t 0) (t 1)
          apply Bool.eq_iff_iff.mpr
          have h := hEdge (σ.symm (t 0)) (σ.symm (t 1))
          simpa only [Equiv.apply_symm_apply, edge] using h
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro n
      have hA := congrArg (fun e : LanguageCode language ↦
        e.2 1 MembershipRelationSymbol.active (fun _ ↦ σ n)) h
      change c.1.1 (σ.symm (σ n)) = d.1.1 (σ n) at hA
      exact Bool.eq_iff_iff.mp (by simpa only [Equiv.symm_apply_apply] using hA)
    · exact congrArg (fun e : LanguageCode language ↦ e.1 0 RootSymbol.root Fin.elim0) h
    · intro m n
      let t (i : Fin 2) := if i = 0 then σ m else σ n
      have hR := congrArg (fun e : LanguageCode language ↦ e.2 2 MembershipRelationSymbol.edge t) h
      change c.2 (σ.symm (t 0)) (σ.symm (t 1)) = d.2 (t 0) (t 1) at hR
      exact Bool.eq_iff_iff.mp (by simpa [t] using hR)

/-- The Borel coding preserves exactly equality of the collapsed roots as isomorphism
in the common language of the coded countable structures. -/
theorem collapse_root_eq_iff_languageIso {c d : MembershipCode} {α β : CountableOrdinal}
    (hc : c.valid α) (hd : d.valid β) :
    collapse hc c.root = collapse hd d.root ↔
      Nonempty (@Language.Equiv language ℕ ℕ (toLanguageCode c).toStructure (toLanguageCode d).toStructure) := by
  rw [collapse_root_eq_iff_exists_relabeling hc hd, ← LanguageCode.relabelOrbit_iff_structureEquiv]
  exact exists_congr (relabeledBy_iff_smul_toLanguageCode c d)

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.MembershipCode
