/-
Adapted from BorelDet/Tree/tree_lim.lean of Sven Manthe's formalization of
Borel determinacy,
https://github.com/sven-manthe/A-formalization-of-Borel-determinacy-in-Lean, at commit
42bc874b2357ca7e7573b31854a0d09761e11e41, Apache License 2.0 (see BorelDeterminacy/LICENSE.txt).
Changed: ported to the Lean and Mathlib versions of this repository and to the module system.
-/
module

public import Toolkit.Foundations.BorelDeterminacy.Tree.RestrictTree
public import Toolkit.Foundations.BorelDeterminacy.Basic.InvLimitNat

/-!
# Limits of trees

Limits in the category of trees; the levels of a tree commute with them.
-/

@[expose] public section

namespace Descriptive.Tree
open Classical CategoryTheory

noncomputable section
section TreeLimits
variable {J : Type} [Category J] (F : J ⥤ Trees)
/-- Object function of limit functor in `Trees` -/
def limObj : tree (∀ j, (F.obj j).1) where
  val := { x | ∃ (h : ∀ j, x.mapEval j ∈ (F.obj j).2),
    ∀ ⦃i j⦄ (f : i ⟶ j), (F.map f ⟨_, h i⟩).val = x.mapEval j }
  property := by
    intro x a ⟨h1, h2⟩
    have hx (j : J) : x.mapEval j ∈ (F.obj j).2 := mem_of_append (y := [a j]) (by
      simpa only [List.map_append, List.map_cons, List.map_nil] using h1 j)
    refine ⟨hx, fun i j f ↦ ?_⟩
    have h5 : take x.length (⟨_, h1 i⟩ : F.obj i) = ⟨x.mapEval i, hx i⟩ := tree_ext (by simp)
    calc (F.map f ⟨x.mapEval i, hx i⟩).val
      _ = (F.map f (take x.length ⟨_, h1 i⟩)).val := by rw [h5]
      _ = (F.map f ⟨_, h1 i⟩).val.take x.length := take_apply_val _ _ _
      _ = ((x ++ [a]).mapEval j).take x.length := congr_arg _ (h2 f)
      _ = x.mapEval j := by simp
def limCone : Limits.Cone F where
  pt := ⟨_, limObj F⟩
  π := {
    app := fun j ↦ {
      toFun := fun x ↦ ⟨x.val.mapEval j, x.prop.1 j⟩
      monotone' := fun _ _ h ↦ h.map _
      h_length := by simp_rw [List.length_map, implies_true]
    }
    naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ tree_ext (x.prop.2 f).symm
  }
/-- The nodes of length `m` of the limit tree are the limit of the nodes of length `m`. -/
def isLimit_resEq (m : ℕ) : Limits.IsLimit ((resEq m).mapCone (limCone F)) where
  lift s := ↾fun x ↦ ⟨List.zipFun (n := m) (fun j ↦ (s.π.app j x).val)
      (fun j ↦ (s.π.app j x).prop.2),
    ⟨fun j ↦ by rw [List.mapEval_zip]; exact (s.π.app j x).prop.1, fun i j f ↦ by
      simp_rw [List.mapEval_zip]
      exact congr_arg Subtype.val (ConcreteCategory.congr_hom (s.w f) x)⟩, List.zipFun_len _ _⟩
  fac s j := by
    ext1; apply TypeCat.Fun.ext; funext x
    exact Subtype.ext (List.mapEval_zip (fun j ↦ (s.π.app j x).val) _)
  uniq s f h := by
    ext1; apply TypeCat.Fun.ext; funext x; apply Subtype.ext; apply List.mapEval_joint_epi
    · exact (f x).prop.2.trans (List.zipFun_len _ _).symm
    · intro j
      refine Eq.trans ?_ (List.mapEval_zip (fun j ↦ (s.π.app j x).val) _).symm
      exact congr_arg Subtype.val (ConcreteCategory.congr_hom (h j) x)
end TreeLimits

lemma proj_fixing (F : ℕᵒᵖ ⥤ Trees) (k : ℕ)
  (hF : ∀ n, Tree.Fixing (k + n) (F.map (homOfLE (Nat.le_succ n)).op)) n :
  Fixing (k + n) ((limCone F).π.app (Opposite.op n)) :=
  (fixing_iff_fixingEq (k + n) _).mpr (fun m hm ↦
    ⟨nat_add_initial (isLimit_resEq F m) n (fun p hp ↦
      ((fixing_iff_fixingEq (k + n) _).mp (by synth_fixing) m hm).prop) n le_rfl⟩)

end
end Descriptive.Tree
