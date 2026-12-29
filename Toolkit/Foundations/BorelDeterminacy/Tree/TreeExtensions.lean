/-
Adapted from BorelDet/Tree/tree_extensions.lean of Sven Manthe's formalization of
Borel determinacy,
https://github.com/sven-manthe/A-formalization-of-Borel-determinacy-in-Lean, at commit
42bc874b2357ca7e7573b31854a0d09761e11e41, Apache License 2.0 (see BorelDeterminacy/LICENSE.txt).
Changed: ported to the Lean and Mathlib versions of this repository and to the module system.
-/
module

public import Toolkit.Foundations.BorelDeterminacy.Tree.TreeLim
public import Toolkit.Foundations.BorelDeterminacy.Tree.PointedTrees

/-!
# One-step extensions

One-step extensions of a node as a functor, their behaviour under maps that are bijective up to
a level, and pruned limits.
-/

@[expose] public section

namespace Descriptive.Tree
open Classical CategoryTheory Descriptive

noncomputable section
variable {k m n : ℕ}
variable {S T : Trees} (f : S ⟶ T) (x : S) (y : T)
/-- if f is (|x|+1)-fixing, then it induces a bijection on extensions of x -/
lemma extensionsMap_bijective (hx : Fixing (x.val.length + 1) f) :
  Function.Bijective (ExtensionsAt.map f (rfl : f x = f x)) := by
  constructor
  · intro a b h; apply ExtensionsAt.ext_valT'
    apply Fixing.inj f _ _ (hx.mon (by simp))
    simpa using congr_arg ExtensionsAt.valT' h
  · intro b
    have hb : Fixing b.valT'.val.length f := hx.mon (by simp)
    let z : S := pInv f b.valT' hb
    have hz : f z = b.valT' := cancel_pInv_right _ _ _
    have hzx : take x.val.length z = x := by
      apply Fixing.inj f _ _ (hx.mon (by simp [z]))
      rw [take_apply, hz]
      exact ExtensionsAt.valT'_take_of_eq b (LenHom.h_length_simp f x).symm
    have hzl : z.val.length = x.val.length + 1 := by simp [z]
    have hzv : x.val ++ [z.val[x.val.length]'(by omega)] = z.val := by
      have h1 : z.val.take x.val.length = x.val := congr_arg Subtype.val hzx
      have h2 := List.take_append_getElem (l := z.val) (i := x.val.length) (by omega)
      rw [h1, ← hzl, List.take_length] at h2
      exact h2
    let a : ExtensionsAt x := ⟨z.val[x.val.length]'(by omega), by rw [hzv]; exact z.prop⟩
    refine ⟨a, ExtensionsAt.ext_valT' ?_⟩
    rw [ExtensionsAt.map_valT', ← hz]
    exact congr_arg f (Subtype.ext hzv)
/-- if f is (|x|+1)-fixing, then it induces a bijection on extensions of x -/
def extensionsEquiv (hx : Fixing (x.val.length + 1) f := by as_aux_lemma => synth_fixing) :
  ExtensionsAt x ≃ ExtensionsAt (f x) := Equiv.ofBijective _ (extensionsMap_bijective f x hx)
@[simp] lemma extensionsEquiv_val' (a : ExtensionsAt x) hx :
  (extensionsEquiv f x hx a).valT' = f a.valT' := ExtensionsAt.map_valT' f rfl a
@[simp] lemma extensionsEquiv_symm_val'
  (hx : Fixing (x.val.length + 1) f) (a : ExtensionsAt (f x)) :
  ((extensionsEquiv f x hx).symm a).valT' = pInv f a.valT' := by
  obtain ⟨a, rfl⟩ := (extensionsEquiv f x).surjective a
  simp only [Equiv.symm_apply_apply, extensionsEquiv_val', cancel_pInv_left]

@[simp] lemma val_res_zero (x : (res 0).obj S) : x.val = [] :=
  List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (res_len_le x))
lemma zero_fixing : Fixing 0 f ↔ ([] ∈ S.2 ↔ [] ∈ T.2) := by
  rw [fixing_iff_forget_isIso]; constructor
  · intro h; constructor <;> intro hn
    · rw [← LenHom.map_nil f hn]; apply SetLike.coe_mem
    · obtain ⟨x, _⟩ := ((isIso_iff_bijective ((res 0 ⋙ forget Trees).map f)).mp h).2
        ⟨[], hn, le_rfl⟩
      exact val_res_zero x ▸ x.prop.1
  · intro ⟨_, h⟩; apply (isIso_iff_bijective _).mpr; constructor
    · intro x y _; exact Subtype.ext ((val_res_zero x).trans (val_res_zero y).symm)
    · intro y
      exact ⟨⟨[], h (val_res_zero y ▸ y.prop.1), le_rfl⟩,
        Subtype.ext ((LenHom.map_nil f _).trans (val_res_zero y).symm)⟩

lemma lim_isPruned (F : ℕᵒᵖ ⥤ Trees)
  (hF : ∀ n, Tree.Fixing n (F.map (homOfLE (Nat.le_succ n)).op))
  (h : ∀ n, IsPruned (F.obj (Opposite.op n)).2) :
  IsPruned (limCone F).pt.2 := by
  intro x; have hp := proj_fixing F 0 (by simpa) (x.val.length + 1)
  rw [(extensionsEquiv ((limCone F).π.app ⟨x.val.length + 1⟩) _).nonempty_congr]
  apply h
lemma lim_ne (F : ℕᵒᵖ ⥤ Trees) (hF : ∀ n, Tree.Fixing n (F.map (homOfLE (Nat.le_succ n)).op))
  (h : ∀ n, [] ∈ (F.obj (Opposite.op n)).2) : [] ∈ (limCone F).pt.2 :=
  ((zero_fixing _).mp ((proj_fixing F 0 (by simpa) 0).mon (by simp))).mpr (h 0)
end
end Descriptive.Tree
