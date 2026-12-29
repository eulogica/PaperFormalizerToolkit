/-
Adapted from BorelDet/Tree/len_tree_hom.lean of Sven Manthe's formalization of
Borel determinacy,
https://github.com/sven-manthe/A-formalization-of-Borel-determinacy-in-Lean, at commit
42bc874b2357ca7e7573b31854a0d09761e11e41, Apache License 2.0 (see BorelDeterminacy/LICENSE.txt).
Changed: ported to the Lean and Mathlib versions of this repository and to the module system.
-/
module

public import Mathlib.Order.Category.PartOrd
public import Mathlib.Topology.Category.TopCat.Basic
public import Toolkit.Foundations.BorelDeterminacy.Tree.Trees
public import Toolkit.Foundations.BorelDeterminacy.Basic.MiscCat

/-!
# Length-preserving maps of trees

The category of trees with monotone maps that preserve the length of nodes.
-/

@[expose] public section

open CategoryTheory

namespace Descriptive.Tree
noncomputable section

universe u in
/-- The objects of the category of trees -/
structure Trees where
  /-- the type of nodes -/
  fst : Type u
  /-- the tree -/
  snd : tree fst
variable {S T U : Trees}
/-- The morphisms in the category of trees, length-preserving order-preserving maps -/
@[ext] structure LenHom (S T : Trees) extends OrderHom S.2 T.2 where
  h_length : ∀ x : S.2, (toFun x).val.length = x.val.length

/-- The category of trees has as objects trees in some set of nodes and as morphisms
  length-preserving order-preserving maps. It is a topos (although this fact is not
  proved here). Namely, the map to Presheaves on ℕ such that evaluation becomes resEq
  and the transition maps are given by `List.take` induces an equivalence -/
instance : Category Trees where
  Hom := LenHom
  id S := ⟨OrderHom.id, fun _ ↦ rfl⟩
  comp f g := ⟨g.toOrderHom.comp f.toOrderHom, fun h ↦ by erw [g.h_length, f.h_length]⟩
def forget_PO : Trees ⥤ PartOrd where
  obj T := { carrier := T.2 }
  map f := PartOrd.ofHom f.toOrderHom
instance : forget_PO.Faithful where
  map_injective {_ _} _ _ h := LenHom.ext (congr_arg (OrderHom.toFun ∘ PartOrd.Hom.hom) h)
instance : CoeSort Trees (Type _) := ⟨fun S ↦ S.2⟩
instance : FunLike (LenHom S T) S.2 T.2 where
  coe f := f.toFun
  coe_injective _ _ h := LenHom.ext h
instance : OrderHomClass (LenHom S T) S.2 T.2 where
  map_rel f _ _ h := f.toOrderHom.monotone' h
instance : ConcreteCategory Trees LenHom where
  hom f := f
  ofHom f := f

@[ext] lemma tree_ext {S : Trees} {x y : S} (h : x.val = y.val) : x = y := Subtype.ext h
@[simp] lemma le_def_trees {T : Trees} (x y : T) : x ≤ y ↔ x.val <+: y.val := Iff.rfl
@[simp] lemma rem_toOrderHom (f : S ⟶ T) :
  DFunLike.coe (F := S →o T) f.toOrderHom = f := rfl
lemma rem_toFun (f : S ⟶ T) (x : S) : f.toFun x = f x := rfl
@[simp] lemma forget_map (f : S ⟶ T) : (forget Trees).map f = ↾(f : S → T) := rfl

namespace LenHom
lemma id_toFun (S : Trees) : (𝟙 S : S ⟶ S).toFun = _root_.id := rfl
lemma comp_toFun (f : S ⟶ T) (g : T ⟶ U) :
  (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl
instance {S T : Trees} (f : S ⟶ T) [IsIso f] : IsIso (↾(f : S → T)) :=
  inferInstanceAs (IsIso ((forget Trees).map f))
lemma inv_toFun {S T : Trees} (f : S ⟶ T) [IsIso f] :
  ↾(inv f : T → S) = inv (↾(f : S → T)) :=
  (IsIso.Iso.inv_hom ((forget Trees).mapIso (asIso f))).symm

@[simp, simp_lengths] lemma h_length_simp (f : S ⟶ T) (x : S) :
  (f x).val.length (α := no_index _) = x.val.length (α := no_index _) := f.h_length x
@[simp] lemma h_length_inv (f : S ⟶ T) [IsIso (↾(f : S → T))] (x : T) :
  (inv (↾(f : S → T)) x).val.length = x.val.length := by
  rw [← h_length_simp f]
  exact congrArg (fun y : T ↦ y.val.length) (cancel_inv_right_types (↾(f : S → T)) x)
@[simp] lemma map_nil (f : S ⟶ T) (h : [] ∈ S.2) : (f ⟨[], h⟩).val = [] := by
  apply List.eq_nil_of_length_eq_zero; simp
lemma map_ne_nil (f : S ⟶ T) {x : S} (h : x.val ≠ []) : (f x).val ≠ [] := by
  intro h'; apply_fun List.length at h'
  exact h <| List.length_eq_zero_iff.mp <| by simpa using h'

lemma mk_eval (S T : Trees) (f : S → T) hf1 hf2 (x : S) :
  DFunLike.coe (F := LenHom S T) (no_index ⟨⟨f, hf1⟩, hf2⟩) x = f x := rfl
end LenHom

lemma take_apply (f : S ⟶ T) (n : ℕ) (x : S) :
  f (take n x) = take n (f x) := by
  ext1; apply List.IsPrefix.eq_of_length
  · simpa [List.prefix_take_iff] using f.monotone' (List.take_prefix n x.val)
  · simp only [LenHom.h_length_simp, take_coe, List.length_take]
lemma take_apply_val (f : S ⟶ T) (n : ℕ) (x : S) :
  (f (take n x)).val = (f x).val.take n :=
  congr_arg Subtype.val (take_apply f n x)
lemma prefix_iff (f : S ⟶ T) x y (hf : Function.Injective f) :
  f x ≤ f y ↔ x ≤ y := by
  constructor <;> intro h
  · simp [List.prefix_iff_eq_take, ← take_apply_val, Subtype.val_inj] at h
    exact List.prefix_iff_eq_take.mpr <| congr_arg Subtype.val (hf h)
  · exact f.monotone' h

instance : (forget Trees).ReflectsIsomorphisms where
  reflects := by
    intro S T f _; constructor
    have : IsIso (↾(f : S → T)) := by show IsIso ((forget Trees).map f); infer_instance
    use {
      toFun := inv (↾(f : S → T))
      monotone' := by
        intro x y h
        have hc (z : T) : f (inv (↾(f : S → T)) z) = z := cancel_inv_right_types (↾(f : S → T)) z
        rwa [← prefix_iff f _ _ ((isIso_iff_bijective (↾(f : S → T))).mp inferInstance).1, hc, hc]
      h_length := LenHom.h_length_inv _
    }
    constructor <;> ext1 <;> apply LenHom.ext <;> funext x
    · exact cancel_inv_left_types (↾(f : S → T)) x
    · exact cancel_inv_right_types (↾(f : S → T)) x

end

end Descriptive.Tree
