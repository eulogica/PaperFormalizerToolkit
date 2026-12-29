/-
Adapted from BorelDet/Proof/build_levelwise.lean of Sven Manthe's formalization of
Borel determinacy,
https://github.com/sven-manthe/A-formalization-of-Borel-determinacy-in-Lean, at commit
42bc874b2357ca7e7573b31854a0d09761e11e41, Apache License 2.0 (see BorelDeterminacy/LICENSE.txt).
Changed: ported to the Lean and Mathlib versions of this repository and to the module system.
-/
module

public import Toolkit.Foundations.BorelDeterminacy.Tree.TreeExtensions
public import Toolkit.Foundations.BorelDeterminacy.Tree.BodyFunctor
public import Toolkit.Foundations.BorelDeterminacy.Game.Strategies

/-!
# Strategies and branches level by level

Branches and strategies as compatible systems on the levels of a tree.
-/

@[expose] public section

namespace GaleStewartGame
open Classical CategoryTheory Descriptive Tree
open Stream'.Discrete

noncomputable section
variable {k m n : ℕ} {S T : Trees} {p : Player}
@[ext] structure BodySystemObj (T : Trees) where
  res : ∀ k, (resEq k).obj T
  con : ∀ k, (res k).val <+: (res (k + 1)).val
@[simp] lemma bodySystem_con' (x : BodySystemObj T) :
  (x.res k).val <+: (x.res m).val ↔ k ≤ m := by
  constructor <;> intro h
  · simpa using h.length_le
  · obtain ⟨n, rfl⟩ := le_iff_exists_add.mp h; induction' n with n ih
    · rfl
    · trans
      · apply ih; omega
      · apply x.con
@[simp] lemma bodySystem_take_val (x : BodySystemObj T) :
  (x.res k).val.take m = (x.res (k ⊓ m)).val := by
  rw [List.prefix_iff_eq_take.mp ((bodySystem_con' x).mpr (by simp : k ⊓ m ≤ k))]
  simp only [resEq_len, List.take_eq_take_iff, inf_le_left, min_eq_left, inf_comm]
@[simp] lemma bodySystem_take (x : BodySystemObj T) :
  Tree.take m (resEq.val' (x.res k)) = resEq.val' (x.res (k ⊓ m)) := by
  ext; simp_rw [take_coe, resEq.val'_coe, bodySystem_take_val]
lemma bodySystem_take' (x : BodySystemObj T) (h : m ≤ k) :
  (x.res k).val.take m = (x.res m).val := by
  simp; congr! <;> simp only [h, inf_of_le_right]
/-- an isomorph of `bodyFunctor` that is more convenient to build levelwise -/
@[simps obj, implicit_reducible] def bodySystem : Trees ⥤ Type* where
  obj := BodySystemObj
  map f := ↾fun x ↦ {
    res := fun k ↦ (resEq k).map f (x.res k)
    con := by intro _; simp_rw [resEq_map]; apply f.monotone; apply x.con
  }
  map_id _ := rfl
  map_comp _ _ := rfl
/-- the branch given by a compatible sequence of nodes -/
def BodySystemObj.branch (x : BodySystemObj T) : Stream' T.1 :=
  fun n ↦ (x.res (n + 1)).val.get ⟨n, by simp⟩
@[simp] lemma BodySystemObj.branch_take (x : BodySystemObj T) (n : ℕ) :
  x.branch.take n = (x.res n).val := by
  apply List.ext_getElem (by simp); intro m hm h
  rw [Stream'.take_get]
  change (x.res (m + 1)).val[m]'(by simp) = _
  apply List.IsPrefix.getElem; rw [bodySystem_con']; simpa using hm
@[simps] def bodyEquivSystem_app (T : Trees) : body T.2 ≃ BodySystemObj T where
  toFun x := {
    res := fun k ↦ ⟨x.val.take k, by simp⟩
    con := by simp
  }
  invFun x := ⟨x.branch, by
    intro y h; rw [principalOpen_iff_restrict, x.branch_take] at h
    rw [h]; exact resEq_mem _⟩
  left_inv x := by
    apply Subtype.ext; funext n
    change (x.val.take (n + 1))[n]'(by simp) = _
    rw [Stream'.take_get]; rfl
  right_inv x := by
    ext1; ext1 n; ext1; exact x.branch_take n
def bodyEquivSystem : bodyFunctor ≅ bodySystem := NatIso.ofComponents
  (fun T ↦ (bodyEquivSystem_app T).toIso) (by
    intro S T f; ext1; apply TypeCat.Fun.ext; funext x
    apply BodySystemObj.ext; funext n; apply Subtype.ext
    exact bodyMap_restrict f x n)
@[simp] lemma bodyEquivSystem_hom_app_res_coe (T : Trees) (x : body T.2) (k : ℕ) :
  ((bodyEquivSystem.hom.app T x).res k).val = x.val.take k := rfl
@[simp] lemma bodyEquivSystem_inv_app_coe (T : Trees) (x : BodySystemObj T) :
  (bodyEquivSystem.inv.app T x).val = x.branch := rfl
@[simp] lemma bodyEquivSystem_hom_inv (T : Trees) (x : BodySystemObj T) :
  bodyEquivSystem.hom.app T (bodyEquivSystem.inv.app T x) = x :=
  (bodyEquivSystem_app T).right_inv x
@[simp] lemma bodyEquivSystem_inv_hom (T : Trees) (x : body T.2) :
  bodyEquivSystem.inv.app T (bodyEquivSystem.hom.app T x) = x :=
  (bodyEquivSystem_app T).left_inv x

namespace BodySystemObj
abbrev contains (x : BodySystemObj T) (y : List T.1) :=
  y = (x.res y.length).val
abbrev containsTree (x : BodySystemObj T) (y : T) :=
  y = resEq.val' (x.res y.val.length)
lemma bodySystem_contains_iff (x : BodySystemObj T) y :
  x.contains y.val ↔ x.containsTree y := by
  constructor
  · intro h; ext1; exact h
  · apply congr_arg
lemma bodySystem_contains_iff' (x : BodySystemObj T) {z} (y : ExtensionsAt z) :
  x.contains y.val' ↔ x.containsTree y.valT' := bodySystem_contains_iff x y.valT'

@[congr]
lemma res_val_congr (x y : BodySystemObj T) (h : x = y)
  (h' : m = n) : (x.res m).val = (y.res n).val := by congr!
@[congr]
lemma res_val'_congr (x y : BodySystemObj T) (h : x = y)
  (h' : m = n) : resEq.val' (x.res m) = resEq.val' (y.res n) := by congr
lemma containsTree.map {x : BodySystemObj S} {y}
  (h : x.containsTree y) (f : S ⟶ T) : (bodySystem.map f x).containsTree (f y) := by
  apply Subtype.ext
  change (f y).val = (((resEq (f y).val.length).map f) (x.res (f y).val.length)).val
  rw [resEq_val]
  have h1 : resEq.val' (x.res (f y).val.length) = y := by
    rw [LenHom.h_length_simp]; exact h.symm
  rw [h1]
end BodySystemObj

@[simp] lemma _root_.GaleStewartGame.IsPosition.iff_lenHom
    (p : Player) {S T : Trees} (f : S ⟶ T) x :
  IsPosition (A := no_index _) (f x).val p ↔ IsPosition x.val p := by synth_isPosition
@[simp] lemma _root_.GaleStewartGame.iff_pInv_lenHom
    (p : Player) {S T : Trees} (f : S ⟶ T) x (h : Fixing x.val.length f) :
  IsPosition (A := no_index _) (Tree.pInv f x h).val p ↔ IsPosition x.val p := by synth_isPosition

/-- a partial strategy defined only on positions up to length k -/
def ResStrategy (T : Trees) (p : Player) (k : ℕ) :=
  ∀ x : T, IsPosition x.val p → x.val.length ≤ k → ExtensionsAt x
namespace ResStrategy
@[ext] lemma ext {S S' : ResStrategy T p k} (h : ∀ x hp hl, S x hp hl = S' x hp hl) : S = S' :=
  funext (fun x ↦ funext (fun hp ↦ funext (h x hp)))
@[congr]
lemma eval_val'_congr' (S S' : ResStrategy T p k) (h : S = S')
  (x x' : T) (h' : x = x') hp hl :
  (S x hp hl).val' = (S' x' (by subst h'; exact hp) (by subst h'; exact hl)).val' := by
  congr!
@[congr]
lemma eval_valT'_congr' (S S' : ResStrategy T p k) (h : S = S')
  (x x' : T) (h' : x = x') hp hl :
  (S x hp hl).valT' = (S' x' (by subst h'; exact hp) (by subst h'; exact hl)).valT' := by
  congr!
@[congr]
lemma eval_val_congr' (S S' : ResStrategy T p k) (h : S = S')
  (x x' : T) (h' : x = x') hp hl :
  (S x hp hl).val = (S' x' (by subst h'; exact hp) (by subst h'; exact hl)).val := by
  subst h h'; rfl
def res (h : m ≤ k) (S : ResStrategy T p k) : ResStrategy T p m :=
  fun x hp hl ↦ S x hp (by omega)
@[simp] lemma res_refl (S : ResStrategy T p k) : S.res le_rfl = S := rfl
@[simp] lemma res_trans (m n k) (S : ResStrategy T p k) (mn : m ≤ n) (nk : n ≤ k) :
  (S.res nk).res mn = S.res (mn.trans nk) := rfl

def fromMap (f : S ⟶ T) (h : Tree.Fixing k f := by as_aux_lemma => synth_fixing)
  (S' : ResStrategy S p k) : ResStrategy T p k := fun x hx hl ↦
    ExtensionsAt.map f (x := pInv f x) (y := x) (by simp_rw [cancel_pInv_right])
      (S' _ (by simpa only [iff_pInv_lenHom]) (by simpa only [h_length_pInv]))
@[congr]
lemma fromMap_congr {f g : S ⟶ T}
  (heq : f = g) (hh : Tree.Fixing k f) :
  ResStrategy.fromMap f hh =
    ResStrategy.fromMap (p := p) (f := g) (h := by subst heq; exact hh) := by
  congr!
def fromMapInv (f : S ⟶ T) (h : Tree.Fixing (k + 1) f := by as_aux_lemma => synth_fixing)
  (S' : ResStrategy T p k) : ResStrategy S p k := fun y hy hl ↦
    (@Tree.extensionsEquiv _ _ f y (h.mon (by simpa))).symm
    (S' _ (by synth_isPosition) (by simpa only [LenHom.h_length_simp]))
def fromMapEquiv p k (f : S ⟶ T) (h : Tree.Fixing (k + 1) f := by as_aux_lemma => synth_fixing) :
  ResStrategy S p k ≃ ResStrategy T p k where
  toFun := fromMap f
  invFun := fromMapInv f
  left_inv S' := by
    ext1 x _ hl; apply ExtensionsAt.ext_valT'
    simp_rw [fromMapInv, fromMap, extensionsEquiv_symm_val', ExtensionsAt.map_valT',
        cancel_pInv_left]
  right_inv S' := by
    ext1; apply ExtensionsAt.ext_valT'
    simp_rw [fromMap, fromMapInv, ExtensionsAt.map_valT', extensionsEquiv_symm_val',
        cancel_pInv_right]
@[simp] lemma res_fromMap {k m} (h : m ≤ k) (f : S ⟶ T) (hf : Fixing k f)
  (S' : ResStrategy S p k) : (fromMap f hf S').res h = (fromMap f) (S'.res h) := by
  ext1; apply ExtensionsAt.ext_valT'; simp [fromMap, res]
@[simp] lemma fromMap_id k (S' : ResStrategy T p k) :
  (fromMap (𝟙 T)) S' = S' := by
  ext1; apply ExtensionsAt.ext_valT'; simp [fromMap]

@[simp] lemma fromMap_comp k {S T U : Trees} (f : S ⟶ T) (g : T ⟶ U)
  (hf : Tree.Fixing k f := by as_aux_lemma => synth_fixing)
  (hg : Tree.Fixing k g := by as_aux_lemma => synth_fixing)
  (S' : ResStrategy S p k) :
  (fromMap (f ≫ g)) S' = (fromMap g hg) ((fromMap f hf) S') := by
  ext1 x _ hl; apply ExtensionsAt.ext_valT'
  simp_rw [fromMap, ExtensionsAt.map_valT', CategoryTheory.comp_apply, ← pInv_comp']
lemma fromMap_comp' k {S T U : Trees} (f : S ⟶ T) (g : T ⟶ U)
  (hf : Tree.Fixing k f) (hg : Tree.Fixing k g) (S' : ResStrategy S p k) :
  (fromMap (f ≫ g)) S' = (fromMap g hg) ((fromMap f hf) S') := fromMap_comp k f g hf hg S'
@[simp] lemma fromMap_valT' {S T : Trees}
  (f : S ⟶ T) (hf : Tree.Fixing k f) (S' : ResStrategy S p k) x hx hl :
  (fromMap f hf S' (f x) (by simp [hx]) (by simp [hl])).valT' = f (S' x hx hl).valT' := by
  ext; simp_rw [fromMap, ExtensionsAt.map_valT', cancel_pInv_left]
end ResStrategy

/-- a strategy as an inverse limit of a sequence of `ResStrategy` -/
@[ext] structure StrategySystem (T : Trees) (p : Player) where
  str : ∀ k, ResStrategy T p k
  con : ∀ k, (str (k + 1)).res (Nat.le_succ k) = str k
@[simp] lemma StrategySystem.con' (S : StrategySystem T p) (h : k ≤ m) :
  (S.str m).res h = S.str k := by
  obtain ⟨n, rfl⟩ := le_iff_exists_add.mp h; induction' n with n ih; rfl
  simp_rw [← ih (by simp), Nat.add_succ, ← (S.str (k + n + 1)).res_trans k
    (k + n) (k + n + 1) (by omega) (by omega), S.con]
@[simps] def strategyEquivSystem : Strategy T.2 p ≃ StrategySystem T p where
  toFun S := {
    str := fun _ x h _ ↦ S x h
    con := fun _ ↦ rfl
  }
  invFun S x hp := S.str x.val.length x hp (by omega)
  left_inv _ := rfl
  right_inv S := by
    ext1; ext1; ext1 _ _ hl; simp_rw [← S.con' hl]; rfl

section
variable {A : Type*} {T : tree A} {y : Stream' A}
lemma preStrategy_body (f : PreStrategy T p) : y ∈ body f.subtree
  ↔ ∃ (hy : y ∈ body T), ∀ (x : T), (hp : IsPosition x.val p) → (hb : y ∈ principalOpen x.val) →
    ⟨y.get x.val.length, by apply hy; simp [principalOpen_concat, hb]⟩ ∈ f x hp := by
  constructor <;> intro h
  · use body_mono f.subtree_sub h
    intro x _ hy; specialize h (x ++ [y.get x.val.length]) (by simp [principalOpen_concat, hy])
    apply h.2 List.prefix_rfl
  · intro x hx; have hxT := h.1 _ hx
    use hxT; intro z a hpr hpo
    replace h := h.2 ⟨_, mem_of_append (mem_of_prefix hpr hxT)⟩ hpo
    replace hx := principalOpen_mono hpr hx; rw [principalOpen_concat] at hx
    obtain ⟨hx, rfl⟩ := hx; exact h hx
lemma strategy_body (f : Strategy T p) : y ∈ body f.pre.subtree ↔ y ∈ body T ∧
  ∀ (x : T), (hp : IsPosition x.val p) → y ∈ principalOpen x.val →
  y.get x.val.length = (f x hp).val := by
  rw [preStrategy_body, ← exists_prop]
  exact exists_congr fun hy ↦ forall_congr' fun x ↦ forall_congr' fun hp ↦ forall_congr' fun hb ↦
    Subtype.ext_iff
end
def consistent (x : BodySystemObj T) (S : StrategySystem T p) :=
  ∀ (y : T), (hp : IsPosition y.val p) → x.contains y.val
  → x.contains (S.str y.val.length y hp le_rfl).val'
lemma mem_principalOpen_iff_bodySystem_contains {T : Trees} (x : List T.1) (y : body T.2) :
  y.val ∈ principalOpen x ↔ (bodyEquivSystem.hom.app _ y).contains x := by
  constructor <;> intro h
  · apply List.ext_getElem?; intro n; rw [principalOpen_iff_restrict] at h
    rw [bodyEquivSystem_hom_app_res_coe, ← h]
  · rw [h, bodyEquivSystem_hom_app_res_coe]; exact extend_sub _ _
lemma bodyEquivSystem_strat {x} (S : StrategySystem T p) :
  x.val ∈ body (strategyEquivSystem.symm S).pre.subtree
  ↔ consistent (bodyEquivSystem.hom.app _ x) S := by
  rw [strategy_body, and_iff_right x.prop]
  refine forall_congr' fun y ↦ forall_congr' fun hp ↦ ?_
  rw [← mem_principalOpen_iff_bodySystem_contains, ← mem_principalOpen_iff_bodySystem_contains]
  refine forall_congr' fun hc ↦ ?_
  rw [ExtensionsAt.val', principalOpen_concat, and_iff_right hc]; rfl
lemma bodyEquivSystem_strat' {x} (S : StrategySystem T p) :
  (bodyEquivSystem.inv.app _ x).val ∈ body (strategyEquivSystem.symm S).pre.subtree
  ↔ consistent x S := by
  rw [bodyEquivSystem_strat, bodyEquivSystem_hom_inv]
lemma bodyEquivSystem_strat'' {x} (S : Strategy T.2 p) :
  x.val ∈ body S.pre.subtree
  ↔ consistent (bodyEquivSystem.hom.app T x) (strategyEquivSystem S) := by
  rw [← bodyEquivSystem_strat, Equiv.symm_apply_apply]
end
end GaleStewartGame
