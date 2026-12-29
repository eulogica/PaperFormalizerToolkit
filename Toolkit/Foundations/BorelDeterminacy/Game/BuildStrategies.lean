/-
Adapted from BorelDet/Game/build_strategies.lean of Sven Manthe's formalization of
Borel determinacy,
https://github.com/sven-manthe/A-formalization-of-Borel-determinacy-in-Lean, at commit
42bc874b2357ca7e7573b31854a0d09761e11e41, Apache License 2.0 (see BorelDeterminacy/LICENSE.txt).
Changed: ported to the Lean and Mathlib versions of this repository and to the module system.
-/
module

public import Toolkit.Foundations.BorelDeterminacy.Game.Games

/-!
# Building strategies

Constructions of strategies: following a plan while possible, choosing the first move, preserving
a property, and the defensive quasi-strategy.
-/

@[expose] public section

namespace GaleStewartGame
open Classical
open Stream'.Discrete Descriptive Tree Game PreStrategy

variable {A : Type*} {T : tree A}
namespace PreStrategy

section tryAndElse
variable {p : Player}
/-- try following PreStrategy `planA` if possible, else follow `planB` -/
def tryAndElse (planA planB : PreStrategy T p) :
  PreStrategy T p := fun x hp ↦
  if (planA x hp).Nonempty then planA x hp else planB x hp
variable {planA planB planB' : PreStrategy T p}
@[gcongr] lemma tryAndElse_mono (hB : planB ≤ planB') :
  tryAndElse planA planB ≤ tryAndElse planA planB' := by
  intro _ _; unfold tryAndElse; split_ifs
  · rfl
  · apply hB
lemma quasi_of_planB (h : planB.IsQuasi) :
  (planA.tryAndElse planB).IsQuasi := by
  dsimp [IsQuasi, tryAndElse]; intros; split_ifs
  · assumption
  · apply h
lemma planA_sub : planA ≤ planA.tryAndElse planB := by
  intro _ _ _ h'; dsimp [tryAndElse]; split_ifs with h
  · exact h'
  · cases h ⟨_, h'⟩
lemma eq_planA (hQ : ∀ (x : planA.subtree) (hp : IsPosition x.val p),
  ∃ a, a ∈ planA ⟨x.val, x.prop.1⟩ hp) :
  (planA.tryAndElse planB).subtree = planA.subtree := by
  apply le_antisymm _ (by gcongr; apply planA_sub)
  intro x hx; apply subtree_induction hx
  intro _ _ hx _; unfold tryAndElse; split_ifs with h
  · exact id
  · cases h (hQ ⟨_, hx⟩ (by synth_isPosition))
lemma tryAndElse_pos {x : T} {hp : IsPosition x.val p} (h : (planA x hp).Nonempty) :
  tryAndElse planA planB x hp = planA x hp := if_pos h
lemma tryAndElse_neg {x : T} {hp : IsPosition x.val p} (h : ¬ (planA x hp).Nonempty) :
  tryAndElse planA planB x hp = planB x hp := if_neg h
@[simp] lemma tryAndElse_residual (x : List A) :
  (tryAndElse planA planB).residual x = tryAndElse (planA.residual x) (planB.residual x) := by
  ext1 y hp; by_cases h : (planA.residual x y hp).Nonempty
  · rw [tryAndElse_pos h]; ext a
    change _ ∈ tryAndElse planA planB _ _ ↔ _
    rw [tryAndElse_pos]; · rfl
    obtain ⟨b, hb⟩ := h; exact ⟨⟨b.1, by simpa using b.2⟩, hb⟩
  · rw [tryAndElse_neg h]; ext a
    change _ ∈ tryAndElse planA planB _ _ ↔ _
    rw [tryAndElse_neg]; · rfl
    rintro ⟨b, hb⟩; exact h ⟨⟨b.1, by simpa using b.2⟩, hb⟩
end tryAndElse

section void
variable {p : Player}
instance (T : tree A) (p : Player) : OrderBot (PreStrategy T p) where
  bot _ _ := ∅
  bot_le S _ := by simp
@[simp] lemma eval_bot x hp : (⊥ : PreStrategy T p) x hp = ∅ := rfl
instance (T : tree A) (p : Player) : OrderTop (PreStrategy T p) where
  top _ _ := Set.univ
  le_top S _ := by simp
@[simp] lemma eval_top x hp : (⊤ : PreStrategy T p) x hp = Set.univ := rfl
lemma top_isQuasi (h : IsPruned T) : (⊤ : PreStrategy T p).IsQuasi := by
  intro x _; obtain ⟨xa⟩ := h x
  rw [eval_top, ← Set.nonempty_iff_univ_nonempty]; exact ⟨xa⟩
@[simp] lemma top_subtree : (⊤ : PreStrategy T p).subtree = T :=
  CompleteSublattice.ext fun x ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp⟩⟩
@[simp] lemma top_residual (x : List A) : (⊤ : PreStrategy T p).residual x = ⊤ := rfl

variable (A p) in def emptyStrategy : Strategy (A := A) ⊥ p := fun x _ ↦ x.prop.elim
@[simp] lemma emptyStrategy_subtree : (emptyStrategy A p).pre.subtree = ⊥ := by
  rw [eq_bot_iff]; apply (emptyStrategy A p).pre.subtree_sub
lemma existsWinning_empty : ExistsWinning (A := A) ⟨⊥, ∅⟩ p :=
  ⟨emptyStrategy A p, by simp [PreStrategy.IsWinning]⟩

lemma _root_.GaleStewartGame.Game.AllWinning.existsWinning
  {G : Game A} (h : G.AllWinning p) (hP : IsPruned G.tree) :
  G.ExistsWinning p := existsWinning_iff_quasi.mpr ⟨⟨⊤, top_isQuasi hP⟩,
  subset_trans (by simp) (Set.image_mono h.superset)⟩
abbrev extQuasi (S : PreStrategy T p) (h : IsPruned T) : QuasiStrategy T p :=
  ⟨tryAndElse S ⊤, quasi_of_planB <| top_isQuasi h⟩
lemma eq_extQuasi (S : PreStrategy T p) (hT : IsPruned T)
  (h : ∀ (x : S.subtree) (hp : IsPosition x.val p), ∃ a, a ∈ S (S.subtree_incl x) hp) :
  (S.extQuasi hT).1.subtree = S.subtree := eq_planA h
@[simp] lemma extQuasi_residual (S : PreStrategy T p) (h : IsPruned T) (x : List A) :
  (S.extQuasi h).residual x = (S.residual x).extQuasi (h.sub x) := by ext1; simp
end void

section sew
variable (f : ∀ a, [a] ∈ T → PreStrategy (subAt T [a]) Player.zero)
/-- sew a map from possible opponent moves to strategies in the resulting residual games to a
  strategy in the original game -/
def sew : PreStrategy T Player.one
  | ⟨[], _⟩, hp => by synth_isPosition
  | ⟨a :: x, hx⟩, hp => f a (singleton_mem T hx) ⟨x, hx⟩ (by synth_isPosition)
lemma sew_isQuasi (hf : ∀ a ha, (f a ha).IsQuasi) : (sew f).IsQuasi := by
  intro ⟨x, hx⟩ hp; rcases x
  · synth_isPosition
  · apply hf
lemma sew_subtree a x :
  a :: x ∈ (sew f).subtree ↔ ∃ h, x ∈ (f a h).subtree := ⟨
    fun ⟨ht, hs⟩ ↦ ⟨(singleton_mem T ht), ⟨ht, fun hpr hpo ↦
    hs (y := a :: _) (List.cons_prefix_cons.mpr ⟨rfl, hpr⟩) (by synth_isPosition)⟩⟩,
    fun ⟨_, ht, hs⟩ ↦ ⟨ht, by
      intro y b hpr hpo
      rcases y with (_ | ⟨a', y⟩) <;> [synth_isPosition; skip]
      obtain ⟨rfl, hpr'⟩ := List.cons_prefix_cons.mp hpr
      exact hs hpr' (by synth_isPosition)⟩⟩
lemma sew_body (x : Stream' A) a :
  x.cons a ∈ body (PreStrategy.sew f).subtree ↔ ∃ h, x ∈ body (f a h).subtree := by
  constructor <;> intro h
  · use (h _ (by simp)).1; intro y hy
    specialize h ([a] ++ y) ((principalOpen_append _ _ _).mpr hy)
    rw [List.singleton_append, sew_subtree] at h; exact h.2
  · intro y hy; rcases y with (_ | ⟨a', y⟩)
    · simp; apply mem_of_append; exact (h.2 [] (by simp)).1
    · simp [principalOpen_cons] at hy; obtain ⟨rfl, hy⟩ := hy
      rw [sew_subtree]; use h.1; exact h.2 _ hy
variable {G : Game A} (f : ∀ a, [a] ∈ G.tree → PreStrategy (G.residual [a]).tree Player.zero)
lemma sew_isWinning (h : ∀ a h, (f a h).IsWinning) :
  (PreStrategy.sew f).IsWinning := by
  intro a h'; rw [← Stream'.cons_head_tail a, sew_body] at h'
  simpa using h (a.get 0) _ h'.2
lemma sew_residual (S : PreStrategy T Player.one) : sew (fun a _ ↦ S.residual [a]) = S := by
  ext x hp; rcases x with (_ | ⟨x, a⟩)
  · synth_isPosition
  · rfl
end sew

section firstMove
variable (a : A) (h : [a] ∈ T) (s : PreStrategy (subAt T [a]) Player.one)
/-- in the first move, play `a`, then follow `s` -/
def firstMove : PreStrategy T Player.zero
  | ⟨[], _⟩, _ => {⟨a, h⟩}
  | ⟨b :: x, hx⟩, hp => if heq : a = b then by subst heq; exact s ⟨x, hx⟩ (by synth_isPosition)
    else ∅
lemma firstMove_cons {x : List A} (hx : a :: x ∈ T) hp : s.firstMove a h ⟨a :: x, hx⟩ hp =
    s ⟨x, hx⟩ (by synth_isPosition) := dif_pos rfl
@[simp] lemma firstMove_subtree a' x :
  a' :: x ∈ (s.firstMove a h).subtree ↔ a = a' ∧ x ∈ s.subtree := by
  constructor
  · intro ⟨hf, hs⟩; have heq : a = a' := by
      specialize hs (y := []) (List.prefix_iff_eq_take.mpr rfl) (by synth_isPosition)
      simp [PreStrategy.firstMove] at hs; apply_fun Subtype.val at hs; exact hs.symm
    subst heq; use rfl, hf; intro y b hpr hpo
    have h1 := hs (y := a :: y) (by simpa) (by synth_isPosition)
    rw [firstMove_cons] at h1; exact h1
  · rintro ⟨rfl, hf, hs⟩; use hf; intro y b hpr hpo
    rcases y with (_ | ⟨a', y⟩)
    · simp [List.cons_prefix_cons] at hpr; simp [hpr, PreStrategy.firstMove]
    · obtain ⟨rfl, hpr2⟩ := List.cons_prefix_cons.mp hpr
      rw [firstMove_cons]; exact hs hpr2 (by synth_isPosition)
@[simp] lemma firstMove_body a' (x : Stream' A) :
  x.cons a' ∈ body (s.firstMove a h).subtree ↔ a = a' ∧ x ∈ body s.subtree := by
  constructor
  · intro h; have heq : a = a' := by
      specialize h [a'] (by simp); rw [firstMove_subtree] at h; exact h.1
    subst heq; use rfl
    intro y hy; specialize h ([a] ++ y) ((principalOpen_append _ _ _).mpr hy)
    rw [List.singleton_append, firstMove_subtree] at h; exact h.2
  · rintro ⟨rfl, h⟩ y hy; rcases y with (_ | ⟨a', y⟩)
    · simp; exact mem_of_append (h [] (by simp)).1
    · simp [principalOpen_cons] at hy; obtain ⟨rfl, hy⟩ := hy
      rw [firstMove_subtree]; exact ⟨rfl, h _ hy⟩
variable {G : Game A} (h : [a] ∈ G.tree) (s : PreStrategy (G.residual [a]).tree Player.one)
@[simp] lemma firstMove_isWinning :
  (s.firstMove a h).IsWinning ↔ s.IsWinning := by
  constructor <;> intro hw b hb
  · simpa using hw ((s.firstMove_body _ _ _ _).mpr ⟨rfl, hb⟩)
  · rw [← Stream'.cons_head_tail b, firstMove_body] at hb
    obtain ⟨rfl, hb⟩ := hb; simpa using hw hb
lemma firstMove_extQuasi_tree (hs : s.IsQuasi) (hT : IsPruned G.tree) :
  ((s.firstMove a h).extQuasi hT).1.subtree = (s.firstMove a h).subtree := by
  apply eq_extQuasi; intro ⟨x, hx⟩ hp
  rcases x with (_ | ⟨b, x⟩)
  · exact ⟨⟨a, h⟩, rfl⟩
  · simp at hx; obtain ⟨rfl, hx'⟩ := hx
    obtain ⟨b, hbs⟩ := hs ⟨_, hx'.1⟩ (by synth_isPosition)
    refine ⟨b, ?_⟩; change b ∈ s.firstMove a h ⟨a :: x, _⟩ _; rw [firstMove_cons]; exact hbs
@[simp] lemma firstMove_extQuasi_isWinning (hT : IsPruned G.tree) (hs : s.IsQuasi) :
  ((s.firstMove a h).extQuasi hT).1.IsWinning ↔ s.IsWinning := by
  unfold IsWinning; rw [firstMove_extQuasi_tree a h s hs]; apply firstMove_isWinning a h s
end firstMove

section PreserveProp
variable {p : Player}
variable (P : ∀ x : T, IsPosition x.val p.swap → Prop)
/-- play such that the proposition `P x` holds in every position `x` resulting from your move -/
def preserveProp : PreStrategy T p := fun x hp ↦ {a | P a.valT' (by synth_isPosition)}
lemma preserveProp_eq_extQuasi (h : ∀ x hp, P x hp → ∀ a : ExtensionsAt x,
  (preserveProp P a.valT' (by as_aux_lemma => synth_isPosition)).Nonempty) (hT : IsPruned T)
  (hst0 : (hp : p = Player.zero) → ∃ a ha, P ⟨[a], ha⟩ (by as_aux_lemma => synth_isPosition))
  (hst1 : (hp : p = Player.one) → (hn : [] ∈ T) → P ⟨[], hn⟩
      (by as_aux_lemma => synth_isPosition)) :
  ((preserveProp P).extQuasi hT).1.subtree = (preserveProp P).subtree := by
  apply PreStrategy.eq_extQuasi; intro ⟨x, hx⟩ hp
  rcases x.eq_nil_or_concat' with rfl | ⟨x, a, rfl⟩
  · obtain ⟨a, aT, ha⟩ := hst0 (by synth_isPosition); exact ⟨⟨a, aT⟩, ha⟩
  · rcases x.eq_nil_or_concat' with rfl | ⟨x, b, rfl⟩
    · exact h _ _ (hst1 (by synth_isPosition) (mem_of_append hx).1) ⟨_, hx.1⟩
    · exact h ⟨x ++ [b], mem_of_append hx.1⟩ (by synth_isPosition)
        (((preserveProp P).subtree_compatible_iff ⟨x, mem_of_append (mem_of_append hx)⟩
        (by synth_isPosition)).mp (mem_of_append hx)).2 ⟨a, hx.1⟩
end PreserveProp
end PreStrategy

variable {G G' : Game A} {p p' : Player}
namespace Game
/-- a position is winning if there is a winning strategy in the residual game -/
def WinningPosition (G : Game A) (x : List A) (p : Player := Player.zero) :=
  (G.residual x).ExistsWinning p
@[simp] lemma winningPosition_residual x y :
  (G.residual x).WinningPosition y p ↔ G.WinningPosition (x ++ y) p := by
  simp [WinningPosition]
/-- a position is won if it cannot be lost by playing however -/
def WonPosition (G : Game A) (x : List A) (p : Player := Player.zero) :=
  (G.residual x).AllWinning p
@[simp] lemma wonPosition_residual x y :
 (G.residual x).WonPosition y p ↔ G.WonPosition (x ++ y) p := by
  simp [WonPosition]
lemma WonPosition.extend {x} y (hW : WonPosition G x p) :
  WonPosition G (x ++ y) (p.residual y) := by
  simp [WonPosition, AllWinning, Set.eq_univ_iff_forall] at hW ⊢
  intro a h; convert hW (y ++ₛ a) h using 1; ext; simp
lemma wonPosition_iff_disjoint' {x} :
  G.WonPosition x p ↔ Set.range (body.append x) ∩ (p.swap.residual x).payoff G = ∅ := by
  simp [WonPosition, AllWinning, ← Set.disjoint_compl_left_iff_subset,
    Set.disjoint_iff_inter_eq_empty, Set.inter_comm]
lemma wonPosition_iff_disjoint {x} :
  G.WonPosition x p ↔ principalOpen x ∩ (p.swap.residual x).payoff G = ∅ := by
  simpa [← Set.image_val_inj, Set.inter_assoc, ← Set.inter_sdiff_assoc] using
    wonPosition_iff_disjoint'

/-- the defensive PreStrategy never moves into a winning position of the opponent -/
def defensivePre (G : Game A) (p : Player) : PreStrategy G.tree p :=
  preserveProp (fun x _ ↦ ¬ WinningPosition G x.val)
@[simp] lemma defensivePre_residual {x} :
  (defensivePre G p).residual x = defensivePre (G.residual x) (p.residual x) := by
  ext; simp_rw [PreStrategy.residual, defensivePre, preserveProp, ExtensionsAt.valT'_coe,
    ExtensionsAt.val', List.append_assoc, Set.mem_ofPred_eq, winningPosition_residual]
@[congr] lemma defensivePre_subtree {hG : G = G'} {hp : p = p'} :
  (defensivePre G p).subtree = (defensivePre G' p').subtree := by congr!
def defensiveQuasi (G : Game A) (p : Player) := (defensivePre G p).extQuasi
@[congr] lemma defensiveQuasi_subtree {hG : G = G'} {hp : p = p'} h :
  (defensiveQuasi G p h).1.subtree = (defensiveQuasi G' p' (hG ▸ h)).1.subtree := by
  subst hG hp; rfl
end Game
namespace PreStrategy

lemma subtree_induction_body {f g : PreStrategy T p} {x} (h : x ∈ body f.subtree)
  (h' : ∀ n, x.take n ∈ g.subtree → ∀ hp,
    ⟨x.get n, by apply subtree_sub; apply h; simp⟩ ∈
      f (f.subtree_incl (body.take n ⟨x, h⟩)) hp →
    ⟨x.get n, by apply subtree_sub; apply h; simp⟩ ∈
      g (f.subtree_incl (body.take n ⟨x, h⟩)) hp) : x ∈ body g.subtree := by
  apply mem_body_of_take 0; intro n _; apply f.subtree_induction (by apply h; simp)
  intro m hm hx hp; simp at hm
  have key : ∀ (y : T), y.val = x.take m → ∀ (hp : IsPosition y.val p) (b : A)
      (hb : y.val ++ [b] ∈ T), b = x.get m → ⟨b, hb⟩ ∈ f y hp → ⟨b, hb⟩ ∈ g y hp := by
    rintro ⟨y, hy⟩ rfl hp b hb rfl
    exact h' m (by simpa [hm.le] using hx) hp
  exact key _ (by simp [hm.le]) hp _ _ (by simp)

section followUntilWon
variable (S : PreStrategy G.tree p)
def followUntilWon : PreStrategy G.tree p := fun x hp ↦
  if G.WonPosition x.val (p.residual x.val) then Set.univ else S x hp
lemma le_followUntilWon : S ≤ S.followUntilWon := by
  intro; unfold followUntilWon; split_ifs <;> simp
lemma followUntilWon_body : body S.followUntilWon.subtree ≤ body S.subtree ∪ p.payoff G := by
  intro x hx; by_cases h' : ∃ n, G.WonPosition (x.take n) (p.residual (x.take n))
  · right; have hx' := body_mono S.followUntilWon.subtree_sub hx; simp [hx']
    let ⟨n, h'⟩ := h'; simp [WonPosition, AllWinning] at h'; apply h'
    use body.drop n ⟨x, hx'⟩; ext; simp
  · left; apply subtree_induction_body hx
    intros _ _ _; unfold followUntilWon; split_ifs
    · tauto
    · exact id
@[simp] lemma followUntilWon_isWinning : S.followUntilWon.IsWinning ↔ S.IsWinning :=
  ⟨sub_winning S.le_followUntilWon, fun h ↦ subset_trans S.followUntilWon_body (by simpa)⟩
end followUntilWon

end GaleStewartGame.PreStrategy
