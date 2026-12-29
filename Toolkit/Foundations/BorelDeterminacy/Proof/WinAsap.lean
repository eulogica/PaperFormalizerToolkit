/-
Adapted from BorelDet/Proof/win_asap.lean of Sven Manthe's formalization of
Borel determinacy,
https://github.com/sven-manthe/A-formalization-of-Borel-determinacy-in-Lean, at commit
42bc874b2357ca7e7573b31854a0d09761e11e41, Apache License 2.0 (see BorelDeterminacy/LICENSE.txt).
Changed: ported to the Lean and Mathlib versions of this repository and to the module system.
-/
module

public import Toolkit.Foundations.BorelDeterminacy.Game.GaleStewart

/-!
# Winning as soon as possible

The strategy that wins from the first position at which the player can win.
-/

@[expose] public section

lemma choose_eq {α : Type*} {p q : α → Prop} (hpq : ∀ a, p a ↔ q a) (h : ∃ a, p a) :
  h.choose = (by simpa [hpq] using h : ∃ a, q a).choose := by
  have : p = q := funext fun x ↦ propext (hpq x)
  subst this; rfl
universe u in
lemma choose_eq' {α β : Type u} {p : α → Prop} {q : β → Prop} (hab : α = β)
  (hpq : ∀ a, p a ↔ q (cast hab a)) (h : ∃ a, p a) :
  HEq h.choose (by subst hab; simpa [hpq] using h : ∃ b, q b).choose := by
  subst hab; apply heq_of_eq; apply choose_eq hpq

namespace GaleStewartGame.PreStrategy
open Classical Descriptive
open Stream'.Discrete Tree Game

noncomputable section
variable {A : Type*} (G : Game A) (p : Player)
/-- whether there exists a prefix of `x` that is a winning position for `p` -/
def WinningPrefix (x : List A) := ∃ (n : ℕ),
  (G.residual (x.take n)).ExistsWinning (p.residual (x.take n))
lemma winningPrefix_of_notMem {x} (h : x ∉ G.tree) : WinningPrefix G p x := by
  use x.length; simpa [residual_notMem G x h] using existsWinning_empty
variable {G p}
lemma _root_.GaleStewartGame.Game.WinningPosition.winningPrefix {x} (h : WinningPosition G x p) :
  WinningPrefix G (p.residual x) x := ⟨x.length, by simpa⟩
namespace WinningPrefix
lemma mem_defensiveQuasi (x : G.tree) (h : ¬ WinningPrefix G p.swap x.val) hpr :
  x.val ∈ (defensiveQuasi G p hpr).1.subtree := by
  apply subtree_induction (S := ⊤) (by simp)
  intro n hn hx hp _
  simp [defensiveQuasi, tryAndElse, defensivePre, preserveProp, ExtensionsAt.val']
  intro _ hW; apply h; use n + 1
  have h1 : min (n + 1) x.val.length = n + 1 := by omega
  have h2 : p.swap.residual (x.val.take (n + 1)) = Player.zero := by
    have h3 : n % 2 = p.toNat := by simpa [IsPosition, hn.le] using hp
    synth_isPosition
  rw [h2]; exact hW
lemma winningPrefix_of_residual {x y : List A}
  (hW : WinningPrefix (G.residual x) p y) :
  WinningPrefix G (p.residual x) (x ++ y) := by
  obtain ⟨n, hW⟩ := hW; use x.length + n
  convert hW using 1
  · simp_rw [List.take_length_add_append, residual_append]
  · synth_isPosition
section
variable {x : List A} (h : WinningPrefix G p x)

/-- the length of the shortest prefix of `x` that is winning for `p` -/
def num := Nat.find h
lemma num_spec : (G.residual (x.take h.num)).ExistsWinning (p.residual (x.take h.num)) :=
  Nat.find_spec h
@[simp] lemma num_le_length : h.num ≤ x.length := by
  rw [← _root_.not_imp_self (a := _ ≤ _)]
  intro hn; apply Nat.find_le
  have h' := h.num_spec; unfold WinningPrefix at h'
  rwa [List.take_of_length_le] at * <;> omega
lemma take_num {y} : (x ++ y).take h.num = x.take h.num := by simp
lemma extend (y : List A) (h : WinningPrefix G p x) : WinningPrefix G p (x ++ y) :=
  ⟨h.num, by simpa [take_num] using h.num_spec⟩
lemma of_take {n} (h : WinningPrefix G p (x.take n)) : WinningPrefix G p x := by
  simpa using h.extend (x.drop n)
lemma of_prefix {y} (xy : x <+: y) (h : WinningPrefix G p x) : WinningPrefix G p y := by
  obtain ⟨z, rfl⟩ := xy; exact h.extend z
lemma of_prefix' {G' p' y} (xy : x <+: y) (hG : G = G') (hp : p = p')
  (h : WinningPrefix G p x) : WinningPrefix G' p' y := by
  subst hG hp; exact h.of_prefix xy

lemma extend_num y : (h.extend y).num = h.num := by
  apply le_antisymm <| Nat.find_le <| by simpa [take_num] using h.num_spec
  by_contra h'
  obtain ⟨m, hmn, hm⟩ : ∃ m < h.num, (G.residual ((x ++ y).take m)).ExistsWinning
      (p.residual ((x ++ y).take m)) :=
    ⟨(h.extend y).num, not_le.mp h', (h.extend y).num_spec⟩
  rw [List.take_append_of_le_length (hmn.le.trans h.num_le_length)] at hm
  exact Nat.find_min h hmn hm
lemma prefix_num {G' p' y} (xy : x <+: y) (hG : G = G') (hp : p = p') :
  (h.of_prefix' xy hG hp).num = h.num := by
  subst hG hp; obtain ⟨z, rfl⟩ := xy; exact h.extend_num z
end

variable {x : List A} (h : WinningPrefix G p x)
/-- the winning strategy chosen for the shortest winning prefix of `x` -/
def strat := h.num_spec.choose
lemma strat_winning : h.strat.pre.IsWinning := h.num_spec.choose_spec

lemma extracted_1 {G : Game A} {p : Player} {x : List A} (h : WinningPrefix G p x) {y : List A} :
  Strategy (G.residual ((x ++ y).take (h.extend y).num)).tree
    (p.residual ((x ++ y).take (h.extend y).num)) =
  Strategy (G.residual (x.take h.num)).tree
    (p.residual (x.take h.num)) := by
  rw [h.extend_num, h.take_num]
lemma extracted_2 {G : Game A} {p : Player} {x : List A} (h : WinningPrefix G p x) {y : List A}
  (a : Strategy (G.residual ((x ++ y).take (h.extend y).num)).tree
    (p.residual ((x ++ y).take (h.extend y).num))) :
  a.pre.IsWinning ↔ (cast h.extracted_1 a).pre.IsWinning := by
  congr! 1; rw [h.extend_num, h.take_num]; congr! 1; rw [h.extend_num, h.take_num]
  congr!; symm; apply cast_heq
lemma extend_strat y : HEq (h.extend y).strat h.strat :=
  choose_eq'
    (α := Strategy (G.residual ((x ++ y).take (h.extend y).num)).tree
      (p.residual ((x ++ y).take (h.extend y).num)))
    (β := Strategy (G.residual (x.take h.num)).tree (p.residual (x.take h.num)))
    (@extracted_1 A G p x h y) (@extracted_2 A G p x h y)
    (@Nat.find_spec (fun n ↦ ExistsWinning (G.residual ((x ++ y).take n))
    (p.residual ((x ++ y).take n))) (fun _ ↦ Classical.propDecidable _) (extend y h))

lemma extend_strat_subtree y : (h.extend y).strat.pre.subtree = h.strat.pre.subtree := by
  congr! 2 <;> try rw [h.extend_num, h.take_num]
  apply extend_strat
lemma prefix_strat_subtree {G' p' y} (xy : x <+: y) (hG : G = G') (hp : p = p') :
  (h.of_prefix' xy hG hp).strat.pre.subtree = h.strat.pre.subtree := by
  subst hG hp; obtain ⟨z, rfl⟩ := xy; exact h.extend_strat_subtree z
lemma strat_eval_val_congr {p p'} (U U' : tree A) (hU : U = U') (hep : p = p')
  (S : Strategy U p) (S' : Strategy U' p')
  (h : HEq S S') (x : U) hp :
  (S x hp).val = (S' ⟨x.val, by subst hU; exact x.prop⟩ (by subst hU hep h; exact hp)).val := by
  subst hU hep h; rfl

lemma prefix_strat_apply {G' p' y} (xy : x <+: y) (hG : G = G') (hp : p = p') {a} (hpa) :
  have xy' : y.take (h.of_prefix' xy hG hp).num = x.take h.num := by
    rw [h.prefix_num xy hG hp]; obtain ⟨z, rfl⟩ := xy; rw [List.take_append_of_le_length (by simp)]
  ((h.of_prefix' xy hG hp).strat a hpa).val = (h.strat ⟨a.val, by as_aux_lemma =>
    subst hG; simpa [xy'] using a.prop⟩
      (by as_aux_lemma => subst hG hp; simpa [xy'] using hpa)).val := by
  have xy' : y.take (h.of_prefix' xy hG hp).num = x.take h.num := by
    rw [h.prefix_num xy hG hp]; obtain ⟨z, rfl⟩ := xy; rw [List.take_append_of_le_length (by simp)]
  subst hG hp; dsimp
  apply strat_eval_val_congr _ (G.residual (x.take h.num)).tree (by rw [xy']) (by rw [xy'])
  obtain ⟨z, rfl⟩ := xy; apply extend_strat
lemma prefix_strat_apply' {G' p' y} (xy : x <+: y) (hG : G = G') (hp : p = p') {a a'}
  (ha : a.val = a'.val) (hpa) :
  have xy' : y.take (h.of_prefix' xy hG hp).num = x.take h.num := by
    rw [h.prefix_num xy hG hp]; obtain ⟨z, rfl⟩ := xy; rw [List.take_append_of_le_length (by simp)]
  ((h.of_prefix' xy hG hp).strat a hpa).val = (h.strat a' (by
    as_aux_lemma => subst hG hp; simpa [xy', ha] using hpa)).val := by
  rw [h.prefix_strat_apply xy hG hp]; congr!

def shrink : WinningPrefix G p (x.take h.num) :=
  ⟨h.num, by simpa [List.take_take] using h.num_spec⟩
lemma shrink_num : h.shrink.num = h.num := by
  symm; simpa using h.shrink.extend_num (x.drop h.num)
lemma shrink_strat : HEq h.shrink.strat h.strat := by
  symm; apply HEq.trans _ <| h.shrink.extend_strat (x.drop h.num)
  congr!; simp

lemma lem1 {y} : (x.take h.num ++ y).take (h.shrink.extend y).num = x.take h.num := by
  rw [List.take_append_of_le_length, h.shrink.extend_num, h.shrink_num, List.take_take, min_self]
  simp [h.shrink.extend_num, h.shrink_num, h.num_le_length]
lemma lem2 {y} : (x.take h.num ++ y).drop (h.shrink.extend y).num = y := by
  rw [List.drop_append_of_le_length, h.shrink.extend_num, h.shrink_num]
    <;> simp [h.shrink.extend_num, h.shrink_num, h.num_le_length]
lemma val_cast {T y} (h : x = y) (a : subAt T x) (b : subAt T y) :
  cast (by rw [h]) a = b ↔ a.val = b.val := by subst h; simp
lemma val_cast' {T T' : tree A} {b : T} {b' : T'} (hT : T = T')
  (h : b = cast (by rw [hT]) b') (x : ExtensionsAt b) (y : ExtensionsAt b') :
  cast (by subst hT h; rfl) x = y ↔ x.val = y.val := by
    subst h hT; symm; apply Subtype.val_inj
lemma cast_val {T y} (h : x = y) (a : subAt T x) :
  (cast (by rw [h]) a : subAt T y).val = a.val := by
  subst h; rfl
lemma hEq_drop_take {y} (hy : y ∈ subAt G.tree (x.take h.num)) (hxy) :
  HEq (Tree.drop _ (h.shrink.extend y).num
  (⟨List.take h.num x ++ y, hxy⟩ : G.tree)) (⟨y, hy⟩ : subAt _ _) := by
  rw [← cast_eq_iff_heq (e := by simp [lem1])]; simp [val_cast, lem2, lem1]
universe u in
lemma congr_2_heq {α α'} {β : α → Prop} {γ : α → Type u} {β' : α → Prop} {γ' : α → Type u}
  {a : α} {a' : α'} (ha : HEq a a') (f : ∀ a : α, β a → γ a)
  (f' : ∀ a'' : α', β' (cast (by cases ha; rfl) a'') → γ' (cast (by cases ha; rfl) a''))
  (b : β a) (b' : β' (cast (by cases ha; rfl) a'))
  (hb : β = β') (hct : γ = γ') (hf : HEq f f') : HEq (f a b) (f' a' b') := by
  cases ha; subst hct hb; cases hf; rfl
universe u in
lemma congr_2_heq' {α α'} {β : α → Prop} {γ : α → Type u} {β' : α' → Prop} {γ' : α' → Type u}
  {a : α} {a' : α'} (ha : HEq a a') (f : ∀ a : α, β a → γ a)
  (f' : ∀ a' : α', β' a' → γ' a')
  (b : β a) (b' : β' (cast (by cases ha; rfl) a'))
  (hB : HEq β β') (hC : HEq γ γ') (hf : HEq f f') : HEq (f a b) (f' a' b') := by
  cases ha; apply congr_2_heq (hf := hf) (ha := by rfl)
  simpa using hB; simpa using hC
lemma extend_strat_apply {y} {a : (G.residual _).tree} {a' : (G.residual (x.take h.num)).tree}
  (ha : HEq a a') {hpa} {hpa'} :
  ((h.shrink.extend y).strat a hpa).val = (h.strat a' hpa').val := by
  have h' := val_cast' (by rw [lem1]) (by symm; rw [cast_eq_iff_heq]; exact ha.symm)
    ((h.shrink.extend y).strat a hpa) (h.strat a' hpa')
  apply h'.mp; apply cast_eq_iff_heq.mpr
  apply congr_2_heq' ha (h.shrink.extend y).strat h.strat
  · rw [lem1]
  · rw [lem1]
  · apply HEq.trans; apply h.shrink.extend_strat; apply h.shrink_strat
end WinningPrefix

variable (G p)
def winAsap : PreStrategy G.tree p := fun x hp ↦
  if h : WinningPrefix G p x.val then
    {ExtensionsAt.drop.symm <| h.strat (Tree.drop _ h.num x) (by synth_isPosition)}
  else Set.univ
lemma mem_winAsap_subtree_of_no_prefix
  {x} {a} (h : ¬ WinningPrefix G p x) (ha : x ++ [a] ∈ G.tree) :
  x ++ [a] ∈ (winAsap G p).subtree := by
  apply subtree_induction (S := ⊤) (by simpa); intro n hn _ hp
  simp [winAsap]; split_ifs with hW
  · cases h (by
      simp at hn
      simpa [List.take_append_of_le_length, hn] using hW.extend (x.drop n))
  · trivial
lemma mem_winAsap_iff {x : List A} (h : WinningPrefix G p x) {y : List A}
    (hy : x.take h.num ++ y ∈ G.tree) (hp : IsPosition (x.take h.num ++ y) p)
    (hy' : y ∈ (G.residual (x.take h.num)).tree)
    (hp' : IsPosition y (p.residual (x.take h.num))) (a : ExtensionsAt (⟨_, hy⟩ : G.tree)) :
    a ∈ winAsap G p ⟨x.take h.num ++ y, hy⟩ hp ↔ a.val = (h.strat ⟨y, hy'⟩ hp').val := by
  have h1 : winAsap G p ⟨x.take h.num ++ y, hy⟩ hp = _ := dif_pos (h.shrink.extend y)
  rw [h1, Set.mem_singleton_iff, ← h.extend_strat_apply (h.hEq_drop_take hy' hy)
    (hpa := by synth_isPosition)]
  exact ⟨fun h ↦ congr_arg Subtype.val h, fun h ↦ ExtensionsAt.ext h⟩
lemma winAsap_subtree {x} (h : WinningPrefix G p x) :
  Tree.subAt (winAsap G p).subtree (x.take h.num) = h.strat.pre.subtree := by
  ext y; induction' y using List.reverseRecOn with y a ih
  · simp; use ((winAsap G p).subtree_sub ·)
    intro h'; rcases h.num.eq_zero_or_eq_succ_pred with h'' | h''
    · simpa [h''] using h'
    · dsimp at h''
      have hlen : h.num - 1 < x.length := by have := h.num_le_length; omega
      rw [h'', ← List.take_concat_get' _ _ hlen]
      apply mem_winAsap_subtree_of_no_prefix
      · intro h'; have hl := h'.num_le_length
        simp [← h'.extend_num (y := x.drop (h.num - 1))] at hl
        omega
      · rwa [List.take_concat_get' _ _ hlen, ← h'']
  · by_cases hp : IsPosition y (p.residual (x.take h.num)) <;>
      (constructor <;> (intro h'; simp [mem_of_append h', - residual_tree] at ih))
    · have h'' : x.take h.num ++ y ++ [a] ∈ (winAsap G p).subtree := by
        rw [List.append_assoc]; exact h'
      rw [subtree_compatible_iff _ ⟨y, ih⟩ hp]
      obtain ⟨hT, h3⟩ := (subtree_compatible_iff _ ⟨x.take h.num ++ y, mem_of_append h''⟩
        (by as_aux_lemma => synth_isPosition)).mp h''
      refine ⟨(winAsap G p).subtree_sub h', ExtensionsAt.ext ?_⟩
      exact (mem_winAsap_iff G p h _ _ _ hp _).mp h3
    · change x.take h.num ++ (y ++ [a]) ∈ (winAsap G p).subtree
      rw [← List.append_assoc]
      obtain ⟨hT, h3⟩ := (subtree_compatible_iff _ ⟨y, mem_of_append h'⟩ hp).mp h'
      rw [subtree_compatible_iff _ ⟨x.take h.num ++ y, ih⟩
        (by as_aux_lemma => synth_isPosition)]
      refine ⟨by rw [List.append_assoc]; exact hT, ?_⟩
      exact (mem_winAsap_iff G p h _ _ _ hp _).mpr (congr_arg Subtype.val h3)
    · rw [subtree_fair _ ⟨y, ih⟩ (by as_aux_lemma => synth_isPosition)]
      exact (winAsap G p).subtree_sub h'
    · change x.take h.num ++ (y ++ [a]) ∈ (winAsap G p).subtree
      rw [← List.append_assoc,
        subtree_fair _ ⟨x.take h.num ++ y, ih⟩ (by as_aux_lemma => synth_isPosition),
        List.append_assoc]
      exact h.strat.pre.subtree_sub h'
lemma winAsap_body (x : body (winAsap G p).subtree)
  (h : ∃ n, WinningPrefix G p (x.val.take n)) :
  ⟨x.val, body_mono (subtree_sub _) x.prop⟩ ∈ p.payoff G := by
  obtain ⟨N, h⟩ := h; have hN : h.num ≤ N := by simpa using h.num_le_length
  suffices x.val.drop h.num ∈ body h.strat.pre.subtree by
    have hW := h.strat_winning this
    simp [hN] at hW; exact hW.2
  apply mem_body_of_take 0; intro n _
  rw [← winAsap_subtree]; simp [hN]
lemma winAsap_body' (x : body (winAsap G p).followUntilWon.subtree)
  (h : ∃ n, WinningPrefix G p (x.val.take n)) :
  ⟨x.val, body_mono (subtree_sub _) x.prop⟩ ∈ p.payoff G := by
  rcases followUntilWon_body _ x.prop with h' | h'
  · exact winAsap_body _ _ ⟨x.val, h'⟩ h
  · simpa [body_mono (subtree_sub _) x.prop] using h'
end

end GaleStewartGame.PreStrategy
