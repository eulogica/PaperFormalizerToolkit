/-
Adapted from BorelDet/Proof/borel_determinacy.lean of Sven Manthe's formalization of
Borel determinacy,
https://github.com/sven-manthe/A-formalization-of-Borel-determinacy-in-Lean, at commit
42bc874b2357ca7e7573b31854a0d09761e11e41, Apache License 2.0 (see BorelDeterminacy/LICENSE.txt).
Changed: ported to the Lean and Mathlib versions of this repository and to the module system.
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Toolkit.Foundations.BorelDeterminacy.Proof.Zero.Strat
public import Toolkit.Foundations.BorelDeterminacy.Proof.One.Strat
public import Toolkit.Foundations.BorelDeterminacy.Proof.CoveringLim

/-!
# Borel determinacy

Martin's theorem: Gale–Stewart games with a Borel payoff set are determined.
-/

@[expose] public section

namespace GaleStewartGame
open Descriptive Tree Covering Stream'.Discrete
open Classical MeasureTheory CategoryTheory
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace BorelDet
variable {A : Type*} {G : Game A} {k : ℕ} (hyp : Hyp G k)
abbrev Gh : Games := ⟨A, G, hyp.pruned, hyp.nonempty⟩
abbrev G'h : Games := ⟨A', G', gameTree_isPruned, gameTree_ne⟩
def treeCov : (G'h hyp).tree ⟶ (Gh hyp).tree where
  toHom := π
  str := {
    toFun := by rintro (_ | _) <;> [apply Zero.stratMap; apply One.stratMap]
    con := by rintro (_ | _) _ _ _ _ <;> rfl
  }
  h_body := by rintro (_ | _); apply Zero.body_stratMap; apply One.body_stratMap
def gameCov : Games.Covering (G'h hyp) (Gh hyp) where
  toCovering := treeCov hyp
  hpre := game_payoff hyp
lemma main_lemma {G : Games} (hC : IsClosed G.2.1.payoff) : G.IsUnravelable :=
  fun k ↦ ⟨G'h (k := k) ⟨hC, G.2.2.1, G.2.2.2⟩, gameCov _, by
    unfold gameCov treeCov; use by synth_fixing
    rintro (_ | _) <;> (ext; dsimp only [Zero.stratMap, One.stratMap]) <;>
      (split_ifs <;> ((try omega) <;> rfl)), payoff_clopen⟩
end BorelDet
namespace BorelDet'

variable (T : PTrees.{u}) (W : Set (body T.1.2)) {n : ℕ}
@[simps] def extendToGame : Games where
  fst := T.1.1
  snd := {
    fst := {
      tree := T.1.2
      payoff := W
    }
    snd := T.2
  }

/-- a slight strengthening of Martin's notion of unravelable games to facilitate Borel induction -/
def UniversallyUnravelable :=
  ∀ ⦃T'⦄ (f : T' ⟶ T), (extendToGame T' <| (bodyFunctor.map f.toHom)⁻¹' W).IsUnravelable
lemma unravelable_complement (h : UniversallyUnravelable T W) :
  UniversallyUnravelable T Wᶜ := by
  intro _ f n; obtain ⟨G, f, ht, hc⟩ := h f n
  use extendToGame G.tree (Subtype.val⁻¹' G.2.1.payoff)ᶜ
  use { toCovering := f.toCovering, hpre := (by
    simp [Set.compl_eq_univ_sdiff]; rw [← f.hpre]; rfl) }, ht
  simpa [Set.compl_eq_univ_sdiff] using hc.compl
lemma closed_unravelable (h : IsClosed W) : UniversallyUnravelable T W := by
  intro T' f; apply BorelDet.main_lemma
  simpa using h.preimage (LenHom.bodyMap_continuous f.toHom)
lemma open_unravelable (h : IsOpen W) : UniversallyUnravelable T W := by
  rw [← compl_compl W]; apply unravelable_complement; apply closed_unravelable
  exact isClosed_compl_iff.mpr h
lemma unravelable_preimage {T' T : PTrees.{u}} (f : T' ⟶ T) W (h : UniversallyUnravelable T W) :
  UniversallyUnravelable T' ((bodyFunctor.map f.toHom)⁻¹' W) := by
  intro _ g; simpa using h (g ≫ f)

structure PartiallyUnravelled (n : ℕ) where
  carrier : PTrees.{u}
  sets : ℕ → PSigma (UniversallyUnravelable carrier)
  unrav : ∀ m < n, IsOpen (sets m).1
def PartiallyUnravelled.continue (G : PartiallyUnravelled n) (k : ℕ) :
  Σ' (G' : PartiallyUnravelled (n + 1)) (f : G'.carrier ⟶ G.carrier),
  Covering.Fixing (k + n) f ∧
  ∀ n, (G'.sets n).1 = (bodyFunctor.map f.toHom)⁻¹' (G.sets n).1 := by
  apply choice
  have ⟨car, ⟨f, ⟨hf, h⟩⟩⟩ := (G.sets n).2 (𝟙 G.carrier) (k + n)
  constructor
  use {
    carrier := car.tree
    sets := fun n ↦ ⟨(bodyFunctor.map f.toHom)⁻¹' (G.sets n).1,
      unravelable_preimage _ _ (G.sets n).2⟩
    unrav := by
      intro m hm; rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
      · exact (G.unrav m hm).preimage (LenHom.bodyMap_continuous f.toHom)
      · have hf := f.hpre
        have he : (bodyFunctor.map (Covering.toHom (𝟙 G.carrier)))⁻¹' (G.sets m).1 =
            (G.sets m).1 := by
          rw [id_covering_toHom, CategoryTheory.Functor.map_id]; rfl
        have h2 := (congr_arg (fun s ↦ (bodyFunctor.map f.toHom)⁻¹' s) he).symm.trans hf
        change IsOpen ((bodyFunctor.map f.toHom)⁻¹' (G.sets m).1)
        exact (congr_arg IsOpen h2).mpr h.isOpen
  }, f.toCovering, hf, fun _ ↦ rfl
variable (G : PartiallyUnravelled.{u} 0) (k : ℕ)
def unravel_nth : ∀ n, PartiallyUnravelled n
  | 0 => G
  | n + 1 => ((unravel_nth n).continue k).1
def unravelFunctor : ℕᵒᵖ ⥤ PTrees :=
  nat_free_cat.symm ⟨fun n ↦ (unravel_nth G k n).carrier,
    fun n ↦ ((unravel_nth G k n).continue k).2.1⟩
lemma unravelFunctor_succ n :
  (unravelFunctor G k).map (homOfLE (Nat.le_succ n)).op
    = ((unravel_nth G k n).continue k).2.1 := by
  show (nat_free_cat (unravelFunctor G k)).2 _ = _
  simp [unravelFunctor]
lemma unravelFunctor_fixing n :
  Covering.Fixing (k + n) ((unravelFunctor G k).map (homOfLE (Nat.le_succ n)).op) := by
  simpa [unravelFunctor_succ] using ((unravel_nth G k n).continue k).2.2.1
lemma unravelFunctor_preimage m n :
  (Tree.bodyFunctor.map
    ((unravelFunctor G k).map (homOfLE (by simp : 0 ≤ n)).op).toHom)⁻¹' (G.sets m).1
  = ((unravel_nth G k n).sets m).1 := by
  induction' n with n ih
  · simp [unravel_nth]
  · have : (homOfLE (by simp : 0 ≤ n + 1)).op
      = (homOfLE (Nat.le_succ n)).op ≫ (homOfLE (by simp : 0 ≤ n)).op :=
      by apply Subsingleton.elim
    simp only [this, CategoryTheory.Functor.map_comp, unravelFunctor_succ, comp_covering_toHom,
      cat_preimage_comp]
    exact (congr_arg _ ih).trans (((unravel_nth G k n).continue k).2.2.2 m).symm
def unravelLim : Limits.Cone (unravelFunctor G k) :=
  limCone (unravelFunctor_fixing G k)
lemma unravelLim_fixing : Covering.Fixing k ((unravelLim G k).π.app ⟨0⟩) :=
  limCone_fixing (unravelFunctor_fixing G k) 0

set_option synthInstance.maxHeartbeats 40000 in
/-- the σ-algebra of universally unravelable sets -/
@[implicit_reducible] def unravelableAsMeasurable : MeasurableSpace (Tree.body T.1.2) where
  MeasurableSet' := UniversallyUnravelable T
  measurableSet_empty := open_unravelable T ∅ isOpen_empty
  measurableSet_compl := unravelable_complement T
  measurableSet_iUnion := by
    intro W hW T' f k
    let G0: PartiallyUnravelled 0 := {
      carrier := T'
      sets := fun n ↦ ⟨(Tree.bodyFunctor.map f.toHom)⁻¹' (W n), unravelable_preimage _ _ (hW n)⟩
      unrav := by simp
    }
    let F := unravelFunctor G0 k
    let G := (unravelLim G0 k).pt; let π := (unravelLim G0 k).π
    have hO : IsOpen ((Tree.bodyFunctor.map (π.app ⟨0⟩).toHom)⁻¹'
      ((Tree.bodyFunctor.map f.toHom)⁻¹' (⋃i, W i))) := by
      simp_rw [Set.preimage_iUnion]; apply isOpen_iUnion; intro n
      have hnat : π.app ⟨0⟩ = π.app ⟨n + 1⟩ ≫ F.map (homOfLE (by omega)).op := by
        rw [Limits.Cone.w]
      simp_rw [hnat, comp_covering_toHom, Functor.map_comp, cat_preimage_comp]
      erw [unravelFunctor_preimage]
      exact ((unravel_nth G0 k (n + 1)).unrav n (by omega)).preimage
        (Tree.LenHom.bodyMap_continuous _)
    obtain ⟨G', g, hgT, _⟩ := open_unravelable _ _ hO (𝟙 _) k
    let gc : G'.tree ⟶ G := g.toCovering
    use G', {
      toCovering := gc ≫ π.app ⟨0⟩
      hpre := by rw [← g.hpre]; simp [gc]; rfl
    }, fixing_comp k gc _ hgT <| unravelLim_fixing G0 k

lemma borel_unravelable : borel _ ≤ unravelableAsMeasurable T :=
  MeasurableSpace.generateFrom_le <| open_unravelable T
end BorelDet'

/-- Borel games on a non-empty pruned tree are determined. -/
lemma Games.borel_determinacy (G : Games) (h : MeasurableSet[borel _] G.2.1.payoff) :
  G.2.1.IsDetermined := by
  simpa [BorelDet'.extendToGame] using
    (BorelDet'.borel_unravelable G.tree _ h (𝟙 G.tree)).isDetermined
/-- **Borel determinacy** (Martin): a Gale–Stewart game on a pruned tree is determined if its
payoff set is Borel in the space of branches of the tree. -/
theorem borel_determinacy {A : Type*} {G : Game A}
  (hB : MeasurableSet[borel _] G.payoff) (hP : Tree.IsPruned G.tree) : G.IsDetermined := by
  by_cases h : [] ∈ G.tree
  · exact Games.borel_determinacy ⟨A, G, hP, h⟩ hB
  · rw [G.empty_of_tree (by simpa)]
    exact ⟨Player.zero, PreStrategy.existsWinning_empty⟩

end
end GaleStewartGame

#print axioms GaleStewartGame.borel_determinacy
