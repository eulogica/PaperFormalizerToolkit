module

public import Papers.DixmierSpectra260926319v2.Certificate.CHLimitTransitionComposition

/-!
# Extending the limit transitions from a cofinal sequence

For a stage omitted from the cofinal sequence, compose its transition
to a later selected stage with that stage's transition to the limit.
Comparison at a common later selected stage proves independence of the
choice and coherence with all the original transitions.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

section Composition

variable {X Y T S D A : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace T] [StandardBorelSpace T]
  [MeasurableSpace S] [StandardBorelSpace S] [MeasurableSpace D] [StandardBorelSpace D]
  [MeasurableSpace A] [StandardBorelSpace A]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  {a : CHQuotientStage (T := T) P R} {b : CHQuotientStage (T := S) P R}
  {c : CHQuotientStage (T := D) P R} {d : CHQuotientStage (T := A) P R}

/-- Association of transition composition follows from association of the bonds. -/
theorem CHStageExtension.trans_assoc (ab : CHStageExtension a b) (bc : CHStageExtension b c)
    (cd : CHStageExtension c d) : (ab.trans bc).trans cd = ab.trans (bc.trans cd) :=
  CHStageExtension.ext_bond _ _ rfl

theorem CHStageExtension.refl_trans (ab : CHStageExtension a b) :
    (CHStageExtension.refl a).trans ab = ab :=
  CHStageExtension.ext_bond _ _ rfl

end Composition

section Cofinal

variable {ι X Y D : Type*} [Preorder ι] [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace D] [StandardBorelSpace D]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  {T : ι → Type*} [∀ i, MeasurableSpace (T i)] [∀ i, StandardBorelSpace (T i)]

/-- A coherent family of limit transitions along an increasing cofinal
sequence extends to the entire history, preserving the selected
transitions. This applies in particular to stages below a countable
limit ordinal. -/
theorem exists_limitExtensions_of_cofinal
    (stages : ∀ i, CHQuotientStage (T := T i) P R)
    (earlier : ∀ i j, i ≤ j → CHStageExtension (stages i) (stages j))
    (hRefl : ∀ i, earlier i i le_rfl = CHStageExtension.refl (stages i))
    (hTrans : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
      (earlier i j hij).trans (earlier j k hjk) = earlier i k (hij.trans hjk))
    (s : ℕ → ι) (hs : Monotone s) (hCofinal : ∀ i, ∃ n, i ≤ s n)
    (next : CHQuotientStage (T := D) P R)
    (selected : ∀ n, CHStageExtension (stages (s n)) next)
    (hSelected : ∀ m n (h : m ≤ n),
      (earlier (s m) (s n) (hs h)).trans (selected n) = selected m) :
    ∃ F : ∀ i, CHStageExtension (stages i) next,
      (∀ n, F (s n) = selected n) ∧
      ∀ i j (h : i ≤ j), (earlier i j h).trans (F j) = F i := by
  let extendAt (i : ι) (n : ℕ) (h : i ≤ s n) : CHStageExtension (stages i) next :=
    (earlier i (s n) h).trans (selected n)
  have hLater (i : ι) (m n : ℕ) (hmn : m ≤ n) (hi : i ≤ s m) :
      extendAt i m hi = extendAt i n (hi.trans (hs hmn)) := by
    change (earlier i (s m) hi).trans (selected m) =
      (earlier i (s n) (hi.trans (hs hmn))).trans (selected n)
    rw [← hSelected m n hmn, ← CHStageExtension.trans_assoc, hTrans]
  have hIndependent (i : ι) (m n : ℕ) (hm : i ≤ s m) (hn : i ≤ s n) :
      extendAt i m hm = extendAt i n hn :=
    (hLater i m (max m n) (le_max_left m n) hm).trans
      (hLater i n (max m n) (le_max_right m n) hn).symm
  let F (i : ι) := extendAt i (Classical.choose (hCofinal i)) (Classical.choose_spec (hCofinal i))
  have hChoice (i : ι) (n : ℕ) (hi : i ≤ s n) : F i = extendAt i n hi :=
    hIndependent i _ _ _ _
  refine ⟨F, ?_, ?_⟩
  · intro n
    calc
      F (s n) = (earlier (s n) (s n) le_rfl).trans (selected n) :=
        hChoice (s n) n le_rfl
      _ = (CHStageExtension.refl (stages (s n))).trans (selected n) :=
        congrArg (fun E : CHStageExtension (stages (s n)) (stages (s n)) =>
          E.trans (selected n)) (hRefl (s n))
      _ = selected n := CHStageExtension.refl_trans _
  · intro i j hij
    obtain ⟨n, hj⟩ := hCofinal j
    calc
      (earlier i j hij).trans (F j) = (earlier i j hij).trans (extendAt j n hj) :=
        congrArg (fun E => (earlier i j hij).trans E) (hChoice j n hj)
      _ = extendAt i n (hij.trans hj) := by
        change (earlier i j hij).trans ((earlier j (s n) hj).trans (selected n)) =
          (earlier i (s n) (hij.trans hj)).trans (selected n)
        rw [← CHStageExtension.trans_assoc, hTrans]
      _ = F i := (hChoice i n (hij.trans hj)).symm

end Cofinal

end Papers.DixmierSpectra260926319v2.Certificate
