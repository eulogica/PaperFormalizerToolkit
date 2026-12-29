module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeTransitiveOmega
public import Toolkit.Foundations.SetTheory.MembershipDefinability
public import Mathlib.SetTheory.Ordinal.Family

/-!
# The reflection principle

Let S be an increasing sequence of sets indexed by the ordinals, which is continuous at limit
ordinals, and let W be the union of its terms. For each formula φ of set theory there are
arbitrarily large ordinals o such that φ has the same meaning in S(o) and in W. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.Reflection

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open BorelRealCode.Arithmetic (setMembershipModel)

universe u

/-- Two tuples with the same values are extended by the same value. -/
lemma snoc_val_eq {W W' : Set ZFSet.{u}} {n : ℕ} {v : Fin n → (setMembershipModel W).Carrier}
    {w : Fin n → (setMembershipModel W').Carrier} (h : ∀ i, (v i).1 = (w i).1)
    {x : (setMembershipModel W).Carrier} {y : (setMembershipModel W').Carrier} (hxy : x.1 = y.1)
    (i : Fin (n + 1)) : (Fin.snoc (α := fun _ ↦ (setMembershipModel W).Carrier) v x i).1 =
      (Fin.snoc (α := fun _ ↦ (setMembershipModel W').Carrier) w y i).1 := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · rw [Fin.snoc_last, Fin.snoc_last, hxy]
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, h]

/-- The ordinal o is not zero and closed under f. -/
def IsClosedUnder (f : Ordinal.{u} → Ordinal.{u}) (o : Ordinal.{u}) : Prop :=
  0 < o ∧ ∀ b < o, f b < o

/-- [There are arbitrarily large ordinals closed under a given function](goal). -/
theorem exists_isClosedUnder (f : Ordinal.{u} → Ordinal.{u}) (o₀ : Ordinal.{u}) :
    ∃ o, o₀ < o ∧ IsClosedUnder f o := by
  let g (b : Ordinal.{u}) : Ordinal.{u} := max (b + 1) (⨆ c : Set.Iio (b + 1), (f c.1 + 1))
  let s (n : ℕ) : Ordinal.{u} := g^[n] (o₀ + 1)
  have hs (n : ℕ) : s (n + 1) = g (s n) := Function.iterate_succ_apply' g n _
  have h0 : o₀ < ⨆ n, s n :=
    (Order.lt_add_one_iff.mpr le_rfl).trans_le (Ordinal.le_iSup s 0)
  refine ⟨⨆ n, s n, h0, bot_le.trans_lt h0, fun b hb ↦ ?_⟩
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hb
  refine lt_of_lt_of_le ?_ (Ordinal.le_iSup s (n + 1))
  rw [hs]
  have h1 := Ordinal.le_iSup (fun c : Set.Iio (s n + 1) ↦ f c.1 + 1)
    ⟨b, hn.trans (Order.lt_add_one_iff.mpr le_rfl)⟩
  exact (Order.lt_add_one_iff.mpr le_rfl).trans_le (h1.trans (le_max_right _ _))

variable {S : Ordinal.{u} → ZFSet.{u}} {W : Set ZFSet.{u}}

/-- [Reflection of one formula](goal): for each formula there is a function f on the ordinals such
that the formula has the same meaning in S(o) and in W whenever o is closed under f. -/
theorem exists_reflecting (hS : ∀ b c, b ≤ c → S b ⊆ S c)
    (hlim : ∀ o, 0 < o → (∀ b < o, b + 1 < o) → ∀ x ∈ S o, ∃ b < o, x ∈ S b)
    (hW : ∀ x, x ∈ W ↔ ∃ o, x ∈ S o) {n : ℕ} (φ : MembershipLanguage.BoundedFormula Empty n) :
    ∃ f : Ordinal.{u} → Ordinal.{u}, ∀ o, IsClosedUnder f o →
      ∀ (v : Fin n → (setMembershipModel {x | x ∈ S o}).Carrier)
        (w : Fin n → (setMembershipModel W).Carrier), (∀ i, (v i).1 = (w i).1) →
          ((setMembershipModel {x | x ∈ S o}).realizesBounded φ v ↔
            (setMembershipModel W).realizesBounded φ w) := by
  classical
  induction φ with
  | falsum => exact ⟨id, fun o _ v w _ ↦ Iff.rfl⟩
  | equal t s =>
    refine ⟨id, fun o _ v w hvw ↦ ?_⟩
    obtain (e | i) | f := t
    · exact e.elim
    · obtain (e | j) | f := s
      · exact e.elim
      · change v i = v j ↔ w i = w j
        exact ⟨fun h ↦ Subtype.ext ((hvw i).symm.trans ((congrArg Subtype.val h).trans (hvw j))),
          fun h ↦ Subtype.ext ((hvw i).trans ((congrArg Subtype.val h).trans (hvw j).symm))⟩
      · exact nomatch f
    · exact nomatch f
  | @rel m l R ts =>
    refine ⟨id, fun o _ v w hvw ↦ ?_⟩
    match l, R with
    | 2, R =>
      obtain ⟨t, ht⟩ : ∃ t, ts 0 = t := ⟨_, rfl⟩
      obtain ⟨s, hs⟩ : ∃ s, ts 1 = s := ⟨_, rfl⟩
      obtain (e | i) | f := t
      · exact e.elim
      · obtain (e | j) | f := s
        · exact e.elim
        · have h1 (M : MembershipModel.{u + 1}) (v : Fin m → M.Carrier) :
              M.realizesBounded (BoundedFormula.rel (L := MembershipLanguage) R ts) v ↔
                M.mem (v i) (v j) := by
            change M.mem ((ts 0).realize _) ((ts 1).realize _) ↔ _
            rw [ht, hs]
            exact Iff.rfl
          rw [h1, h1]
          change (v i).1 ∈ (v j).1 ↔ (w i).1 ∈ (w j).1
          rw [hvw, hvw]
        · exact nomatch f
      · exact nomatch f
  | imp φ ψ ihφ ihψ =>
    obtain ⟨f, hf⟩ := ihφ
    obtain ⟨g, hg⟩ := ihψ
    exact ⟨fun b ↦ max (f b) (g b), fun o ho v w hvw ↦ imp_congr
      (hf o ⟨ho.1, fun b hb ↦ (le_max_left _ _).trans_lt (ho.2 b hb)⟩ v w hvw)
      (hg o ⟨ho.1, fun b hb ↦ (le_max_right _ _).trans_lt (ho.2 b hb)⟩ v w hvw)⟩
  | @all n φ ih =>
    obtain ⟨f, hf⟩ := ih
    -- The least stage with a counterexample.
    have hex (b : Ordinal.{u}) (w : Fin n → (setMembershipModel {x | x ∈ S b}).Carrier) :
        ∃ c, ∀ w' : Fin n → (setMembershipModel W).Carrier, (∀ i, (w i).1 = (w' i).1) →
          (∃ x, ¬ (setMembershipModel W).realizesBounded φ (Fin.snoc w' x)) →
            ∃ x, x.1 ∈ S c ∧ ¬ (setMembershipModel W).realizesBounded φ (Fin.snoc w' x) := by
      by_cases h : ∃ w' : Fin n → (setMembershipModel W).Carrier, (∀ i, (w i).1 = (w' i).1) ∧
          ∃ x, ¬ (setMembershipModel W).realizesBounded φ (Fin.snoc w' x)
      · obtain ⟨w', hw', x, hx⟩ := h
        obtain ⟨c, hc⟩ := (hW _).mp x.2
        refine ⟨c, fun w'' hw'' _ ↦ ⟨x, hc, ?_⟩⟩
        rwa [show w'' = w' from funext fun i ↦ Subtype.ext ((hw'' i).symm.trans (hw' i))]
      · exact ⟨0, fun w' hw' hx ↦ (h ⟨w', hw', hx⟩).elim⟩
    choose c hc using hex
    have hsmall (b : Ordinal.{u}) :
        Small.{u} (Fin n → (setMembershipModel {x | x ∈ S b}).Carrier) :=
      let _ : Small.{u} (setMembershipModel {x | x ∈ S b}).Carrier :=
        inferInstanceAs (Small.{u} {x // x ∈ S b})
      small_Pi _
    refine ⟨fun b ↦ max (max (f b) (b + 1)) (⨆ w, c b w), fun o ho v w hvw ↦ ?_⟩
    have ho1 : ∀ b < o, b + 1 < o := fun b hb ↦
      ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (ho.2 b hb)
    have hfo : IsClosedUnder f o := ⟨ho.1, fun b hb ↦
      ((le_max_left _ _).trans (le_max_left _ _)).trans_lt (ho.2 b hb)⟩
    constructor
    · intro h
      by_contra hcon
      have hcon : ∃ x, ¬ (setMembershipModel W).realizesBounded φ (Fin.snoc w x) :=
        not_forall.mp hcon
      -- The parameters lie in an earlier stage.
      obtain ⟨b, hb, hvb⟩ : ∃ b < o, ∀ i, (v i).1 ∈ S b := by
        choose b hb hvb using fun i ↦ hlim o ho.1 ho1 _ (v i).2
        refine ⟨Finset.univ.sup b, (Finset.sup_lt_iff ho.1).mpr fun i _ ↦ hb i, fun i ↦ ?_⟩
        exact hS _ _ (Finset.le_sup (Finset.mem_univ i)) (hvb i)
      obtain ⟨x, hx, hx'⟩ := hc b (fun i ↦ ⟨(v i).1, hvb i⟩) w hvw hcon
      have hxo : x.1 ∈ S o := by
        have h1 : c b (fun i ↦ ⟨(v i).1, hvb i⟩) ≤ ⨆ w, c b w :=
          @Ordinal.le_iSup _ (c b) (hsmall b) _
        exact hS _ _ (h1.trans ((le_max_right _ _).trans (ho.2 b hb).le)) hx
      exact hx' ((hf o hfo _ _ (snoc_val_eq hvw (x := ⟨x.1, hxo⟩) (y := x) rfl)).mp (h _))
    · intro h x
      exact (hf o hfo _ _ (snoc_val_eq hvw (x := x) (y := ⟨x.1, (hW _).mpr ⟨o, x.2⟩⟩)
        rfl)).mpr (h _)

/-- **Reflection principle**: for [each formula](hyp:φ) and [each ordinal o₀](hyp:o₀) [there is an
ordinal o > o₀ such that the formula has the same meaning in S(o) and in W](goal). -/
theorem exists_reflecting_stage (hS : ∀ b c, b ≤ c → S b ⊆ S c)
    (hlim : ∀ o, 0 < o → (∀ b < o, b + 1 < o) → ∀ x ∈ S o, ∃ b < o, x ∈ S b)
    (hW : ∀ x, x ∈ W ↔ ∃ o, x ∈ S o) {n : ℕ} (φ : MembershipLanguage.BoundedFormula Empty n)
    (o₀ : Ordinal.{u}) :
    ∃ o, o₀ < o ∧ ∀ (v : Fin n → (setMembershipModel {x | x ∈ S o}).Carrier)
      (w : Fin n → (setMembershipModel W).Carrier), (∀ i, (v i).1 = (w i).1) →
        ((setMembershipModel {x | x ∈ S o}).realizesBounded φ v ↔
          (setMembershipModel W).realizesBounded φ w) := by
  obtain ⟨f, hf⟩ := exists_reflecting hS hlim hW φ
  obtain ⟨o, ho, ho'⟩ := exists_isClosedUnder f o₀
  exact ⟨o, ho, hf o ho'⟩

end Papers.DixmierSpectra260926319v2.Certificate.Reflection
