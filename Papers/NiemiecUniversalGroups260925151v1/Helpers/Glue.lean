module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Amalgamation
public import Mathlib.Analysis.Normed.Group.SeparationQuotient

/-! Gluing two valued groups along a third: infimal convolutions of group values. -/

@[expose] public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v w
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology

section Seminorms

variable {D₁ : Type u} {D₂ : Type v} {E : Type w} [AddCommGroup D₁] [AddCommGroup D₂]
  [AddCommGroup E] (p₁ : AddGroupSeminorm D₁) (p₂ : AddGroupSeminorm D₂)
  (γ : AddGroupSeminorm E) (α : E →+ D₁) (β : E →+ D₂)

/-- For [a pair](hyp:z) and [an element of the gluing group](hyp:e), the [cost](goal) of moving
the pair along the gluing element and then to zero. -/
def glueCost (z : D₁ × D₂) (e : E) : ℝ := p₁ (z.1 - α e) + γ e + p₂ (z.2 + β e)

/-- [Costs are nonnegative](goal). -/
lemma glueCost_nonneg (z : D₁ × D₂) (e : E) : 0 ≤ glueCost p₁ p₂ γ α β z e := by
  unfold glueCost
  positivity

/-- [The costs of a pair are bounded below](goal). -/
lemma glueCost_bddBelow (z : D₁ × D₂) : BddBelow (Set.range (glueCost p₁ p₂ γ α β z)) :=
  ⟨0, by rintro _ ⟨e, rfl⟩; exact glueCost_nonneg p₁ p₂ γ α β z e⟩

/-- Given [semivalues on two groups](hyp:p₁,p₂) and [a semivalue on a third
group](hyp:γ) with [homomorphisms into both](hyp:α,β), the [glued semivalue](goal) on the product
is the least cost of a pair. In the glued metric the images of an element of the third group are at
distance at most its semivalue. -/
noncomputable def glueSeminorm : AddGroupSeminorm (D₁ × D₂) where
  toFun z := ⨅ e : E, glueCost p₁ p₂ γ α β z e
  map_zero' := by
    refine le_antisymm (ciInf_le_of_le (glueCost_bddBelow p₁ p₂ γ α β 0) 0 ?_)
      (le_ciInf fun e ↦ glueCost_nonneg p₁ p₂ γ α β 0 e)
    simp [glueCost]
  add_le' z z' := by
    refine le_ciInf_add_ciInf fun e e' ↦ ?_
    refine ciInf_le_of_le (glueCost_bddBelow p₁ p₂ γ α β (z + z')) (e + e') ?_
    have h1 : p₁ ((z + z').1 - α (e + e')) ≤ p₁ (z.1 - α e) + p₁ (z'.1 - α e') := by
      rw [Prod.fst_add, map_add α, add_sub_add_comm]
      exact map_add_le_add p₁ _ _
    have h2 : p₂ ((z + z').2 + β (e + e')) ≤ p₂ (z.2 + β e) + p₂ (z'.2 + β e') := by
      rw [Prod.snd_add, map_add β, add_add_add_comm]
      exact map_add_le_add p₂ _ _
    have h3 := map_add_le_add γ e e'
    unfold glueCost
    linarith
  neg' z := by
    refine (Equiv.neg E).iInf_congr fun e ↦ ?_
    have h1 : (-z).1 - α e = -(z.1 - α (-e)) := by
      rw [map_neg, Prod.fst_neg]
      abel
    have h2 : (-z).2 + β e = -(z.2 + β (-e)) := by
      rw [map_neg, Prod.snd_neg]
      abel
    simp only [glueCost, Equiv.neg_apply]
    rw [h1, h2, map_neg_eq_map p₁, map_neg_eq_map p₂, map_neg_eq_map γ]

/-- [The glued semivalue is at most the cost along any element](goal). -/
lemma glueSeminorm_le (z : D₁ × D₂) (e : E) :
    glueSeminorm p₁ p₂ γ α β z ≤ p₁ (z.1 - α e) + γ e + p₂ (z.2 + β e) :=
  ciInf_le (glueCost_bddBelow p₁ p₂ γ α β z) e

variable {p₁ p₂ γ α β} in
/-- [A lower bound of all costs](hyp:h) is [a lower bound of the glued semivalue](goal). -/
lemma le_glueSeminorm {z : D₁ × D₂} {t : ℝ}
    (h : ∀ e, t ≤ p₁ (z.1 - α e) + γ e + p₂ (z.2 + β e)) : t ≤ glueSeminorm p₁ p₂ γ α β z :=
  le_ciInf h

/-- [The glued semivalue of a pair is at most the sum of the semivalues](goal). -/
lemma glueSeminorm_le_add (z : D₁ × D₂) : glueSeminorm p₁ p₂ γ α β z ≤ p₁ z.1 + p₂ z.2 := by
  simpa using glueSeminorm_le p₁ p₂ γ α β z 0

/-- [The images of an element of the gluing group have glued distance at most its
semivalue](goal). -/
lemma glueSeminorm_diag_le (e : E) : glueSeminorm p₁ p₂ γ α β (α e, -β e) ≤ γ e := by
  simpa using glueSeminorm_le p₁ p₂ γ α β (α e, -β e) e

variable {p₁ p₂ γ α β} in
/-- If [the first semivalue exceeds the second by at most the semivalue of the gluing
element](hyp:h), then [the glued semivalue extends the first semivalue](goal). -/
lemma glueSeminorm_inl (h : ∀ e, p₁ (α e) ≤ p₂ (β e) + γ e) (x : D₁) :
    glueSeminorm p₁ p₂ γ α β (x, 0) = p₁ x := by
  refine le_antisymm (by simpa using glueSeminorm_le_add p₁ p₂ γ α β (x, 0))
    (le_glueSeminorm fun e ↦ ?_)
  have h1 := map_add_le_add p₁ (x - α e) (α e)
  rw [sub_add_cancel] at h1
  simp only [zero_add]
  linarith [h e]

variable {p₁ p₂ γ α β} in
/-- If [the second semivalue exceeds the first by at most the semivalue of the gluing
element](hyp:h), then [the glued semivalue extends the second semivalue](goal). -/
lemma glueSeminorm_inr (h : ∀ e, p₂ (β e) ≤ p₁ (α e) + γ e) (y : D₂) :
    glueSeminorm p₁ p₂ γ α β (0, y) = p₂ y := by
  refine le_antisymm (by simpa using glueSeminorm_le_add p₁ p₂ γ α β (0, y))
    (le_glueSeminorm fun e ↦ ?_)
  have h1 := map_add_le_add p₂ (y + β e) (-β e)
  rw [add_neg_cancel_right, map_neg_eq_map] at h1
  simp only [zero_sub, map_neg_eq_map]
  linarith [h e]

/-- For [a finite gluing group](hyp:E), [the least cost is attained](goal). -/
lemma exists_glueSeminorm_eq [Finite E] (z : D₁ × D₂) :
    ∃ e, glueSeminorm p₁ p₂ γ α β z = p₁ (z.1 - α e) + γ e + p₂ (z.2 + β e) := by
  obtain ⟨e, he⟩ := exists_eq_ciInf_of_finite (f := glueCost p₁ p₂ γ α β z)
  exact ⟨e, he.symm⟩

/-- For [a semivalue](hyp:t) and [a nonnegative bound](hyp:hc), the [truncated semivalue](goal)
is the minimum of the bound and the semivalue. -/
noncomputable def truncSeminorm {A : Type u} [AddCommGroup A] (t : AddGroupSeminorm A) (c : ℝ)
    (hc : 0 ≤ c) : AddGroupSeminorm A where
  toFun x := min c (t x)
  map_zero' := by simp [hc]
  neg' x := by simp
  add_le' x y := by
    have hx := apply_nonneg t x
    have hy := apply_nonneg t y
    have hxy := map_add_le_add t x y
    rcases le_total c (t x) with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min hc hy))
    · rcases le_total c (t y) with h' | h'
      · rw [min_eq_left h']
        exact (min_le_left _ _).trans (le_add_of_nonneg_left (le_min hc hx))
      · rw [min_eq_right h, min_eq_right h']
        exact (min_le_right _ _).trans hxy

/-- [The truncated semivalue is the minimum of the bound and the semivalue](goal). -/
lemma truncSeminorm_apply {A : Type u} [AddCommGroup A] (t : AddGroupSeminorm A) {c : ℝ}
    (hc : 0 ≤ c) (x : A) : truncSeminorm t c hc x = min c (t x) := rfl

end Seminorms

/-- [Every group with a semivalue has a quotient on which the semivalue becomes a
value](goal). -/
theorem exists_normed_quotient {A : Type u} [AddCommGroup A] (t : AddGroupSeminorm A) :
    ∃ (D : Type u) (_ : NormedAddCommGroup D) (q : A →+ D),
      Function.Surjective q ∧ ∀ a, ‖q a‖ = t a := by
  let _ : SeminormedAddCommGroup A := t.toSeminormedAddCommGroup
  exact ⟨SeparationQuotient A, inferInstance, SeparationQuotient.mkAddMonoidHom,
    SeparationQuotient.surjective_mk, fun a ↦ SeparationQuotient.norm_mk a⟩

section Classes

/-- For [a diameter parameter](hyp:r), [an exponent parameter](hyp:N) and [an abelian group with
an invariant norm](hyp:A), [membership in the class of the parameters](goal) means that the group
is [separable](step:1), that [the norms of the multiples of an element grow
sublinearly](step:2), that [the norm is at most one when the diameter parameter is one](step:3),
and that [the exponent parameter annihilates the group](step:4). -/
structure InNormedClass (r : ℝ≥0∞) (N : ℕ) (A : Type u) [NormedAddCommGroup A] : Prop where
  separable : SeparableSpace A
  sublinear : ∀ x : A, Tendsto (fun n : ℕ ↦ ‖n • x‖ / (n : ℝ)) atTop (𝓝 0)
  bounded : r = 1 → ∀ x : A, ‖x‖ ≤ 1
  exponent : ∀ x : A, N • x = 0

/-- [The class of valued groups can be expressed by the norms](goal). -/
lemma inValuedClass_iff {G : Type u} [AddCommGroup G] (p : AddGroupNorm G) (r : ℝ≥0∞) {N : ℕ}
    (hN : ValidExponentParameter N) :
    InValuedClass G p r N ↔ InNormedClass r N (WithValue G p) := by
  unfold InValuedClass
  constructor
  · intro h
    split_ifs at h with h2
    · exact ⟨h.1.separable.separable, h.1.sublinear.sublinear, h.1.bounded, h.2⟩
    · obtain rfl : N = 0 := hN.resolve_right h2
      exact ⟨h.separable.separable, h.sublinear.sublinear, h.bounded, fun x ↦ zero_smul ℕ x⟩
  · intro h
    split_ifs with h2
    · exact ⟨⟨⟨h.separable⟩, ⟨h.sublinear⟩, h.bounded⟩, h.exponent⟩
    · exact ⟨⟨h.separable⟩, ⟨h.sublinear⟩, h.bounded⟩

/-- A group is in a class if it is [generated by the images of two members of the
class](hyp:hsurj) under [homomorphisms that do not increase norms](hyp:h₁,h₂) and [satisfies the
bound](hyp:hb). -/
lemma InNormedClass.of_sum {r r₁ r₂ : ℝ≥0∞} {N : ℕ} {D₁ : Type u} {D₂ : Type v} {D : Type w}
    [NormedAddCommGroup D₁] [NormedAddCommGroup D₂] [NormedAddCommGroup D]
    (hD₁ : InNormedClass r₁ N D₁) (hD₂ : InNormedClass r₂ N D₂) (w₁ : D₁ →+ D) (w₂ : D₂ →+ D)
    (h₁ : ∀ x, ‖w₁ x‖ ≤ ‖x‖) (h₂ : ∀ y, ‖w₂ y‖ ≤ ‖y‖)
    (hsurj : ∀ z, ∃ x y, w₁ x + w₂ y = z) (hb : r = 1 → ∀ z : D, ‖z‖ ≤ 1) :
    InNormedClass r N D := by
  have := hD₁.separable
  have := hD₂.separable
  have hc₁ : Continuous w₁ := AddMonoidHomClass.continuous_of_bound w₁ 1 (by simpa using h₁)
  have hc₂ : Continuous w₂ := AddMonoidHomClass.continuous_of_bound w₂ 1 (by simpa using h₂)
  refine ⟨?_, fun z ↦ ?_, hb, fun z ↦ ?_⟩
  · have hcont : Continuous fun z : D₁ × D₂ ↦ w₁ z.1 + w₂ z.2 := by fun_prop
    exact (Function.Surjective.denseRange fun z ↦ by
      obtain ⟨x, y, h⟩ := hsurj z
      exact ⟨(x, y), h⟩).separableSpace hcont
  · obtain ⟨x, y, rfl⟩ := hsurj z
    have hlim := (hD₁.sublinear x).add (hD₂.sublinear y)
    rw [add_zero] at hlim
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hlim
    rw [← add_div]
    gcongr
    rw [smul_add, ← map_nsmul, ← map_nsmul]
    exact (norm_add_le _ _).trans (add_le_add (h₁ _) (h₂ _))
  · obtain ⟨x, y, rfl⟩ := hsurj z
    rw [smul_add, ← map_nsmul, ← map_nsmul, hD₁.exponent, hD₂.exponent, map_zero, map_zero,
      add_zero]

/-- [Finite groups with a bounded norm and the right exponent](hyp:hb,hN) [are in the
class](goal). -/
lemma InNormedClass.of_finite {r : ℝ≥0∞} {N : ℕ} {A : Type u} [NormedAddCommGroup A] [Finite A]
    (hb : r = 1 → ∀ x : A, ‖x‖ ≤ 1) (hN : ∀ x : A, N • x = 0) : InNormedClass r N A := by
  refine ⟨inferInstance, fun x ↦ ?_, hb, hN⟩
  obtain ⟨M, hM⟩ := (Set.finite_range fun a : A ↦ ‖a‖).bddAbove
  have hlim : Tendsto (fun n : ℕ ↦ M / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat M
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hlim
  gcongr
  exact hM ⟨_, rfl⟩

end Classes

/-- [Every group with a semivalue in which two groups embed isometrically](hyp:h₁,h₂) and whose
[gluing elements are close](hyp:hγ) [gives a common isometric extension of the two
groups](goal). -/
theorem exists_common_extension {D₁ D₂ : Type u} {E : Type w} [NormedAddCommGroup D₁]
    [NormedAddCommGroup D₂] [AddCommGroup E] (t : AddGroupSeminorm (D₁ × D₂))
    (γ : E → ℝ) (α : E →+ D₁) (β : E →+ D₂)
    (h₁ : ∀ x, t (x, 0) = ‖x‖) (h₂ : ∀ y, t (0, y) = ‖y‖) (hγ : ∀ e, t (α e, -β e) ≤ γ e) :
    ∃ (D : Type u) (_ : NormedAddCommGroup D) (w₁ : D₁ →+ D) (w₂ : D₂ →+ D),
      (∀ x, ‖w₁ x‖ = ‖x‖) ∧ (∀ y, ‖w₂ y‖ = ‖y‖) ∧ (∀ x y, ‖w₁ x + w₂ y‖ = t (x, y)) ∧
      (∀ z, ∃ x y, w₁ x + w₂ y = z) ∧ ∀ e, ‖w₁ (α e) - w₂ (β e)‖ ≤ γ e := by
  obtain ⟨D, _, q, hq, hqt⟩ := exists_normed_quotient t
  have hsum (x : D₁) (y : D₂) : q (AddMonoidHom.inl D₁ D₂ x) + q (AddMonoidHom.inr D₁ D₂ y) =
      q (x, y) := by rw [← map_add]; simp
  refine ⟨D, inferInstance, q.comp (AddMonoidHom.inl D₁ D₂), q.comp (AddMonoidHom.inr D₁ D₂),
    fun x ↦ (hqt _).trans (h₁ x), fun y ↦ (hqt _).trans (h₂ y), fun x y ↦ ?_, fun z ↦ ?_,
    fun e ↦ ?_⟩
  · exact (congrArg norm (hsum x y)).trans (hqt _)
  · obtain ⟨⟨x, y⟩, rfl⟩ := hq z
    exact ⟨x, y, hsum x y⟩
  · have h := hsum (α e) (-β e)
    rw [map_neg, map_neg, ← sub_eq_add_neg] at h
    exact (congrArg norm h).trans_le ((hqt _).trans_le (hγ e))

/-- Two groups [in a class](hyp:hD₁,hD₂), possibly with other bounds on the norms, and a third
group [with a semivalue](hyp:γ) and [homomorphisms into both](hyp:α,β), have a common extension in
the class: if [the second norm exceeds the first by at most the
semivalue](hyp:h₂) and [satisfies the bound of the class](hyp:hb₂), then [the second group embeds
isometrically, the first one maps with the truncated glued norm, and the images of an element of
the third group are at distance at most its semivalue](goal). -/
theorem exists_class_amalgam {r r₁ r₂ : ℝ≥0∞} {N : ℕ} {D₁ D₂ : Type u} {E : Type w}
    [NormedAddCommGroup D₁] [NormedAddCommGroup D₂] [AddCommGroup E]
    (hD₁ : InNormedClass r₁ N D₁) (hD₂ : InNormedClass r₂ N D₂) (γ : AddGroupSeminorm E)
    (α : E →+ D₁) (β : E →+ D₂) (h₂ : ∀ e, ‖β e‖ ≤ ‖α e‖ + γ e) (hb₂ : r = 1 → ∀ y : D₂, ‖y‖ ≤ 1) :
    ∃ (D : Type u) (_ : NormedAddCommGroup D) (w₁ : D₁ →+ D) (w₂ : D₂ →+ D),
      InNormedClass r N D ∧ (∀ x y, ‖w₁ x + w₂ y‖ =
        if r = 1 then min 1 (glueSeminorm (normAddGroupSeminorm D₁) (normAddGroupSeminorm D₂)
          γ α β (x, y)) else glueSeminorm (normAddGroupSeminorm D₁) (normAddGroupSeminorm D₂)
          γ α β (x, y)) ∧
      (∀ y, ‖w₂ y‖ = ‖y‖) ∧ (∀ z, ∃ x y, w₁ x + w₂ y = z) ∧
      ∀ e, ‖w₁ (α e) - w₂ (β e)‖ ≤ γ e := by
  let g := glueSeminorm (normAddGroupSeminorm D₁) (normAddGroupSeminorm D₂) γ α β
  obtain ⟨t, ht⟩ : ∃ t : AddGroupSeminorm (D₁ × D₂),
      ∀ z, t z = if r = 1 then min 1 (g z) else g z := by
    by_cases hr : r = 1
    · exact ⟨truncSeminorm g 1 zero_le_one, fun z ↦ by rw [if_pos hr, truncSeminorm_apply]⟩
    · exact ⟨g, fun z ↦ by rw [if_neg hr]⟩
  have htg (z : D₁ × D₂) : t z ≤ g z := by
    rw [ht]
    split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  obtain ⟨D, _, q, hq, hqt⟩ := exists_normed_quotient t
  let w₁ : D₁ →+ D := q.comp (AddMonoidHom.inl D₁ D₂)
  let w₂ : D₂ →+ D := q.comp (AddMonoidHom.inr D₁ D₂)
  have hsum (x : D₁) (y : D₂) : w₁ x + w₂ y = q (x, y) := by
    change q _ + q _ = _
    rw [← map_add]
    simp
  have hw₂ (y : D₂) : ‖w₂ y‖ = ‖y‖ := by
    have h1 : g (0, y) = ‖y‖ := glueSeminorm_inr h₂ y
    have h2 : ‖w₂ y‖ = t (0, y) := hqt _
    rw [h2, ht, h1]
    split_ifs with hr
    · exact min_eq_right (hb₂ hr y)
    · rfl
  have hs (z : D) : ∃ x y, w₁ x + w₂ y = z := by
    obtain ⟨⟨x, y⟩, rfl⟩ := hq z
    exact ⟨x, y, hsum x y⟩
  refine ⟨D, inferInstance, w₁, w₂, ?_, fun x y ↦ by rw [hsum, hqt, ht], hw₂, hs, fun e ↦ ?_⟩
  · refine InNormedClass.of_sum hD₁ hD₂ w₁ w₂ (fun x ↦ ?_) (fun y ↦ (hw₂ y).le) hs fun hr z ↦ ?_
    · refine (hqt _).trans_le ((htg _).trans ((glueSeminorm_le_add _ _ _ _ _ _).trans_eq ?_))
      change ‖x‖ + ‖(0 : D₂)‖ = ‖x‖
      rw [norm_zero, add_zero]
    · obtain ⟨x, y, rfl⟩ := hs z
      rw [hsum, hqt, ht, if_pos hr]
      exact min_le_left _ _
  · have h := hsum (α e) (-β e)
    rw [map_neg, ← sub_eq_add_neg] at h
    rw [h, hqt]
    exact (htg _).trans (glueSeminorm_diag_le _ _ _ _ _ e)

/-- Two groups [in a class](hyp:hD₁,hD₂) with [homomorphisms](hyp:α,β) from a third group along
which [the norms differ by at most a semivalue](hyp:h₁,h₂) [have a common isometric extension in
the class in which the images of an element of the third group are at distance at most its
semivalue](goal). -/
theorem exists_class_extension {r : ℝ≥0∞} {N : ℕ} {D₁ D₂ : Type u} {E : Type w}
    [NormedAddCommGroup D₁] [NormedAddCommGroup D₂] [AddCommGroup E]
    (hD₁ : InNormedClass r N D₁) (hD₂ : InNormedClass r N D₂) (γ : AddGroupSeminorm E)
    (α : E →+ D₁) (β : E →+ D₂) (h₁ : ∀ e, ‖α e‖ ≤ ‖β e‖ + γ e)
    (h₂ : ∀ e, ‖β e‖ ≤ ‖α e‖ + γ e) :
    ∃ (D : Type u) (_ : NormedAddCommGroup D) (w₁ : D₁ →+ D) (w₂ : D₂ →+ D),
      InNormedClass r N D ∧ (∀ x, ‖w₁ x‖ = ‖x‖) ∧ (∀ y, ‖w₂ y‖ = ‖y‖) ∧
      (∀ z, ∃ x y, w₁ x + w₂ y = z) ∧ ∀ e, ‖w₁ (α e) - w₂ (β e)‖ ≤ γ e := by
  obtain ⟨D, _, w₁, w₂, hD, hw, hw₂, hs, hd⟩ :=
    exists_class_amalgam (r := r) hD₁ hD₂ γ α β h₂ hD₂.bounded
  refine ⟨D, inferInstance, w₁, w₂, hD, fun x ↦ ?_, hw₂, hs, hd⟩
  have h1 : glueSeminorm (normAddGroupSeminorm D₁) (normAddGroupSeminorm D₂) γ α β (x, 0) = ‖x‖ :=
    glueSeminorm_inl h₁ x
  have h2 := hw x 0
  rw [map_zero, add_zero, h1] at h2
  rw [h2]
  split_ifs with hr
  · exact min_eq_right (hD₁.bounded hr x)
  · rfl

end Papers.NiemiecUniversalGroups260925151v1
