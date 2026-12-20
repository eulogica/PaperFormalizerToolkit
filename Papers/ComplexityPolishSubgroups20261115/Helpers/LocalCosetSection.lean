module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LocalCosetBaireTrace
public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtBounds

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology TopologicalSpace BorelHierarchy

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- Translation in the section coordinate, with the parameter fixed. -/
@[instance_reducible]
def localCosetSectionAction (G : Type*) [Group G] : MulAction G (G × G) where
  smul g p := (p.1, g * p.2)
  one_smul p := Prod.ext rfl (one_mul p.2)
  mul_smul g h p := Prod.ext rfl (mul_assoc g h p.2)

omit [PolishSpace G] in
theorem continuous_localCosetSectionAction :
    @ContinuousSMul G (G × G) (localCosetSectionAction G).toSMul inferInstance inferInstance := by
  have hc : Continuous (fun p : G × (G × G) ↦ (p.2.1, p.1 * p.2.2)) :=
    continuous_snd.fst.prodMk (continuous_fst.mul continuous_snd.snd)
  exact @ContinuousSMul.mk G (G × G) (localCosetSectionAction G).toSMul _ _ hc

/-- The nonmeagre sections of a binary set over a given open window. -/
def localCosetSectionDelta (W : Set G) (A : Set (G × G)) : Set G :=
  {h | ¬ IsMeagre {x | x ∈ W ∧ (h, x) ∈ A}}

/-- The comeagre sections of a binary set over a given open window. -/
def localCosetSectionStar (W : Set G) (A : Set (G × G)) : Set G :=
  {h | IsMeagre {x | x ∈ W ∧ (h, x) ∉ A}}

theorem localCosetSectionDelta_sigma (α : CountableOrdinal) (hα : 1 ≤ α.val)
    {W : Set G} (hW : IsOpen W) (hne : W.Nonempty) {A : Set (G × G)} (hA : IsSigma (G × G) α.val A) :
    IsSigma G α.val (localCosetSectionDelta W A) := by
  have h := (@VaughtTransforms.isSigma_delta G (G × G) _ _ _ _ _ _
    (localCosetSectionAction G) continuous_localCosetSectionAction α hα W hW hne A hA).preimage
    (continuous_id.prodMk (continuous_const (y := (1 : G))))
  convert h using 1
  ext g
  change (¬ IsMeagre {x : G | x ∈ W ∧ (g, x) ∈ A}) ↔
    ¬ IsMeagre {x : G | x ∈ W ∧ (g, x * 1) ∈ A}
  simp only [mul_one]

theorem localCosetSectionStar_pi (α : CountableOrdinal) (hα : 1 ≤ α.val)
    {W : Set G} (hW : IsOpen W) (hne : W.Nonempty) {A : Set (G × G)} (hA : IsPi (G × G) α.val A) :
    IsPi G α.val (localCosetSectionStar W A) := by
  have h := (@VaughtTransforms.isPi_star G (G × G) _ _ _ _ _ _
    (localCosetSectionAction G) continuous_localCosetSectionAction α hα W hW hne A hA).preimage
    (continuous_id.prodMk (continuous_const (y := (1 : G))))
  convert h using 1
  ext g
  change IsMeagre {x : G | x ∈ W ∧ (g, x) ∉ A} ↔
    IsMeagre {x : G | x ∈ W ∧ (g, x * 1) ∉ A}
  simp only [mul_one]

omit [PolishSpace G] in
theorem exists_localCoset_window {U : Set G} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ W V : Set G, IsOpen W ∧ W.Nonempty ∧ W ⊆ U ∧ IsOpen V ∧ 1 ∈ V ∧
      ∀ ⦃x h⦄, x ∈ W → h ∈ V → x * h ∈ U := by
  obtain ⟨u, hu⟩ := hne
  let R : Set (G × G) := (fun p : G × G ↦ p.1 * p.2) ⁻¹' U
  have hR : IsOpen R := hU.preimage (continuous_fst.mul continuous_snd)
  have huR : (u, (1 : G)) ∈ R := by
    change u * 1 ∈ U
    rwa [mul_one]
  obtain ⟨W, V, hW, hV, huW, h1V, hRect⟩ := isOpen_prod_iff.mp hR u 1 huR
  refine ⟨W ∩ U, V, hW.inter hU, ⟨u, huW, hu⟩, inter_subset_right, hV, h1V, ?_⟩
  intro x h hx hh
  exact hRect (show (x, h) ∈ W ×ˢ V from ⟨hx.1, hh⟩)

/-- On the common residual set in the window, the section has the single truth
value dictated by subgroup membership. The window itself is nonmeagre. -/
theorem localCosetSection_signals (H : Subgroup G) {D U W V : Set G}
    (hD : D ∈ residual G) (hW : IsOpen W) (hne : W.Nonempty) (hWU : W ⊆ U)
    (hRect : ∀ ⦃x h⦄, x ∈ W → h ∈ V → x * h ∈ U)
    {B : Set (G × G)}
    (hTrace : ∀ x ∈ U, ∀ y ∈ U, x ∈ D → y ∈ D →
      ((x, y) ∈ B ↔ (x, y) ∈ CosetComplexity.relation H))
    (h : G) (hh : h ∈ V) :
    let A := (fun p : G × G ↦ (p.2, p.2 * p.1)) ⁻¹' B
    (h ∈ localCosetSectionDelta W A ↔ h ∈ H) ∧
      (h ∈ localCosetSectionStar W A ↔ h ∈ H) := by
  let A := (fun p : G × G ↦ (p.2, p.2 * p.1)) ⁻¹' B
  let Good := D ∩ (Homeomorph.mulRight h) ⁻¹' D
  have hG : Good ∈ residual G := inter_mem hD
    ((tendsto_residual_of_isOpenMap (Homeomorph.mulRight h).continuous
      (Homeomorph.mulRight h).isOpenMap) hD)
  have hBad : IsMeagre Goodᶜ := by simpa only [IsMeagre, compl_compl] using hG
  have hWpos := not_isMeagre_of_isOpen hW hne
  have hAgree (x : G) (hx : x ∈ W) (hxG : x ∈ Good) : (h, x) ∈ A ↔ h ∈ H :=
    (hTrace x (hWU hx) (x * h) (hRect hx hh) hxG.1 hxG.2).trans
      (CosetComplexity.relation_mul_right_iff H x h)
  let S := {x : G | x ∈ W ∧ (h, x) ∈ A}
  let T := {x : G | x ∈ W ∧ (h, x) ∉ A}
  have hCover : W ⊆ S ∪ T := by
    intro x hx
    by_cases hxa : (h, x) ∈ A
    · exact Or.inl ⟨hx, hxa⟩
    · exact Or.inr ⟨hx, hxa⟩
  change (¬ IsMeagre S ↔ h ∈ H) ∧ (IsMeagre T ↔ h ∈ H)
  by_cases hH : h ∈ H
  · have ht : IsMeagre T := hBad.mono fun x hx hxG ↦ hx.2 ((hAgree x hx.1 hxG).mpr hH)
    exact ⟨⟨fun _ ↦ hH, fun _ hs ↦ hWpos ((hs.union ht).mono hCover)⟩,
      ⟨fun _ ↦ hH, fun _ ↦ ht⟩⟩
  · have hs : IsMeagre S := hBad.mono fun x hx hxG ↦ hH ((hAgree x hx.1 hxG).mp hx.2)
    exact ⟨⟨fun h ↦ (h hs).elim, fun h ↦ (hH h).elim⟩,
      ⟨fun ht ↦ (hWpos ((hs.union ht).mono hCover)).elim, fun h ↦ (hH h).elim⟩⟩

omit [Group G] [IsTopologicalGroup G] [PolishSpace G] in
/-- On the meagre/comeagre dichotomy, the difference of the star transforms is
exact. The dichotomy is essential here. -/
theorem localCosetSectionDifference_of_dichotomy {W : Set G}
    (hW : ¬ IsMeagre W) {P Q : Set (G × G)} {T : Prop} {h : G}
    (hDelta : h ∈ localCosetSectionDelta W (P \ Q) ↔ T)
    (hStar : h ∈ localCosetSectionStar W (P \ Q) ↔ T) :
    h ∈ localCosetSectionStar W P \ localCosetSectionStar W Q ↔ T := by
  classical
  let S := {x : G | x ∈ W ∧ (h, x) ∈ P \ Q}
  let NP := {x : G | x ∈ W ∧ (h, x) ∉ P}
  let NQ := {x : G | x ∈ W ∧ (h, x) ∉ Q}
  let NS := {x : G | x ∈ W ∧ (h, x) ∉ P \ Q}
  change (¬ IsMeagre S ↔ T) at hDelta
  change (IsMeagre NS ↔ T) at hStar
  change (IsMeagre NP ∧ ¬ IsMeagre NQ) ↔ T
  constructor
  · rintro ⟨hP, hQ⟩
    by_contra hT
    have hs : IsMeagre S := not_not.mp (fun h ↦ hT (hDelta.mp h))
    have hCover : NQ ⊆ S ∪ NP := by
      intro x hx
      by_cases hxP : (h, x) ∈ P
      · exact Or.inl ⟨hx.1, hxP, hx.2⟩
      · exact Or.inr ⟨hx.1, hxP⟩
    exact hQ ((hs.union hP).mono hCover)
  · intro hT
    have hS := hStar.mpr hT
    have hSub : NP ⊆ NS := by
      intro x hx
      exact ⟨hx.1, fun hdiff ↦ hx.2 hdiff.1⟩
    refine ⟨hS.mono hSub, fun hQ ↦ ?_⟩
    apply hW
    apply (hS.union hQ).mono
    intro x hx
    by_cases hxS : (h, x) ∈ P \ Q
    · exact Or.inr ⟨hx, hxS.2⟩
    · exact Or.inl ⟨hx, hxS⟩

theorem exists_localCosetClass_of_potential (H : Subgroup G) {U : Set G}
    (hU : IsOpen U) (hne : U.Nonempty) (c : LocalBorelClass) (α : CountableOrdinal)
    (hα : 1 ≤ α.val) (hPotential : c.Potential α.val (localCosetCarrier H U)) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ c.Holds V α.val (Subtype.val ⁻¹' (H : Set G)) := by
  obtain ⟨D, hD, B, hB, hTrace⟩ := exists_localCoset_ambientTrace H hU c α.val hPotential
  obtain ⟨W, V, hW, hneW, hWU, hV, h1, hRect⟩ := exists_localCoset_window hU hne
  let A : Set (G × G) := (fun p : G × G ↦ (p.2, p.2 * p.1)) ⁻¹' B
  have hA : c.Holds (G × G) α.val A :=
    hB.preimage (continuous_snd.prodMk (continuous_snd.mul continuous_fst))
  have hSignals (h : V) : ((h : G) ∈ localCosetSectionDelta W A ↔ (h : G) ∈ H) ∧
      ((h : G) ∈ localCosetSectionStar W A ↔ (h : G) ∈ H) :=
    localCosetSection_signals H hD hW hneW hWU hRect hTrace h h.property
  refine ⟨V, hV, h1, ?_⟩
  cases c with
  | sigma =>
    change IsSigma V α.val (Subtype.val ⁻¹' (H : Set G))
    have hs := (localCosetSectionDelta_sigma α hα hW hneW hA).preimage
      (continuous_subtype_val : Continuous (Subtype.val : V → G))
    convert hs using 1
    exact Set.ext (fun h : V ↦ (hSignals h).1.symm)
  | pi =>
    change IsPi V α.val (Subtype.val ⁻¹' (H : Set G))
    have hp := (localCosetSectionStar_pi α hα hW hneW hA).preimage
      (continuous_subtype_val : Continuous (Subtype.val : V → G))
    convert hp using 1
    exact Set.ext (fun h : V ↦ (hSignals h).2.symm)
  | differencePi =>
    change IsDifferencePi V α.val (Subtype.val ⁻¹' (H : Set G))
    obtain ⟨P, Q, hP, hQ, hEq⟩ : IsDifferencePi (G × G) α.val A := hA
    refine ⟨Subtype.val ⁻¹' localCosetSectionStar W P, Subtype.val ⁻¹' localCosetSectionStar W Q,
      (localCosetSectionStar_pi α hα hW hneW hP).preimage continuous_subtype_val,
      (localCosetSectionStar_pi α hα hW hneW hQ).preimage continuous_subtype_val, ?_⟩
    ext h
    change (h : G) ∈ H ↔ (h : G) ∈ localCosetSectionStar W P \ localCosetSectionStar W Q
    have hh := hSignals h
    rw [hEq] at hh
    exact (localCosetSectionDifference_of_dichotomy (not_isMeagre_of_isOpen hW hneW) hh.1 hh.2).symm

end Papers.ComplexityPolishSubgroups20261115
