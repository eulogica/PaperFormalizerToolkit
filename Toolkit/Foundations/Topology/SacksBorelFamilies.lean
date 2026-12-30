module

public import Toolkit.Foundations.Topology.AnalyticPerfectSet
public import Toolkit.Foundations.Topology.SacksReading
public import Toolkit.Foundations.Topology.UniversalBorelSets

/-!
# Borel isomorphisms of quotients under the reading principle

Let E and F be equivalence relations on standard Borel spaces X and Y, and suppose that F is a union
of countably many closed sets. An isomorphism h of the quotients X/E and Y/F as measurable spaces
need not come from a Borel map between X and Y, and under the continuum hypothesis there are
isomorphisms that are far from Borel. Under the reading principle of the iterated Sacks model, they
are Borel on perfect sets in the following sense (`SacksReading.exists_borel_sections`). Let S be a
Borel family of E-invariant sets with a parameter t in the Cantor space C, and let B(t) be the
F-invariant Borel set that corresponds to the section of S at t under h. Then there is a continuous
injection ε from C to C such that the pairs (τ, y) with y in B(ε(τ)) form a Borel set.

In the proof, the code of the Borel set B(t) is read by continuous functions on a countable power of
the Cantor space. A fork of this power shows that the set does not depend on the coordinates above
the first one, up to a set of fewer than 𝔠 parameters. The fork is an amalgamation of two copies of
the forcing over the first Sacks real, but no generic filters appear. -/

@[expose] public section

open Set Topology MeasureTheory Cardinal

namespace Toolkit.Foundations.Topology

universe u v

/-! ### Reading codes of Borel sets -/

/-- [A family of Borel sets](hyp:hB) with parameters in the Cantor space [is read, under the reading
principle](hyp:h), [by the sections of one Borel set](goal). -/
theorem SacksReading.exists_reads_borel (h : SacksReading) {Y : Type u} [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] {B : (ℕ → Bool) → Set Y}
    (hB : ∀ t, MeasurableSet (B t)) :
    ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (_ : Countable I)
      (e : (ℕ → Bool) → ℕ → Bool) (f : CantorPower (WithBot I) → ℕ → Bool)
      (U : Set ((ℕ → Bool) × Y)), MeasurableSet U ∧
        Reads I (fun t c ↦ {y | (c, y) ∈ U} = B t) e f := by
  obtain ⟨V, hV, hVB⟩ := exists_parametrization_of_measurableSet Y
  choose ρ c hc using fun t ↦ hVB (B t) (hB t)
  have hω : #(Ordinal.omega 1 : Ordinal.{0}).ToType = ℵ₁ := by simp
  obtain ⟨w⟩ : Nonempty ((Ordinal.omega 1 : Ordinal.{0}).ToType ↪ (ℕ → Bool)) := by
    rw [← Cardinal.le_def, hω]
    simpa using Cardinal.aleph_one_le_continuum
  obtain ⟨I, _, _, _, e, f, hef⟩ := h.exists_reads fun t ↦ (c t, w (ρ t))
  obtain ⟨q, A, hA, hq⟩ := ProjectionKeeping.exists_canonical (finitelyCut_withBot I)
    (E := (⊥ : Setoid (ℕ → Bool))) (D := fun _ ↦ diagonal _) (fun _ ↦ isClosed_diagonal)
    (fun y y' ↦ ⟨fun h ↦ ⟨0, h⟩, fun ⟨_, h⟩ ↦ h⟩) (continuous_snd.comp hef.continuous_value) (.id _)
  have hq' (u v : CantorPower (WithBot I)) :
      (f (q u)).2 = (f (q v)).2 ↔ ∀ i ∈ A, u i = v i := hq u v
  by_cases hbot : ⊥ ∈ A
  · -- the second coordinate determines the first Sacks real, but it takes only ℵ₁ values
    exfalso
    let N : Set (ℕ → Bool) := {τ | ∃ v, v ⊥ = τ ∧ ∃ i, (f (q v)).2 = w i}
    have hN : #N < 𝔠 := by
      choose v hv i hi using fun τ : N ↦ τ.2
      have hinj : Function.Injective i := fun τ τ' hτ ↦ Subtype.ext <| by
        have h1 := (hq' (v τ) (v τ')).1 ((hi τ).trans ((congrArg w hτ).trans (hi τ').symm)) ⊥ hbot
        rwa [hv, hv] at h1
      exact ((Cardinal.mk_le_of_injective hinj).trans_eq hω).trans_lt h.aleph_one_lt_continuum
    obtain ⟨j, hj, hj', hjN⟩ := exists_continuous_injective_notMem hN
    obtain ⟨u, τ, hu, h1⟩ := hef.exists_rel_range q hj hj'
    exact hjN τ ⟨u, hu, _, (congrArg Prod.snd h1).symm⟩
  · have hA0 : A = ∅ := eq_empty_of_forall_notMem fun i hi ↦ hbot (hA bot_le hi)
    have hconst (u v : CantorPower (WithBot I)) : (f (q u)).2 = (f (q v)).2 :=
      (hq' u v).2 fun i hi ↦ absurd hi (hA0 ▸ notMem_empty i)
    obtain ⟨u₀, hu₀⟩ := hef.exists_rel q
    have hef' := hef.comp q
    refine ⟨I, inferInstance, inferInstance, inferInstance, e ∘ q.root, fun u ↦ (f (q u)).1,
      V (ρ (e (q u₀ ⊥))), hV _, hef'.continuous_root, hef'.injective_root,
      continuous_fst.comp hef'.continuous_value, fun q' ↦ ?_⟩
    obtain ⟨u, hu⟩ := hef'.exists_rel q'
    refine ⟨u, ?_⟩
    have h1 : w (ρ ((e ∘ q.root) (q' u ⊥))) = w (ρ (e (q u₀ ⊥))) :=
      ((congrArg Prod.snd hu).trans (hconst _ _)).trans (congrArg Prod.snd hu₀).symm
    have h2 : c ((e ∘ q.root) (q' u ⊥)) = (f (q (q' u))).1 := congrArg Prod.fst hu
    rw [← w.injective h1, ← h2]
    exact hc _

/-! ### The sets that correspond to a Borel family -/

section Transfer

variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y] {E : Setoid X}
  {F : Setoid Y}

/-- The points of Y whose class corresponds under h to the class of a point of the section of S at
t. [This is an F-invariant subset of Y](goal). -/
def transferSection (h : Quotient E ≃ᵐ Quotient F) (S : Set ((ℕ → Bool) × X)) (t : ℕ → Bool) :
    Set Y :=
  {y | ∃ x, (t, x) ∈ S ∧ h (Quotient.mk E x) = Quotient.mk F y}

variable (h : Quotient E ≃ᵐ Quotient F) {S : Set ((ℕ → Bool) × X)}

theorem transferSection_congr {t : ℕ → Bool} {y y' : Y} (hy : F.r y y') :
    y ∈ transferSection h S t ↔ y' ∈ transferSection h S t := by
  have h1 : Quotient.mk F y = Quotient.mk F y' := Quotient.sound hy
  simp only [transferSection, mem_ofPred_eq, h1]

/-- For [a family of E-invariant sets](hyp:hSE), [a point y belongs to the set for t if and only if
x belongs to the section of S at t](goal), where [the class of y corresponds to that of x](hyp:hxy).
-/
theorem mem_transferSection_iff (hSE : ∀ t x x', E.r x x' → (t, x) ∈ S → (t, x') ∈ S)
    {t : ℕ → Bool} {x : X} {y : Y} (hxy : h (Quotient.mk E x) = Quotient.mk F y) :
    y ∈ transferSection h S t ↔ (t, x) ∈ S := by
  refine ⟨fun ⟨x', hx', h'⟩ ↦ hSE t x' x ?_ hx', fun hx ↦ ⟨x, hx, hxy⟩⟩
  exact Quotient.exact (h.injective (h'.trans hxy.symm))

theorem measurableSet_transferSection (hS : MeasurableSet S)
    (hSE : ∀ t x x', E.r x x' → (t, x) ∈ S → (t, x') ∈ S) (t : ℕ → Bool) :
    MeasurableSet (transferSection h S t) := by
  let Q : Set (Quotient E) := Quotient.mk E '' {x | (t, x) ∈ S}
  have hQ : MeasurableSet Q := by
    rw [measurableSet_quotient]
    have h1 : (Quotient.mk'' : X → Quotient E) ⁻¹' Q = {x | (t, x) ∈ S} := by
      ext x
      refine ⟨fun ⟨x', hx', h'⟩ ↦ hSE t x' x (Quotient.exact h') hx', fun hx ↦ ⟨x, hx, rfl⟩⟩
    rw [h1]
    exact measurable_prodMk_left hS
  have h2 : transferSection h S t = (Quotient.mk F) ⁻¹' (h.symm ⁻¹' Q) := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, by rw [← hxy, MeasurableEquiv.symm_apply_apply]⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, by rw [hxy, MeasurableEquiv.apply_symm_apply]⟩
  rw [h2]
  exact measurable_quotient_mk'' (h.symm.measurable hQ)

variable [StandardBorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y]
  {D : ℕ → Set (Y × Y)}

omit [StandardBorelSpace X] in
/-- For [a compact set K](hyp:hK) of [pairwise inequivalent points](hyp:hK') [the pairs of a point
of X and the corresponding point of K form a Borel set](goal). -/
theorem measurableSet_graph_transversal (hD : ∀ m, IsClosed (D m))
    (hF : ∀ y y', F.r y y' ↔ ∃ m, (y, y') ∈ D m) {K : Set Y} (hK : IsCompact K)
    (hK' : ∀ y ∈ K, ∀ y' ∈ K, F.r y y' → y = y') :
    MeasurableSet {p : X × Y | p.2 ∈ K ∧ h (Quotient.mk E p.1) = Quotient.mk F p.2} := by
  -- the points of X that correspond to points of a compact set
  let T (A : Set Y) : Set X := {x | ∃ p ∈ A, h (Quotient.mk E x) = Quotient.mk F p}
  have hT (A : Set Y) (hA : IsCompact A) : MeasurableSet (T A) := by
    let Q : Set (Quotient F) := {c | ∃ p ∈ A, c = Quotient.mk F p}
    have hQ : MeasurableSet Q := by
      rw [measurableSet_quotient]
      have h1 : (Quotient.mk'' : Y → Quotient F) ⁻¹' Q =
          ⋃ m, Prod.fst '' {p : Y × A | (p.1, p.2.1) ∈ D m} := by
        ext y
        simp only [mem_iUnion, mem_image, Prod.exists, exists_and_right, exists_eq_right,
          mem_ofPred_eq, mem_preimage, Q]
        constructor
        · rintro ⟨p, hp, hyp⟩
          obtain ⟨m, hm⟩ := (hF y p).1 (Quotient.exact hyp)
          exact ⟨m, ⟨p, hp⟩, hm⟩
        · rintro ⟨m, p, hm⟩
          exact ⟨p.1, p.2, Quotient.sound ((hF y p.1).2 ⟨m, hm⟩)⟩
      rw [h1]
      have : CompactSpace A := isCompact_iff_compactSpace.1 hA
      exact .iUnion fun m ↦ (isClosedMap_fst_of_compactSpace _ ((hD m).preimage
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))).measurableSet
    exact measurable_quotient_mk'' (h.measurable hQ)
  let b := TopologicalSpace.countableBasis Y
  have hb := TopologicalSpace.isBasis_countableBasis Y
  have h2 : {p : X × Y | p.2 ∈ K ∧ h (Quotient.mk E p.1) = Quotient.mk F p.2} =
      {p | p.2 ∈ K} ∩ ⋂ U ∈ b, ({p | p.2 ∈ U}ᶜ ∪ {p | p.1 ∈ T (K ∩ closure U)}) := by
    ext ⟨x, p⟩
    constructor
    · rintro ⟨hp, hxp⟩
      refine ⟨hp, mem_iInter₂.2 fun U _ ↦ ?_⟩
      by_cases hpU : p ∈ U
      · exact .inr ⟨p, ⟨hp, subset_closure hpU⟩, hxp⟩
      · exact .inl hpU
    · rintro ⟨hp, hxp⟩
      refine ⟨hp, ?_⟩
      have h3 (U : Set Y) (hU : U ∈ b) (hpU : p ∈ U) : x ∈ T (K ∩ closure U) :=
        (mem_iInter₂.1 hxp U hU).resolve_left (not_not_intro hpU)
      obtain ⟨U₀, hU₀, hpU₀, -⟩ := hb.exists_subset_of_mem_open (mem_univ p) isOpen_univ
      obtain ⟨p', ⟨hp', -⟩, h4⟩ := h3 U₀ hU₀ hpU₀
      suffices p' = p from this ▸ h4
      by_contra hne
      obtain ⟨U, V, hU, hV, hpU, hpV, hUV⟩ := t2_separation (Ne.symm hne)
      obtain ⟨W, hW, hpW, hWU⟩ := hb.exists_subset_of_mem_open hpU hU
      obtain ⟨p'', ⟨hp'', hcl⟩, h5⟩ := h3 W hW hpW
      have h6 : p'' = p' := hK' _ hp'' _ hp' (Quotient.exact (h5.symm.trans h4))
      rw [h6] at hcl
      exact disjoint_left.1 (hUV.closure_left hV) (closure_mono hWU hcl) hpV
  rw [h2]
  refine (measurable_snd hK.isClosed.measurableSet).inter (.biInter
    (TopologicalSpace.countable_countableBasis Y) fun U hU ↦ .union ?_ ?_)
  · exact (measurable_snd (hb.isOpen hU).measurableSet).compl
  · exact measurable_fst (hT _ (hK.inter_right isClosed_closure))

/-- For [a compact set K](hyp:hK) of [pairwise inequivalent points](hyp:hK') and [a Borel
set](hyp:hU) U [the parameters w for which the section of U at a(w) and the set for b(w) differ at
some point of K form an analytic set](goal). -/
theorem analyticSet_exists_ne (hS : MeasurableSet S)
    (hSE : ∀ t x x', E.r x x' → (t, x) ∈ S → (t, x') ∈ S) (hD : ∀ m, IsClosed (D m))
    (hF : ∀ y y', F.r y y' ↔ ∃ m, (y, y') ∈ D m) {K : Set Y} (hK : IsCompact K)
    (hK' : ∀ y ∈ K, ∀ y' ∈ K, F.r y y' → y = y') {U : Set ((ℕ → Bool) × Y)} (hU : MeasurableSet U)
    {W : Type*} [TopologicalSpace W] [PolishSpace W] [MeasurableSpace W] [BorelSpace W]
    {a b : W → ℕ → Bool} (ha : Measurable a) (hb : Measurable b) :
    AnalyticSet {w | ∃ p ∈ K, ¬ ((a w, p) ∈ U ↔ p ∈ transferSection h S (b w))} := by
  let G : Set (W × (X × Y)) := {q | (q.2.2 ∈ K ∧ h (Quotient.mk E q.2.1) = Quotient.mk F q.2.2) ∧
    ¬ ((a q.1, q.2.2) ∈ U ↔ (b q.1, q.2.1) ∈ S)}
  have hG : MeasurableSet G := by
    refine .inter (measurable_snd (measurableSet_graph_transversal h hD hF hK hK'))
      (.compl (.iff ?_ ?_))
    · exact ((ha.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)) hU
    · exact ((hb.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)) hS
  have h1 : {w | ∃ p ∈ K, ¬ ((a w, p) ∈ U ↔ p ∈ transferSection h S (b w))} = Prod.fst '' G := by
    ext w
    constructor
    · rintro ⟨p, hp, hne⟩
      obtain ⟨x, hx⟩ := Quotient.exists_rep (h.symm (Quotient.mk F p))
      have hxp : h (Quotient.mk E x) = Quotient.mk F p := by
        rw [hx, MeasurableEquiv.apply_symm_apply]
      rw [mem_transferSection_iff h hSE hxp] at hne
      exact ⟨(w, x, p), ⟨⟨hp, hxp⟩, hne⟩, rfl⟩
    · rintro ⟨⟨w, x, p⟩, ⟨⟨hp, hxp⟩, hne⟩, rfl⟩
      refine ⟨p, hp, ?_⟩
      rw [mem_transferSection_iff h hSE hxp]
      exact hne
  rw [h1]
  exact hG.analyticSet_image measurable_fst

end Transfer

/-! ### The fork -/

section Fork

variable (I : Type) [LinearOrder I]

/-- [The first copy of the well-order in the fork](goal). -/
def forkLeft : WithBot I ↪o WithBot (I ⊕ I) :=
  (OrderEmbedding.ofMapLEIff Sum.inl fun _ _ ↦ Sum.inl_le_inl_iff).withBotMap

/-- [The second copy of the well-order in the fork](goal). -/
def forkRight : WithBot I ↪o WithBot (I ⊕ I) :=
  (OrderEmbedding.ofMapLEIff Sum.inr fun _ _ ↦ Sum.inr_le_inr_iff).withBotMap

theorem isLowerSet_range_forkLeft : IsLowerSet (range (forkLeft I)) := by
  rintro _ b hb ⟨i, rfl⟩
  induction b using WithBot.recBotCoe with
  | bot => exact ⟨⊥, rfl⟩
  | coe b =>
    induction i using WithBot.recBotCoe with
    | bot => exact absurd (le_bot_iff.1 hb) (WithBot.coe_ne_bot)
    | coe i =>
      rcases b with b | b
      · exact ⟨b, rfl⟩
      · exact absurd (WithBot.coe_le_coe.1 hb) Sum.not_inr_le_inl

theorem isLowerSet_range_forkRight : IsLowerSet (range (forkRight I)) := by
  rintro _ b hb ⟨i, rfl⟩
  induction b using WithBot.recBotCoe with
  | bot => exact ⟨⊥, rfl⟩
  | coe b =>
    induction i using WithBot.recBotCoe with
    | bot => exact absurd (le_bot_iff.1 hb) (WithBot.coe_ne_bot)
    | coe i =>
      rcases b with b | b
      · exact absurd (WithBot.coe_le_coe.1 hb) Sum.not_inl_le_inr
      · exact ⟨b, rfl⟩

end Fork

section Main

variable {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
  [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y] {E : Setoid X} {F : Setoid Y}
  {D : ℕ → Set (Y × Y)} (h : Quotient E ≃ᵐ Quotient F) {S : Set ((ℕ → Bool) × X)}
  {I : Type} [LinearOrder I] [WellFoundedLT I] [Countable I] {e : (ℕ → Bool) → ℕ → Bool}
  {f : CantorPower (WithBot I) → ℕ → Bool} {U : Set ((ℕ → Bool) × Y)}

omit [StandardBorelSpace X] [WellFoundedLT I] in
/-- [After a restriction to the range of a projection-keeping map all sections of U at values of f
are F-invariant](goal), if [they read F-invariant sets](hyp:hef). -/
theorem Reads.exists_invariant (hD : ∀ m, IsClosed (D m))
    (hF : ∀ y y', F.r y y' ↔ ∃ m, (y, y') ∈ D m) (hU : MeasurableSet U)
    (hef : Reads I (fun t c ↦ {y | (c, y) ∈ U} = transferSection h S t) e f) :
    ∃ p : ProjectionKeeping (WithBot I),
      ∀ u y y', F.r y y' → ((f (p u), y) ∈ U ↔ (f (p u), y') ∈ U) := by
  let G : Set (CantorPower (WithBot I) × (Y × Y)) :=
    {q | F.r q.2.1 q.2.2 ∧ ¬ ((f q.1, q.2.1) ∈ U ↔ (f q.1, q.2.2) ∈ U)}
  have hG : MeasurableSet G := by
    have hF' : MeasurableSet {q : Y × Y | F.r q.1 q.2} := by
      have : {q : Y × Y | F.r q.1 q.2} = ⋃ m, D m := by
        ext q
        simp only [mem_ofPred_eq, mem_iUnion]
        exact hF _ _
      rw [this]
      exact .iUnion fun m ↦ (hD m).measurableSet
    have hf := hef.continuous_value.measurable
    refine .inter (measurable_snd hF') (.compl (.iff ?_ ?_))
    · exact ((hf.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)) hU
    · exact ((hf.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)) hU
  obtain ⟨p, hp⟩ := ProjectionKeeping.exists_forall_notMem_of_forall_exists
    (hG.analyticSet_image measurable_fst) (.id (WithBot I)) fun q ↦ by
      obtain ⟨u, hu⟩ := hef.exists_rel q
      refine ⟨u, ?_⟩
      rintro ⟨⟨_, y, y'⟩, ⟨hy, hne⟩, rfl⟩
      refine hne ?_
      have h1 (y : Y) : (f (q u), y) ∈ U ↔ y ∈ transferSection h S (e (q u ⊥)) := Set.ext_iff.1 hu y
      exact (h1 y).trans ((transferSection_congr h hy).trans (h1 y').symm)
  exact ⟨p, fun u y y' hy ↦ by_contra fun hne ↦ hp u ⟨(p u, y, y'), ⟨hy, hne⟩, rfl⟩⟩

/-- **The fork**: [there are projection-keeping maps q₁ and q₂ such that the sections of U at
f(q₁(v)) and f(q₂(v')) are equal whenever v and v' have the same coordinate at ⊥](goal). -/
theorem Reads.exists_fork (hS : MeasurableSet S)
    (hSE : ∀ t x x', E.r x x' → (t, x) ∈ S → (t, x') ∈ S) (hD : ∀ m, IsClosed (D m))
    (hF : ∀ y y', F.r y y' ↔ ∃ m, (y, y') ∈ D m) (hU : MeasurableSet U)
    (hef : Reads I (fun t c ↦ {y | (c, y) ∈ U} = transferSection h S t) e f)
    (hinv : ∀ u y y', F.r y y' → ((f u, y) ∈ U ↔ (f u, y') ∈ U)) :
    ∃ q₁ q₂ : ProjectionKeeping (WithBot I), ∀ v v', v ⊥ = v' ⊥ →
      ∀ y, (f (q₁ v), y) ∈ U ↔ (f (q₂ v'), y) ∈ U := by
  let L := forkLeft I
  let R := forkRight I
  have hL := isLowerSet_range_forkLeft I
  have hR := isLowerSet_range_forkRight I
  have hf := hef.continuous_value
  have hfL : Continuous fun w : CantorPower (WithBot (I ⊕ I)) ↦ f (w ∘ L) :=
    hf.comp (continuous_pi fun i ↦ continuous_apply (L i))
  have hfR : Continuous fun w : CantorPower (WithBot (I ⊕ I)) ↦ f (w ∘ R) :=
    hf.comp (continuous_pi fun i ↦ continuous_apply (R i))
  let G : Set (CantorPower (WithBot (I ⊕ I)) × Y) :=
    {q | ¬ ((f (q.1 ∘ L), q.2) ∈ U ↔ (f (q.1 ∘ R), q.2) ∈ U)}
  have hG : MeasurableSet G := .compl (.iff
    (((hfL.measurable.comp measurable_fst).prodMk measurable_snd) hU)
    (((hfR.measurable.comp measurable_fst).prodMk measurable_snd) hU))
  obtain ⟨q, hq | ⟨z, hz, hq⟩⟩ := ProjectionKeeping.exists_forall_notMem_or_uniformization
    hG.analyticSet (.id (WithBot (I ⊕ I)))
  · refine ⟨.restrict hL q, .restrict hR q, fun v v' hv y ↦ ?_⟩
    let u : CantorPower (WithBot (I ⊕ I)) := fun i ↦
      WithBot.recBotCoe (v ⊥) (Sum.elim (fun i ↦ v i) fun i ↦ v' i) i
    have huL : u ∘ L = v := by
      funext i
      induction i using WithBot.recBotCoe <;> rfl
    have huR : u ∘ R = v' := by
      funext i
      induction i using WithBot.recBotCoe with
      | bot => exact hv
      | coe i => rfl
    have h1 := not_not.1 (hq u y)
    rw [← huL, ← huR, ProjectionKeeping.restrict_apply, ProjectionKeeping.restrict_apply]
    exact h1
  · -- the sets can be told apart on a compact transversal, so they can't both be right
    exfalso
    obtain ⟨q₂, K, hK, hK', hq₂⟩ := ProjectionKeeping.exists_transversal
      ((finitelyCut_of_linearOrder I).sum (finitelyCut_of_linearOrder I)).withBot hD hF hz (.id _)
    let N : Set (CantorPower (WithBot I)) :=
      {v | ∃ p ∈ K, ¬ ((f v, p) ∈ U ↔ p ∈ transferSection h S (e (v ⊥)))}
    have hN : AnalyticSet N := analyticSet_exists_ne h hS hSE hD hF hK hK' hU hf.measurable
      (hef.continuous_root.comp (continuous_apply ⊥)).measurable
    have hN' (q : ProjectionKeeping (WithBot I)) : ∃ u, q u ∉ N := by
      obtain ⟨u, hu⟩ := hef.exists_rel q
      exact ⟨u, fun ⟨p, _, hne⟩ ↦ hne (Set.ext_iff.1 hu p)⟩
    obtain ⟨q₃, h₃⟩ := ProjectionKeeping.exists_forall_comp_notMem hL hN hN' (q.comp q₂)
    obtain ⟨q₄, h₄⟩ := ProjectionKeeping.exists_forall_comp_notMem hR hN hN' ((q.comp q₂).comp q₃)
    let u : CantorPower (WithBot (I ⊕ I)) := q₃ (q₄ fun _ _ ↦ false)
    have h1 : q (q₂ u) ∘ L ∉ N := h₃ _
    have h2 : q (q₂ u) ∘ R ∉ N := h₄ _
    obtain ⟨p, hp, hpz⟩ := hq₂ u
    have h3 : ¬ ((f (q (q₂ u) ∘ L), z (q₂ u)) ∈ U ↔ (f (q (q₂ u) ∘ R), z (q₂ u)) ∈ U) := hq (q₂ u)
    have h4 : (f (q (q₂ u) ∘ L), p) ∈ U ↔ p ∈ transferSection h S (e (q (q₂ u) ⊥)) :=
      not_not.1 fun hne ↦ h1 ⟨p, hp, hne⟩
    have h5 : (f (q (q₂ u) ∘ R), p) ∈ U ↔ p ∈ transferSection h S (e (q (q₂ u) ⊥)) :=
      not_not.1 fun hne ↦ h2 ⟨p, hp, hne⟩
    exact h3 (((hinv _ _ _ hpz).trans (h4.trans h5.symm)).trans (hinv _ _ _ hpz).symm)

/-- **Borel sections under the reading principle**: assume [the reading principle](hyp:hR). Let F be
an equivalence relation that is [the union of countably many](hyp:hF) [closed sets](hyp:hD), let h
be an isomorphism of the measurable spaces X/E and Y/F, and let S be [a Borel family](hyp:hS) of
[E-invariant sets](hyp:hSE). [Then there is a continuous injection ε of the Cantor space such that
the sets that correspond to the sections of S at ε(τ) form a Borel family](goal). -/
theorem SacksReading.exists_borel_sections (hR : SacksReading) (hS : MeasurableSet S)
    (hSE : ∀ t x x', E.r x x' → (t, x) ∈ S → (t, x') ∈ S) (hD : ∀ m, IsClosed (D m))
    (hF : ∀ y y', F.r y y' ↔ ∃ m, (y, y') ∈ D m) :
    ∃ ε : (ℕ → Bool) → ℕ → Bool, Continuous ε ∧ Function.Injective ε ∧
      MeasurableSet {p : (ℕ → Bool) × Y | p.2 ∈ transferSection h S (ε p.1)} := by
  obtain ⟨I, _, _, _, e, f, U, hU, hef⟩ :=
    hR.exists_reads_borel (measurableSet_transferSection h hS hSE)
  obtain ⟨p, hp⟩ := hef.exists_invariant h hD hF hU
  obtain ⟨q₁, q₂, hq⟩ := (hef.comp p).exists_fork h hS hSE hD hF hU hp
  have hef₁ := (hef.comp p).comp q₁
  let ε : (ℕ → Bool) → ℕ → Bool := (e ∘ p.root) ∘ q₁.root
  let d (τ : ℕ → Bool) : ℕ → Bool := f (p (q₂ fun _ ↦ τ))
  have hd : Continuous d := ((hef.comp p).comp q₂).continuous_value.comp
    (continuous_pi fun _ ↦ continuous_id)
  -- the section of U at d(τ) corresponds to the section of S at ε(τ) for almost all τ
  let G : Set (ℕ → Bool) := {τ | ∃ y, ¬ ((d τ, y) ∈ U ↔ y ∈ transferSection h S (ε τ))}
  have hG : #G < 𝔠 := by
    obtain ⟨ι, P, hι, hP, hP', hcov⟩ := hR.exists_cover hD hF
    let N (i : ι) : Set (ℕ → Bool) :=
      {τ | ∃ y ∈ P i, ¬ ((d τ, y) ∈ U ↔ y ∈ transferSection h S (ε τ))}
    have hN (i : ι) : (N i).Countable := by
      by_contra hunc
      obtain ⟨j, hj, hj', hjN⟩ := exists_cantor_injection_of_analyticSet
        (analyticSet_exists_ne h hS hSE hD hF (hP i) (hP' i) hU hd.measurable
          hef₁.continuous_root.measurable) hunc
      obtain ⟨u, τ, hu, h1⟩ := (hef.comp p).exists_rel_range q₁ hj hj'
      obtain ⟨y, -, hne⟩ := hjN (mem_range_self τ)
      refine hne ((hq u (fun _ ↦ j τ) hu y).symm.trans ?_)
      have h2 : (e ∘ p.root) (q₁ u ⊥) = ε (j τ) := by
        rw [ProjectionKeeping.root_apply, hu]
        rfl
      have h3 := Set.ext_iff.1 h1 y
      rw [h2] at h3
      exact h3
    have hGN : G ⊆ ⋃ i, N i := by
      rintro τ ⟨y, hne⟩
      obtain ⟨i, y', hy', hyy'⟩ := hcov y
      refine mem_iUnion.2 ⟨i, y', hy', fun h1 ↦ hne ?_⟩
      have h2 : (d τ, y) ∈ U ↔ (d τ, y') ∈ U := hp _ _ _ hyy'
      exact h2.trans (h1.trans (transferSection_congr h hyy').symm)
    calc #G ≤ #(⋃ i, N i) := Cardinal.mk_le_mk_of_subset hGN
      _ ≤ Cardinal.sum fun i ↦ #(N i) := Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum fun _ : ι ↦ ℵ₀ := Cardinal.sum_le_sum _ _ fun i ↦ (hN i).le_aleph0
      _ = #ι * ℵ₀ := by simp
      _ < 𝔠 := Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hι Cardinal.aleph0_lt_continuum
  obtain ⟨j, hj, hj', hjG⟩ := exists_continuous_injective_notMem hG
  refine ⟨ε ∘ j, hef₁.continuous_root.comp hj, hef₁.injective_root.comp hj', ?_⟩
  have h1 : {p : (ℕ → Bool) × Y | p.2 ∈ transferSection h S ((ε ∘ j) p.1)} =
      (fun p ↦ (d (j p.1), p.2)) ⁻¹' U := by
    ext ⟨τ, y⟩
    exact (not_not.1 (not_exists.1 (hjG τ) y)).symm
  rw [h1]
  exact (((hd.comp hj).measurable.comp measurable_fst).prodMk measurable_snd) hU

end Main

end Toolkit.Foundations.Topology
