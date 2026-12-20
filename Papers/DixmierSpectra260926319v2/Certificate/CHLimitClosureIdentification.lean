module

public import Papers.DixmierSpectra260926319v2.Certificate.GoodClosureAmbientInclusion
public import Papers.DixmierSpectra260926319v2.Certificate.GoodOrbitClosureStandardBorel
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2BorelGraphSelector

/-!
# Identifying paths with good closures of the joined residual

The actual closure of a supplied residual representative has the prescribed
intersection as its ambient image. The measurable inverse-limit map
therefore identifies that ambient image with the supplied cofinal subpath.
Lusin–Souslin gives the Borel inverse for the resulting injective map into
the residual good-closure space.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

variable {G X D : Type*} [Group G] [MulAction G X]
  [tG : TopologicalSpace G] [SeparableSpace G] [MeasurableSpace D] [StandardBorelSpace D]

/-- TeX 4236–4240. A measurable injective cofinal code and its residual
representatives give a Borel identification on the resulting range. If
each residual closure is an ambient intersection of a supplied path,
the identification is onto the whole residual good-closure space. -/
theorem exists_CHLimitGoodClosureIdentification
    (t : ℕ → TopologicalSpace X) (hIncreasing : Antitone t)
    (hPolish : ∀ n, @PolishSpace X (t n))
    (hAction : ∀ n, @ContinuousSMul G X _ tG (t n))
    (K : @ClosedOrbitCover G X _ _ (t 0))
    (U : SubMulAction G X) (hClosed : @IsClosed X (iInf t) (U : Set X))
    (hNoLocal : @locallyClosedOrbitLocus G U _ _
      (TopologicalSpace.induced (Subtype.val : U → X) (iInf t)) = ∅)
    (path : D → CompatibleOrbitClosures G t) (hPath : Measurable path)
    (hPathInj : Function.Injective path)
    (r : D → U)
    (hIntersection : ∀ d, @closure X (iInf t) (MulAction.orbit G (r d).val) =
      ⋂ n, ((path d).val n).val) :
    let tU := TopologicalSpace.induced (Subtype.val : U → X) (iInf t)
    ∃ f : D → GoodOrbitClosure G tU,
      MeasurableEmbedding f ∧
      (∀ d, (f d).val = @closure U tU (MulAction.orbit G (r d))) ∧
      (∀ d, (Subtype.val : U → X) '' (f d).val = ⋂ n, ((path d).val n).val) ∧
      ((∀ C : GoodOrbitClosure G tU, ∃ d,
          (Subtype.val : U → X) '' C.val = ⋂ n, ((path d).val n).val) →
        ∃ e : D ≃ᵐ GoodOrbitClosure G tU, ∀ d, e d = f d) := by
  obtain ⟨hAmbientBorel, _, ⟨coordinates, _, hRecover⟩, _⟩ :=
    orbitClosureInverseLimit_borel t hIncreasing hPolish hAction K
  obtain ⟨_, hJoinPolish, _, hJoinAction, _⟩ := smoothHull_countable_join (t 0) t (hPolish 0)
    hPolish (fun n ↦ hIncreasing (Nat.zero_le n)) hIncreasing hAction K
  letI : TopologicalSpace X := iInf t
  letI : PolishSpace X := hJoinPolish
  letI : ContinuousSMul G X := hJoinAction
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  letI : PolishSpace U := hClosed.polishSpace
  letI : ContinuousSMul G U := continuousSMul_subMulAction U
  let tU := (inferInstance : TopologicalSpace U)
  let KU := (K.refine (iInf_le t 0)).restrictToSubMulAction U
  letI : StandardBorelSpace (GoodOrbitClosure G tU) := standardBorelSpace_goodOrbitClosure KU
  letI : StandardBorelSpace (GoodOrbitClosure G (iInf t)) := hAmbientBorel
  have hGood (x : U) : x ∉ (locallyClosedOrbitLocus G : Set U) := fun hx ↦
    notMem_empty x (hNoLocal ▸ hx)
  let f (d : D) : GoodOrbitClosure G tU :=
    ⟨closure (MulAction.orbit G (r d)), r d, hGood (r d), rfl⟩
  have hAmbient (d : D) :
      (Subtype.val : U → X) '' (f d).val = ⋂ n, ((path d).val n).val := by
    change (Subtype.val : U → X) '' (@closure U tU (MulAction.orbit G (r d))) = _
    have hEmbedding : @Topology.IsClosedEmbedding U X tU (iInf t) (Subtype.val : U → X) :=
      hClosed.isClosedEmbedding_subtypeVal
    calc
      _ = @closure X (iInf t) ((Subtype.val : U → X) '' MulAction.orbit G (r d)) :=
        (hEmbedding.closure_image_eq (MulAction.orbit G (r d))).symm
      _ = @closure X (iInf t) (MulAction.orbit G (r d).val) :=
        congrArg (@closure X (iInf t)) (GoodOrbitClosure.subtype_image_orbit U (r d))
      _ = _ := hIntersection d
  let includeClosure := GoodOrbitClosure.toAmbient U hClosed
  have hSquare (d : D) : includeClosure (f d) = coordinates.symm (path d) :=
    Subtype.ext ((hAmbient d).trans (hRecover (path d)).symm)
  have hInclude : MeasurableEmbedding includeClosure :=
    CollapseS2BorelGraphSelector.kechris1995_corollary_15_2_lusin_souslin includeClosure
      (GoodOrbitClosure.measurable_toAmbient U hClosed) (GoodOrbitClosure.injective_toAmbient U hClosed)
  have hf : Measurable f := by
    apply hInclude.measurable_comp_iff.mp
    have hComp : includeClosure ∘ f = coordinates.symm ∘ path := funext hSquare
    rw [hComp]
    exact coordinates.symm.measurable.comp hPath
  have hInj : Function.Injective f := by
    intro d d' h
    apply hPathInj
    apply coordinates.symm.injective
    exact (hSquare d).symm.trans ((congrArg includeClosure h).trans (hSquare d'))
  have hEmbedding : MeasurableEmbedding f :=
    CollapseS2BorelGraphSelector.kechris1995_corollary_15_2_lusin_souslin f hf hInj
  refine ⟨f, hEmbedding, fun _ ↦ rfl, hAmbient, ?_⟩
  intro hOnto
  have hSurj : Function.Surjective f := by
    intro C
    obtain ⟨d, hd⟩ := hOnto C
    refine ⟨d, (GoodOrbitClosure.injective_toAmbient U hClosed) ?_⟩
    exact Subtype.ext ((hAmbient d).trans hd.symm)
  let e := Equiv.ofBijective f ⟨hEmbedding.injective, hSurj⟩
  have hInv : Measurable e.symm := by
    apply hEmbedding.measurable_comp_iff.mp
    have hId : f ∘ e.symm = id := funext e.apply_symm_apply
    rw [hId]
    exact measurable_id
  exact ⟨⟨e, hEmbedding.measurable, hInv⟩, fun _ ↦ rfl⟩

end Papers.DixmierSpectra260926319v2.Certificate
