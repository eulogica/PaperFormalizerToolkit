module

public import Papers.DixmierSpectra260926319v2.Certificate.GoodOrbitClosureStandardBorel
public import Papers.DixmierSpectra260926319v2.Certificate.ClopenResidualClosure

/-!
# Realization of a cofinal active subpath

The Borel fusion representative lies in the joined residual if some
coordinate of the path avoids each earlier core. Its joined orbit
closure is the intersection of the supplied active closures.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

variable {G X D : Type*} [Group G] [MulAction G X]
  [tG : TopologicalSpace G] [SeparableSpace G]
  [mX : MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace D]

/-- TeX 4230–4237, for a supplied measurable map into the cofinal system of
actual orbit closures. Each earlier core is avoided by one path coordinate. -/
theorem exists_measurable_CHLimitResidualRepresentative
    (P : BorelQuotientPresentation X)
    (hOrbit : ∀ (g : G) (x : X), P.relation.r x (g • x))
    (t : ℕ → TopologicalSpace X) (hIncreasing : Antitone t)
    (hPolish : ∀ n, @PolishSpace X (t n))
    (hAction : ∀ n, @ContinuousSMul G X _ tG (t n))
    (K : @ClosedOrbitCover G X _ _ (t 0))
    (hBorel : mX = @borel X (iInf t))
    (H : ℕ → Set (Quotient P.relation))
    (path : D → CompatibleOrbitClosures G t) (hPath : Measurable path)
    (hAvoid : ∀ d k, ∃ n, ((path d).val n).val ⊆ P.quotientMap ⁻¹' (H k)ᶜ) :
    let U := activeResidualSubMulAction P (⋃ n, H n) hOrbit
    ∃ r : D → U, Measurable r ∧ ∀ d,
      (∀ n, @closure X (t n) (MulAction.orbit G (r d).val) = ((path d).val n).val) ∧
      @closure X (iInf t) (MulAction.orbit G (r d).val) = ⋂ n, ((path d).val n).val := by
  obtain ⟨_, _, _, chooseRep, hChooseRep, hCoordinates⟩ :=
    orbitClosureInverseLimit_borel t hIncreasing hPolish hAction K
  have hOutside (d : D) : P.quotientMap (chooseRep (path d)) ∈ (⋃ k, H k)ᶜ := by
    intro h
    obtain ⟨k, hk⟩ := mem_iUnion.mp h
    obtain ⟨n, hn⟩ := hAvoid d k
    have hx : chooseRep (path d) ∈ ((path d).val n).val := by
      rw [← hCoordinates (path d) n]
      letI : TopologicalSpace X := t n
      exact subset_closure (MulAction.mem_orbit_self _)
    exact hn hx hk
  have hMeas : Measurable (chooseRep ∘ path) := by
    rw [hBorel]
    exact hChooseRep.comp hPath
  let U := activeResidualSubMulAction P (⋃ n, H n) hOrbit
  let r (d : D) : U := ⟨chooseRep (path d), hOutside d⟩
  have hMeasR : Measurable r := hMeas.subtype_mk
  refine ⟨r, hMeasR, fun d => ⟨hCoordinates (path d), ?_⟩⟩
  change @closure X (iInf t) (MulAction.orbit G (chooseRep (path d))) =
    ⋂ n, ((path d).val n).val
  simp only [closure_join_eq_iInter t hIncreasing, hCoordinates]

end Papers.DixmierSpectra260926319v2.Certificate
