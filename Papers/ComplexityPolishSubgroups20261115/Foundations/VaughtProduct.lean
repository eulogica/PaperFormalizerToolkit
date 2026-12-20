module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtBasis

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.VaughtTransforms

open Set Filter
open scoped Topology

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [BaireSpace G] [MulAction G X]

/-- Nonmeagreness on an open parameter can be tested by iterating a comeagre transform
and a nonmeagre transform over two open sets whose products stay in the parameter.
This is the product-neighborhood identity used in equation (3.3) of Farah–Solecki. -/
theorem mem_delta_iff_exists_delta_star (V : Set G) (hV : IsOpen V) (A : Set X) (x : X)
    (hSection : BaireMeasurableSet {g : G | g • x ∈ A}) :
    x ∈ delta V A ↔
      ∃ W U : Set G, IsOpen W ∧ 1 ∈ W ∧ IsOpen U ∧
        (∀ w ∈ W, ∀ u ∈ U, w * u ∈ V) ∧ x ∈ delta U (star W A) := by
  constructor
  · intro hx
    let T : Set G := V ∩ {g : G | g • x ∈ A}
    obtain ⟨B, hB, hBne, hBT⟩ :=
      exists_open_of_baireMeasurable_nonmeagre (T := T) (hV.baireMeasurableSet.inter hSection) hx
    have hBVne : (B ∩ V).Nonempty := by
      by_contra h
      have hSub : B ⊆ B \ T := by
        intro g hg
        exact ⟨hg, fun hT ↦ h ⟨g, hg, hT.1⟩⟩
      have hMeagre : IsMeagre B := hBT.mono hSub
      exact (not_isMeagre_of_isOpen hB hBne) hMeagre
    obtain ⟨u₀, hu₀⟩ := hBVne
    have hOpen : IsOpen ((fun p : G × G ↦ p.1 * p.2) ⁻¹' (B ∩ V)) :=
      (hB.inter hV).preimage continuous_mul
    have hN : ((fun p : G × G ↦ p.1 * p.2) ⁻¹' (B ∩ V)) ∈ 𝓝 ((1 : G), u₀) :=
      hOpen.mem_nhds (by simpa only [mem_preimage, one_mul] using hu₀)
    obtain ⟨W₀, hW₀, U₀, hU₀, hProd⟩ := mem_nhds_prod_iff.mp hN
    have hWI := mem_interior_iff_mem_nhds.mpr hW₀
    have hUI := mem_interior_iff_mem_nhds.mpr hU₀
    have hSub (w : G) (hw : w ∈ interior W₀) (u : G) (hu : u ∈ interior U₀) :
        w * u ∈ B ∩ V := by
      exact hProd (show (w, u) ∈ W₀ ×ˢ U₀ from ⟨interior_subset hw, interior_subset hu⟩)
    refine ⟨interior W₀, interior U₀, isOpen_interior, hWI, isOpen_interior,
      fun w hw u hu ↦ (hSub w hw u hu).2, ?_⟩
    refine fun hMeagre ↦ (not_isMeagre_of_isOpen isOpen_interior ⟨u₀, hUI⟩) (hMeagre.mono ?_)
    intro u hu
    refine ⟨hu, ?_⟩
    change IsMeagre {w : G | w ∈ interior W₀ ∧ w • (u • x) ∉ A}
    apply ((isMeagre_preimage_homeomorph_iff (Homeomorph.mulRight u) (B \ T)).2 hBT).mono
    intro w hw
    change w * u ∈ B \ T
    refine ⟨(hSub w hw.1 u hu).1, ?_⟩
    intro hT
    have hA' : (w * u) • x ∈ A := hT.2
    exact hw.2 (by simpa only [mul_smul] using hA')
  · rintro ⟨W, U, hW, hOne, _, hProd, hx⟩ hMeagre
    change ¬IsMeagre {u : G | u ∈ U ∧ u • x ∈ star W A} at hx
    by_cases hne : {u : G | u ∈ U ∧ u • x ∈ star W A}.Nonempty
    · obtain ⟨u, hu, hStar⟩ := hne
      change IsMeagre {w : G | w ∈ W ∧ w • (u • x) ∉ A} at hStar
      have hGood : IsMeagre {w : G | w ∈ W ∧ w • (u • x) ∈ A} := by
        apply ((isMeagre_preimage_homeomorph_iff (Homeomorph.mulRight u)
          {g : G | g ∈ V ∧ g • x ∈ A}).2 hMeagre).mono
        intro w hw
        change w * u ∈ V ∧ (w * u) • x ∈ A
        exact ⟨hProd w hw.1 u hu, by simpa only [mul_smul] using hw.2⟩
      refine (not_isMeagre_of_isOpen hW ⟨1, hOne⟩) ((hGood.union hStar).mono ?_)
      intro w hw
      by_cases hm : w • (u • x) ∈ A
      · exact Or.inl ⟨hw, hm⟩
      · exact Or.inr ⟨hw, hm⟩
    · exact hx (by rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact IsMeagre.empty)

end Papers.ComplexityPolishSubgroups20261115.VaughtTransforms
