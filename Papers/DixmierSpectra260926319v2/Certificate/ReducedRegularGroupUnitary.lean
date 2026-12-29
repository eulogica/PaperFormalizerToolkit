module

public import Papers.DixmierSpectra260926319v2.Certificate.ReducedRegularGroupAlgebra

/-!
# The unitaries of the regular representation

The operators of left translation are unitary elements of the reduced group algebra, and their
linear span is dense. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open scoped CStarAlgebra

universe u

variable (Γ : Type u) [Group Γ]

local notation "H" => CrossedPointL2 Γ
local notation "Op" => CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ
local notation "G" => ReducedRegularGroupAlgebra Γ

/-- The unitaries of the regular representation, as elements of the reduced group algebra. -/
noncomputable def reducedRegularGroupUnitary : Γ →* unitary G where
  toFun g := ⟨⟨reducedRegularGroupOperator Γ g,
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨g, rfl⟩)⟩, by
      let u : unitary Op := Unitary.linearIsometryEquiv.symm (regularPointLeftShift Γ g)
      exact ⟨Subtype.ext u.2.1, Subtype.ext u.2.2⟩⟩
  map_one' := by
    refine Subtype.ext (Subtype.ext (ContinuousLinearMap.ext fun v ↦ ?_))
    exact congrArg (fun e : H ≃ₗᵢ[ℂ] H ↦ e v) (map_one (regularPointLeftShift Γ))
  map_mul' g h := by
    refine Subtype.ext (Subtype.ext (ContinuousLinearMap.ext fun v ↦ ?_))
    exact congrArg (fun e : H ≃ₗᵢ[ℂ] H ↦ e v) (map_mul (regularPointLeftShift Γ) g h)

lemma reducedRegularGroupUnitary_val (g : Γ) :
    (reducedRegularGroupUnitary Γ g : G).val = reducedRegularGroupOperator Γ g := rfl

lemma reducedRegularGroupUnitary_apply (g : Γ) (f : H) (t : Γ) :
    (reducedRegularGroupUnitary Γ g : G).val f t = f (g⁻¹ * t) := rfl

/-- The span of the left translations is dense in the reduced group algebra. -/
theorem dense_span_reducedRegularGroupUnitary :
    Dense (Submodule.span ℂ (Set.range fun g ↦ (reducedRegularGroupUnitary Γ g : G)) : Set G) := by
  let u : Γ →* unitary G := reducedRegularGroupUnitary Γ
  have hsub : Submonoid.closure (Set.range (reducedRegularGroupOperator Γ) ∪
      star (Set.range (reducedRegularGroupOperator Γ))) ≤
      (MonoidHom.mrange (((unitary G).subtype : unitary G →* G).comp u)).map
        ((reducedRegularGroupSubalgebra Γ).subtype : G →* Op) := by
    refine Submonoid.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨g, rfl⟩
      exact ⟨(u g : G), ⟨g, rfl⟩, rfl⟩
    · rintro x ⟨g, hg⟩
      refine ⟨(u g⁻¹ : G), ⟨g⁻¹, rfl⟩, ?_⟩
      have h1 : (u g⁻¹ : G) = star (u g : G) := by
        rw [map_inv]
        rfl
      change (u g⁻¹ : G).val = x
      rw [h1, ← star_star x, ← hg]
      rfl
  have hspan : (StarAlgebra.adjoin ℂ (Set.range (reducedRegularGroupOperator Γ)) : Set Op) ⊆
      Subtype.val '' (Submodule.span ℂ (Set.range fun g ↦ (u g : G)) : Set G) := by
    intro x hx
    have h1 : x ∈ Subalgebra.toSubmodule
        (StarAlgebra.adjoin ℂ (Set.range (reducedRegularGroupOperator Γ))).toSubalgebra := hx
    rw [StarAlgebra.adjoin_eq_span] at h1
    have h2 : Submodule.span ℂ (Submonoid.closure (Set.range (reducedRegularGroupOperator Γ) ∪
        star (Set.range (reducedRegularGroupOperator Γ))) : Set Op) ≤
        (Submodule.span ℂ (Set.range fun g ↦ (u g : G))).map
          ((reducedRegularGroupSubalgebra Γ).subtype : G →ₗ[ℂ] Op) := by
      refine Submodule.span_le.mpr fun y hy ↦ ?_
      obtain ⟨_, ⟨g, rfl⟩, rfl⟩ := hsub hy
      exact ⟨(u g : G), Submodule.subset_span ⟨g, rfl⟩, rfl⟩
    exact h2 h1
  intro T
  have h3 : T.val ∈ closure (Subtype.val ''
      (Submodule.span ℂ (Set.range fun g ↦ (u g : G)) : Set G)) := closure_mono hspan T.2
  have h4 := (Topology.IsInducing.subtypeVal
    (t := (reducedRegularGroupSubalgebra Γ : Set Op))).closure_eq_preimage_closure_image
      (Submodule.span ℂ (Set.range fun g ↦ (u g : G)) : Set G)
  exact h4.symm ▸ h3

end Papers.DixmierSpectra260926319v2.Certificate
