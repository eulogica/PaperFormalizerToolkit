module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Glue

/-! Niemiec's amalgamation lemma for valued abelian groups. -/

public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology

section

variable {r : ℝ≥0∞} {N : ℕ} {G₀ G₁ G₂ : Type u} [AddCommGroup G₀] [AddCommGroup G₁]
  [AddCommGroup G₂] {p₀ : AddGroupNorm G₀} {p₁ : AddGroupNorm G₁} {p₂ : AddGroupNorm G₂}
  {φ₁ : WithValue G₀ p₀ →+ WithValue G₁ p₁} {φ₂ : WithValue G₀ p₀ →+ WithValue G₂ p₂}

/-- The [free amalgam](goal) of two valued groups is their product with the glued semivalue. -/
noncomputable def amalgamSeminorm (φ₁ : WithValue G₀ p₀ →+ WithValue G₁ p₁)
    (φ₂ : WithValue G₀ p₀ →+ WithValue G₂ p₂) :
    AddGroupSeminorm (WithValue G₁ p₁ × WithValue G₂ p₂) :=
  glueSeminorm (normAddGroupSeminorm (WithValue G₁ p₁)) (normAddGroupSeminorm (WithValue G₂ p₂))
    (0 : AddGroupSeminorm (WithValue G₀ p₀)) φ₁ φ₂

/-- A [semivalue on the product](hyp:t) that [extends both values](hyp:h₁,h₂), [vanishes on the
elements to be identified](hyp:h₀) and [satisfies the bound](hyp:hb) [gives an amalgam in the
class](goal). -/
lemma exists_amalgam_of_seminorm (hN : ValidExponentParameter N)
    (hG₁ : InValuedClass G₁ p₁ r N) (hG₂ : InValuedClass G₂ p₂ r N)
    (t : AddGroupSeminorm (WithValue G₁ p₁ × WithValue G₂ p₂))
    (h₁ : ∀ x : WithValue G₁ p₁, t (x, 0) = ‖x‖) (h₂ : ∀ y : WithValue G₂ p₂, t (0, y) = ‖y‖)
    (h₀ : ∀ e, t (φ₁ e, -φ₂ e) ≤ 0) (hb : r = 1 → ∀ z, t z ≤ 1) :
    ∃ (G : Type u) (_ : AddCommGroup G) (p : AddGroupNorm G)
      (ψ₁ : WithValue G₁ p₁ →+ WithValue G p) (ψ₂ : WithValue G₂ p₂ →+ WithValue G p),
      InValuedClass G p r N ∧ Isometry ψ₁ ∧ Isometry ψ₂ ∧ ψ₁.comp φ₁ = ψ₂.comp φ₂ ∧
        (∀ z, ∃ x y, p z = t (x, y)) ∧ (Finite G₁ → Finite G₂ → Finite G) := by
  obtain ⟨D, _, w₁, w₂, hw₁, hw₂, hw, hs, hd⟩ :=
    exists_common_extension t (fun _ ↦ 0) φ₁ φ₂ h₁ h₂ h₀
  let p : AddGroupNorm D := normAddGroupNorm D
  let ψ₁ : WithValue G₁ p₁ →+ WithValue D p := w₁
  let ψ₂ : WithValue G₂ p₂ →+ WithValue D p := w₂
  refine ⟨D, inferInstance, p, ψ₁, ψ₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inValuedClass_iff p r hN]
    refine InNormedClass.of_sum ((inValuedClass_iff p₁ r hN).mp hG₁)
      ((inValuedClass_iff p₂ r hN).mp hG₂) ψ₁ ψ₂ (fun x ↦ (hw₁ x).le) (fun y ↦ (hw₂ y).le) hs
      fun hr z ↦ ?_
    obtain ⟨x, y, rfl⟩ := hs z
    exact (hw x y).trans_le (hb hr _)
  · exact AddMonoidHomClass.isometry_of_norm ψ₁ hw₁
  · exact AddMonoidHomClass.isometry_of_norm ψ₂ hw₂
  · ext e
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (hd e))
  · intro z
    obtain ⟨x, y, rfl⟩ := hs z
    exact ⟨x, y, hw x y⟩
  · intro hf₁ hf₂
    have : Finite (WithValue G₁ p₁ × WithValue G₂ p₂) :=
      inferInstanceAs (Finite (G₁ × G₂))
    exact Finite.of_surjective (fun z : WithValue G₁ p₁ × WithValue G₂ p₂ ↦ w₁ z.1 + w₂ z.2)
      fun z ↦ by
        obtain ⟨x, y, h⟩ := hs z
        exact ⟨(x, y), h⟩

/-- Two [isometric embeddings](hyp:h) [preserve the values](goal). -/
lemma amalgam_norm_eq (h : AmalgamationIsometricEmbeddings p₀ p₁ p₂ φ₁ φ₂)
    (e : WithValue G₀ p₀) : ‖φ₁ e‖ = ‖φ₂ e‖ :=
  ((AddMonoidHomClass.isometry_iff_norm φ₁).mp h.1 e).trans
    ((AddMonoidHomClass.isometry_iff_norm φ₂).mp h.2 e).symm

/-- [The free amalgam extends the first value](goal). -/
lemma amalgamSeminorm_inl (h : AmalgamationIsometricEmbeddings p₀ p₁ p₂ φ₁ φ₂)
    (x : WithValue G₁ p₁) : amalgamSeminorm φ₁ φ₂ (x, 0) = ‖x‖ :=
  glueSeminorm_inl (fun e ↦ (amalgam_norm_eq h e).le.trans (le_add_of_nonneg_right le_rfl)) x

/-- [The free amalgam extends the second value](goal). -/
lemma amalgamSeminorm_inr (h : AmalgamationIsometricEmbeddings p₀ p₁ p₂ φ₁ φ₂)
    (y : WithValue G₂ p₂) : amalgamSeminorm φ₁ φ₂ (0, y) = ‖y‖ :=
  glueSeminorm_inr (fun e ↦ (amalgam_norm_eq h e).ge.trans (le_add_of_nonneg_right le_rfl)) y

/-- [The free amalgam identifies the images of an element of the common subgroup](goal). -/
lemma amalgamSeminorm_diag (e : WithValue G₀ p₀) :
    amalgamSeminorm φ₁ φ₂ (φ₁ e, -φ₂ e) ≤ 0 := glueSeminorm_diag_le _ _ _ _ _ e

end

/-- [Valued abelian groups in a class can be amalgamated in the class, with control of the
values in the finite case](goal). This is Lemma 2.19 of Niemiec's paper. -/
theorem valuedAmalgamation_holds : valuedAmalgamation.{u} := by
  intro r hr N hN G₀ G₁ G₂ _ _ _ p₀ p₁ p₂ hG₀ hG₁ hG₂ φ₁ φ₂ hφ
  have hQ (Q : Set ℝ≥0) (hQ0 : 0 ∈ Q) (hQadd : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ Q)
      (hf₁ : Finite G₁) (hf₂ : Finite G₂) (hQ₁ : QValued G₁ p₁ Q) (hQ₂ : QValued G₂ p₂ Q) :
      ∃ (G : Type u) (_ : AddCommGroup G) (p : AddGroupNorm G)
        (ψ₁ : WithValue G₁ p₁ →+ WithValue G p) (ψ₂ : WithValue G₂ p₂ →+ WithValue G p),
        InValuedClass G p r N ∧ Finite G ∧ QValued G p Q ∧
          Isometry ψ₁ ∧ Isometry ψ₂ ∧ ψ₁.comp φ₁ = ψ₂.comp φ₂ := by
    have : Finite (WithValue G₁ p₁) := hf₁
    have : Finite (WithValue G₂ p₂) := hf₂
    have : Finite (WithValue G₀ p₀) := Finite.of_injective _ hφ.1.injective
    let nrm : WithValue G₁ p₁ ⊕ WithValue G₂ p₂ → ℝ := Sum.elim (‖·‖) (‖·‖)
    obtain ⟨m, hm⟩ := Finite.exists_max nrm
    have hc : 0 ≤ nrm m := by rcases m with x | y <;> exact norm_nonneg _
    have hcQ : (⟨nrm m, hc⟩ : ℝ≥0) ∈ Q := by
      rcases m with x | y
      · exact hQ₁.range_mem x
      · exact hQ₂.range_mem y
    have hc1 (hr : r = 1) : nrm m ≤ 1 := by
      rcases m with x | y
      · exact ((inValuedClass_iff p₁ r hN).mp hG₁).bounded hr x
      · exact ((inValuedClass_iff p₂ r hN).mp hG₂).bounded hr y
    obtain ⟨G, _, p, ψ₁, ψ₂, hG, hψ₁, hψ₂, hψ, hval, hfin⟩ :=
      exists_amalgam_of_seminorm (φ₁ := φ₁) (φ₂ := φ₂) hN hG₁ hG₂
        (truncSeminorm (amalgamSeminorm φ₁ φ₂) (nrm m) hc)
        (fun x ↦ by
          rw [truncSeminorm_apply, amalgamSeminorm_inl hφ]
          exact min_eq_right (hm (.inl x)))
        (fun y ↦ by
          rw [truncSeminorm_apply, amalgamSeminorm_inr hφ]
          exact min_eq_right (hm (.inr y)))
        (fun e ↦ (min_le_right _ _).trans (amalgamSeminorm_diag e))
        (fun hr z ↦ (min_le_left _ _).trans (hc1 hr))
    refine ⟨G, inferInstance, p, ψ₁, ψ₂, hG, hfin hf₁ hf₂, ⟨fun z ↦ ?_⟩, hψ₁, hψ₂, hψ⟩
    obtain ⟨x, y, hxy⟩ := hval z
    obtain ⟨e, he⟩ := exists_glueSeminorm_eq (normAddGroupSeminorm (WithValue G₁ p₁))
      (normAddGroupSeminorm (WithValue G₂ p₂)) (0 : AddGroupSeminorm (WithValue G₀ p₀)) φ₁ φ₂
      (x, y)
    have hsum : (⟨p₁ (x - φ₁ e), apply_nonneg p₁ _⟩ : ℝ≥0) +
        ⟨p₂ (y + φ₂ e), apply_nonneg p₂ _⟩ ∈ Q :=
      hQadd _ (hQ₁.range_mem _) _ (hQ₂.range_mem _)
    have hpz : p z = min (nrm m) (p₁ (x - φ₁ e) + p₂ (y + φ₂ e)) := by
      rw [hxy, truncSeminorm_apply]
      congr 1
      refine he.trans ?_
      change p₁ (x - φ₁ e) + 0 + p₂ (y + φ₂ e) = _
      rw [add_zero]
    rcases min_choice (nrm m) (p₁ (x - φ₁ e) + p₂ (y + φ₂ e)) with h | h
    · convert hcQ using 1
      exact Subtype.ext (hpz.trans h)
    · convert hsum using 1
      exact Subtype.ext (hpz.trans h)
  refine ⟨?_, fun Q h ↦ ?_, fun hf₁ hf₂ ↦ ?_⟩
  · by_cases hr1 : r = 1
    · obtain ⟨G, _, p, ψ₁, ψ₂, hG, hψ₁, hψ₂, hψ, -⟩ :=
        exists_amalgam_of_seminorm (φ₁ := φ₁) (φ₂ := φ₂) hN hG₁ hG₂
          (truncSeminorm (amalgamSeminorm φ₁ φ₂) 1 zero_le_one)
          (fun x ↦ by
            rw [truncSeminorm_apply, amalgamSeminorm_inl hφ]
            exact min_eq_right (((inValuedClass_iff p₁ r hN).mp hG₁).bounded hr1 x))
          (fun y ↦ by
            rw [truncSeminorm_apply, amalgamSeminorm_inr hφ]
            exact min_eq_right (((inValuedClass_iff p₂ r hN).mp hG₂).bounded hr1 y))
          (fun e ↦ (min_le_right _ _).trans (amalgamSeminorm_diag e))
          (fun _ z ↦ min_le_left _ _)
      exact ⟨G, inferInstance, p, ψ₁, ψ₂, hG, hψ₁, hψ₂, hψ⟩
    · obtain ⟨G, _, p, ψ₁, ψ₂, hG, hψ₁, hψ₂, hψ, -⟩ :=
        exists_amalgam_of_seminorm (φ₁ := φ₁) (φ₂ := φ₂) hN hG₁ hG₂ (amalgamSeminorm φ₁ φ₂)
          (amalgamSeminorm_inl hφ) (amalgamSeminorm_inr hφ) amalgamSeminorm_diag
          (fun h ↦ absurd h hr1)
      exact ⟨G, inferInstance, p, ψ₁, ψ₂, hG, hψ₁, hψ₂, hψ⟩
  · exact hQ Q h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
  · obtain ⟨G, _, p, ψ₁, ψ₂, hG, hf, -, hψ₁, hψ₂, hψ⟩ := hQ Set.univ (Set.mem_univ _)
      (fun _ _ _ _ ↦ Set.mem_univ _) hf₁ hf₂ ⟨fun _ ↦ Set.mem_univ _⟩ ⟨fun _ ↦ Set.mem_univ _⟩
    exact ⟨G, inferInstance, p, ψ₁, ψ₂, hG, hf, hψ₁, hψ₂, hψ⟩

end Papers.NiemiecUniversalGroups260925151v1
