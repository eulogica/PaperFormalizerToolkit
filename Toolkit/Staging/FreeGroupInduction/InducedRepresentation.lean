module

public import Toolkit.Staging.FreeGroupInduction.BlockShift

/-!
# The induced representation of the free group of rank two

For a unitary representation ρ of the free group on x₀, x₁, … on H, the shift and the diagonal
operator with the entries 1, −1 and ρ(xₖ) on ℓ²(ℤ, H) define a unitary representation of the free
group on two generators. It is irreducible if ρ is, and two such representations are unitarily
equivalent if and only if the original ones are.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.FreeGroupInduction

universe u v w

variable {H : Type u} {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem rep_mul_apply {G : Type w} [Group G] (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (g h : G) (x : H) :
    ρ (g * h) x = ρ g (ρ h x) := by
  rw [map_mul]
  rfl

theorem rep_apply_inv_apply {G : Type w} [Group G] (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (g : G) (x : H) :
    ρ g (ρ g⁻¹ x) = x := by
  rw [← rep_mul_apply, mul_inv_cancel, map_one]
  rfl

theorem rep_inv_apply_apply {G : Type w} [Group G] (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (g : G) (x : H) :
    ρ g⁻¹ (ρ g x) = x := by
  rw [← rep_mul_apply, inv_mul_cancel, map_one]
  rfl

/-- [An operator that intertwines the generators](hyp:h) of a free group [intertwines the
representations](goal). -/
theorem intertwines_of_generators {α : Type w} {ρ : FreeGroup α →* (H ≃ₗᵢ[ℂ] H)}
    {σ : FreeGroup α →* (K ≃ₗᵢ[ℂ] K)} {T : H →L[ℂ] K}
    (h : ∀ a x, T (ρ (FreeGroup.of a) x) = σ (FreeGroup.of a) (T x)) (g : FreeGroup α) (x : H) :
    T (ρ g x) = σ g (T x) := by
  let S : Subgroup (FreeGroup α) :=
    { carrier := {g | ∀ x, T (ρ g x) = σ g (T x)}
      one_mem' := fun x ↦ by simp
      mul_mem' := fun {a b} ha hb x ↦ by
        rw [rep_mul_apply, rep_mul_apply, ha, hb]
      inv_mem' := fun {a} ha x ↦ by
        have h1 := ha (ρ a⁻¹ x)
        rw [rep_apply_inv_apply] at h1
        rw [h1, rep_inv_apply_apply] }
  have h1 : (⊤ : Subgroup (FreeGroup α)) ≤ S := by
    rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨a, rfl⟩
    exact h a
  exact h1 (Subgroup.mem_top g) x

/-- [The orthogonal projection onto a closed invariant subspace](hyp:h) of a unitary representation
[commutes with the representation](goal). -/
theorem starProjection_rep_apply {G : Type w} [Group G] (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (V : Submodule ℂ H)
    [V.HasOrthogonalProjection] (h : ∀ g, ∀ x ∈ V, ρ g x ∈ V) (g : G) (x : H) :
    V.starProjection (ρ g x) = ρ g (V.starProjection x) := by
  have h1 : V.map (ρ g).toLinearEquiv.toLinearMap = V := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun x hx ↦ h g x hx) fun x hx ↦ ?_
    exact ⟨ρ g⁻¹ x, h g⁻¹ x hx, rep_apply_inv_apply _ g x⟩
  have h2 := Submodule.starProjection_map_apply (ρ g) V (ρ g x)
  rw [LinearIsometryEquiv.symm_apply_apply] at h2
  rw [← h2]
  simp only [h1]

/-- [The induced representation](goal) on ℓ²(ℤ, H) of the free group on two generators, for [a
representation of the free group on x₀, x₁, …](hyp:ρ): the generator `true` acts as the shift, and
`false` as the diagonal operator with the entries 1, −1 and ρ(xₖ). -/
noncomputable def inducedRep (ρ : FreeGroup ℕ →* (H ≃ₗᵢ[ℂ] H)) :
    FreeGroup Bool →* (lp (fun _ : ℤ ↦ H) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ H) 2) :=
  FreeGroup.lift fun b ↦ bif b then shift H else diagonal fun k ↦ ρ (FreeGroup.of k)

theorem inducedRep_true (ρ : FreeGroup ℕ →* (H ≃ₗᵢ[ℂ] H)) :
    inducedRep ρ (FreeGroup.of true) = shift H := FreeGroup.lift_apply_of

theorem inducedRep_false (ρ : FreeGroup ℕ →* (H ≃ₗᵢ[ℂ] H)) :
    inducedRep ρ (FreeGroup.of false) = diagonal fun k ↦ ρ (FreeGroup.of k) :=
  FreeGroup.lift_apply_of

section Intertwiner

variable {ρ : FreeGroup ℕ →* (H ≃ₗᵢ[ℂ] H)} {σ : FreeGroup ℕ →* (K ≃ₗᵢ[ℂ] K)}
  {T : lp (fun _ : ℤ ↦ H) 2 →L[ℂ] lp (fun _ : ℤ ↦ K) 2}

/-- [An operator that intertwines two induced representations](hyp:h) [is diagonal, with the same
entry everywhere](goal). -/
theorem inducedRep_intertwiner_apply (h : ∀ g f, T (inducedRep ρ g f) = inducedRep σ g (T f))
    (f : lp (fun _ : ℤ ↦ H) 2) (n : ℤ) : T f n = zeroEntry T (f n) := by
  refine apply_eq_zeroEntry (u := fun k ↦ ρ (FreeGroup.of k)) (u' := fun k ↦ σ (FreeGroup.of k))
    (fun f ↦ ?_) (fun f ↦ ?_) f n
  · rw [← inducedRep_true ρ, h, inducedRep_true]
  · rw [← inducedRep_false ρ, h, inducedRep_false]

/-- [The entry of an operator that intertwines two induced representations](hyp:h) [intertwines the
original representations](goal). -/
theorem inducedRep_zeroEntry_intertwines
    (h : ∀ g f, T (inducedRep ρ g f) = inducedRep σ g (T f)) (g : FreeGroup ℕ) (x : H) :
    zeroEntry T (ρ g x) = σ g (zeroEntry T x) := by
  refine intertwines_of_generators (fun k x ↦ ?_) g x
  exact zeroEntry_diagonalEntry (T := T) (u := fun k ↦ ρ (FreeGroup.of k))
    (u' := fun k ↦ σ (FreeGroup.of k)) (fun f ↦ by rw [← inducedRep_true ρ, h, inducedRep_true])
    (fun f ↦ by rw [← inducedRep_false ρ, h, inducedRep_false]) (k + 1 : ℕ) x

end Intertwiner

/-- [Two representations of the free group of infinite rank are unitarily equivalent if and only if
the induced representations of the free group of rank two are](goal). -/
theorem inducedRep_equivalent_iff (ρ : FreeGroup ℕ →* (H ≃ₗᵢ[ℂ] H))
    (σ : FreeGroup ℕ →* (K ≃ₗᵢ[ℂ] K)) :
    (∃ U : H ≃ₗᵢ[ℂ] K, ∀ g x, U (ρ g x) = σ g (U x)) ↔
      ∃ U : lp (fun _ : ℤ ↦ H) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ K) 2,
        ∀ g f, U (inducedRep ρ g f) = inducedRep σ g (U f) := by
  constructor
  · rintro ⟨U, hU⟩
    let T := (blockIsometry (Equiv.refl ℤ) fun _ ↦ U).toContinuousLinearMap
    refine ⟨blockUnitary (Equiv.refl ℤ) fun _ ↦ U, fun g f ↦ ?_⟩
    refine intertwines_of_generators (T := T) (fun b f ↦ ?_) g f
    refine lp.ext (funext fun n ↦ ?_)
    cases b with
    | true => rw [inducedRep_true, inducedRep_true]; rfl
    | false =>
      rw [inducedRep_false, inducedRep_false]
      change U (diagonalEntry _ n (f n)) = diagonalEntry _ n (U (f n))
      match n with
      | Int.ofNat 0 => exact map_neg U _
      | Int.ofNat (k + 1) => exact hU _ _
      | Int.negSucc _ => rfl
  · rintro ⟨U, hU⟩
    let T : lp (fun _ : ℤ ↦ H) 2 →L[ℂ] lp (fun _ : ℤ ↦ K) 2 := (U : _ →L[ℂ] _)
    have hT : ∀ g f, T (inducedRep ρ g f) = inducedRep σ g (T f) := hU
    have h1 (f : lp (fun _ : ℤ ↦ H) 2) (n : ℤ) : U f n = zeroEntry T (f n) :=
      inducedRep_intertwiner_apply hT f n
    have h2 (x : H) : U (lp.single 2 0 x) = lp.single 2 0 (zeroEntry T x) := by
      refine lp.ext (funext fun n ↦ ?_)
      rw [h1]
      by_cases hn : n = 0
      · subst hn
        rw [lp.single_apply_self, lp.single_apply_self]
      · rw [lp.single_apply_ne _ _ _ hn, lp.single_apply_ne _ _ _ hn, map_zero]
    have h3 (x : H) : ‖zeroEntry T x‖ = ‖x‖ := by
      rw [← lp.norm_single (E := fun _ : ℤ ↦ K) (p := 2) (by norm_num) 0, ← h2, U.norm_map,
        lp.norm_single (by norm_num)]
    refine ⟨LinearIsometryEquiv.ofSurjective ⟨(zeroEntry T).toLinearMap, h3⟩ fun y ↦ ?_,
      fun g x ↦ inducedRep_zeroEntry_intertwines hT g x⟩
    obtain ⟨f, hf⟩ := U.surjective (lp.single 2 0 y)
    refine ⟨f 0, ?_⟩
    change zeroEntry T (f 0) = y
    rw [← h1, hf, lp.single_apply_self]

/-- [The representation induced from an irreducible representation](hyp:hρ) [is
irreducible](goal). -/
theorem inducedRep_irreducible [CompleteSpace H] {ρ : FreeGroup ℕ →* (H ≃ₗᵢ[ℂ] H)}
    (hρ : ∀ V : Submodule ℂ H, IsClosed (V : Set H) → (∀ g, ∀ v ∈ V, ρ g v ∈ V) → V = ⊥ ∨ V = ⊤)
    (V : Submodule ℂ (lp (fun _ : ℤ ↦ H) 2)) (hV : IsClosed (V : Set (lp (fun _ : ℤ ↦ H) 2)))
    (h : ∀ g, ∀ f ∈ V, inducedRep ρ g f ∈ V) : V = ⊥ ∨ V = ⊤ := by
  have : CompleteSpace V := hV.completeSpace_coe
  let P : lp (fun _ : ℤ ↦ H) 2 →L[ℂ] lp (fun _ : ℤ ↦ H) 2 := V.starProjection
  have hP : ∀ g f, P (inducedRep ρ g f) = inducedRep ρ g (P f) :=
    starProjection_rep_apply (inducedRep ρ) V h
  have h1 := inducedRep_intertwiner_apply hP
  have h2 := inducedRep_zeroEntry_intertwines hP
  have h3 (x : H) : zeroEntry P (zeroEntry P x) = zeroEntry P x := by
    have h4 : P (P (lp.single 2 0 x)) = P (lp.single 2 0 x) :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem V _)
    have h5 := congrArg (fun f : lp (fun _ : ℤ ↦ H) 2 ↦ f 0) h4
    simpa only [h1, lp.single_apply_self] using h5
  let W : Submodule ℂ H := (zeroEntry P - ContinuousLinearMap.id ℂ H).toLinearMap.ker
  have hW (x : H) : x ∈ W ↔ zeroEntry P x = x := by
    rw [LinearMap.mem_ker]
    exact sub_eq_zero
  rcases hρ W (zeroEntry P - ContinuousLinearMap.id ℂ H).isClosed_ker (fun g v hv ↦ by
    rw [hW] at hv ⊢
    rw [h2, hv]) with h4 | h4
  · left
    refine (Submodule.eq_bot_iff V).mpr fun f hf ↦ ?_
    rw [← Submodule.starProjection_eq_self_iff.mpr hf]
    refine lp.ext (funext fun n ↦ (h1 f n).trans ?_)
    have h5 : zeroEntry P (f n) ∈ W := (hW _).mpr (h3 _)
    rw [h4] at h5
    exact (Submodule.mem_bot ℂ).mp h5
  · right
    refine Submodule.eq_top_iff'.mpr fun f ↦ ?_
    refine Submodule.starProjection_eq_self_iff.mp (lp.ext (funext fun n ↦ (h1 f n).trans ?_))
    exact (hW _).mp (h4 ▸ Submodule.mem_top)

end Toolkit.Foundations.Operator.FreeGroupInduction
