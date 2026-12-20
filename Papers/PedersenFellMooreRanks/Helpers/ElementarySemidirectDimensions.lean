module

public import Papers.PedersenFellMooreRanks.Helpers.CommonEigencharacters

/-!
# Dimension bounds from an abelian normal factor

In finite dimension an arbitrary abelian normal factor has a common eigenline.
The finite quotient translates span any irreducible representation, so its dimension is at
most the quotient order. Finiteness of the normal factor is not assumed.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks

/-- For a semidirect product of an abelian group by a finite group, if
[a finite-dimensional complex representation is irreducible](hyp:hi), then
[its dimension is at most the order of the finite group](goal). -/
theorem abelianFiniteSemidirect_finrank_le
    {N F V : Type*} [CommGroup N] [Group F] [Finite F]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (φ : F →* MulAut N) (ρ : Representation ℂ (SemidirectProduct N F φ) V)
    (hi : ρ.IsIrreducible) : Module.finrank ℂ V ≤ Nat.card F := by
  classical
  have : Nontrivial V := hi.nontrivial
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨W, hWd, hWi⟩ := abelian_invariantLine (ρ.comp SemidirectProduct.inl)
  have hWne : W ≠ ⊥ := by
    intro he
    have hz : Module.finrank ℂ W = 0 := by simp [he]
    omega
  obtain ⟨w, hw, hwne⟩ := W.ne_bot_iff.mp hWne
  have hWspan := eq_span_singleton_of_mem_of_finrank_eq_one hWd hw hwne
  have hc : ∀ n : N, ∃ c : ℂ, ρ (SemidirectProduct.inl n) w = c • w := by
    intro n
    have hmem := hWi n w hw
    rw [hWspan] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨c, hc.symm⟩
  choose c hc using hc
  have htop := semidirect_irreducible_span_eigenvector φ ρ hi w hwne c hc
  have hd : Module.finrank ℂ (Submodule.span ℂ
      (Set.range (fun f : F ↦ ρ (SemidirectProduct.inr f) w))) ≤ Fintype.card F :=
    finrank_range_le_card (fun f : F ↦ ρ (SemidirectProduct.inr f) w)
  rw [htop, finrank_top] at hd
  simpa only [Fintype.card_eq_nat_card] using hd

end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
/-- If [a complex representation of a monoid is irreducible](hyp:hi) and
[a homomorphism from another monoid onto it is surjective](hyp:hf), then
[the representation obtained by composing with that homomorphism is irreducible](goal). -/
theorem representation_isIrreducible_comp_of_surjective
    {A B V : Type*} [Monoid A] [Monoid B] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ B V) (hi : ρ.IsIrreducible)
    (f : A →* B) (hf : Function.Surjective f) : Representation.IsIrreducible (ρ.comp f) := by
  have : ρ.IsIrreducible := hi
  have : Nontrivial V := hi.nontrivial
  apply IsSimpleOrder.of_forall_eq_top
  intro W hW
  let T : Subrepresentation ρ :=
    ⟨W.toSubmodule, fun b v hv ↦ by
      obtain ⟨a, rfl⟩ := hf b
      exact W.apply_mem_toSubmodule a hv⟩
  have hTne : T ≠ ⊥ := by
    intro he
    apply hW
    apply Subrepresentation.toSubmodule_injective
    simpa only [Subrepresentation.toSubmodule_bot] using
      congrArg Subrepresentation.toSubmodule he
  have hTtop : T = ⊤ := (eq_bot_or_eq_top T).resolve_left hTne
  apply Subrepresentation.toSubmodule_injective
  simpa only [Subrepresentation.toSubmodule_top] using
    congrArg Subrepresentation.toSubmodule hTtop
end Papers.PedersenFellMooreRanks

