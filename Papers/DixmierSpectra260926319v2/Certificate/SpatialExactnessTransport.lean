module

public import Papers.DixmierSpectra260926319v2.Certificate.SpatialTensorExactness

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

/-- A commutative diagram with vertical equivalences transports exactness
across its two horizontal maps. -/
theorem CStarShortExactPair.of_commuting_equivalences
    {E F G E' F' G' : Type*} [Zero G] [Zero G']
    {i : E → F} {q : F → G} {i' : E' → F'} {q' : F' → G'}
    (h : CStarShortExactPair i q)
    (eE : E ≃ E') (eF : F ≃ F') (eG : G ≃ G') (e0 : eG 0 = 0)
    (hi : ∀ a : E, eF (i a) = i' (eE a))
    (hq : ∀ b : F, eG (q b) = q' (eF b)) :
    CStarShortExactPair i' q' := by
  obtain ⟨hinj, hsurj, hker⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    obtain ⟨a, rfl⟩ := eE.surjective a
    obtain ⟨b, rfl⟩ := eE.surjective b
    have hApplied : eF (i a) = eF (i b) :=
      (hi a).trans (hab.trans (hi b).symm)
    exact congrArg eE (hinj (eF.injective hApplied))
  · intro c
    obtain ⟨c, rfl⟩ := eG.surjective c
    obtain ⟨b, rfl⟩ := hsurj c
    exact ⟨eF b, (hq b).symm⟩
  · intro b
    obtain ⟨b, rfl⟩ := eF.surjective b
    rw [← hq, ← e0, eG.injective.eq_iff, hker]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨eE a, (hi a).symm⟩
    · rintro ⟨a, ha⟩
      obtain ⟨a, rfl⟩ := eE.surjective a
      rw [← hi] at ha
      exact ⟨a, eF.injective ha⟩

#print axioms CStarShortExactPair.of_commuting_equivalences

end Papers.DixmierSpectra260926319v2.Certificate
