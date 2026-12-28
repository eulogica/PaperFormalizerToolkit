module

public import Papers.LiminaryCharacterization20261113.Helpers.FiniteRanks

/-! # The introductory characterization of bounded finite Pedersen ranks -/

public section

universe u

namespace Papers.LiminaryCharacterization20261113

-- @env: S2
variable {A : Type u} [NonUnitalCStarAlgebra A]

-- @node: thm:intro-finite
/-- If [the algebra is separable](hyp:hSep) and [it is nonzero, separable, type I with
finite-dimensional irreducible representations, and n is at least one](hyp:hA), then [its Pedersen
rank is at most n exactly when the representation dimension is locally constant on the spectrum and
is everywhere at most n](goal). -/
theorem intro_finite (hSep : Separability A)
    (n : ℕ) (hA : IntroFiniteDomain A n) :
    pedersenRank A ≤ (n : Ordinal) ↔
      IsLocallyConstant (dimensionWeight A) ∧ ∀ t : Spectrum A, dimensionWeight A t ≤ n :=
  by
    have hfinite : FinitePedersenDomain A n := ⟨hA.1, hA.2.2.1, hA.2.2.2⟩
    have hrank := (finite_pedersen hSep n hfinite).1
    have hlength :=
      (homogeneous_filtration hSep hA.2.2.1).2.2
    constructor
    · intro hbound
      obtain ⟨hlen, hdim⟩ := hrank.mp hbound
      exact ⟨(hlength.mp hlen).2, hdim⟩
    · rintro ⟨hloc, hdim⟩
      exact hrank.mpr ⟨hlength.mpr ⟨hA.1, hloc⟩, hdim⟩

end Papers.LiminaryCharacterization20261113
