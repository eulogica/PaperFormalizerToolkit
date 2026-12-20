module

public import Papers.NiemiecUniversalGroups260925151v1.Basic

/-! The cited amalgamation proposition, including its separate finite range refinement. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.openClassical false
set_option warn.classDefReducibility false
open scoped Classical

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology

-- @node: lem:amalgamation
/-- The [valued amalgamation assertion](goal) says that, for admissible diameter and
exponent parameters, two isometric embeddings from a common valued Abelian group
admit [a common valued group with commuting isometric embeddings](step:1),
[a finite amalgam with values in Q under the finite Q-valued hypotheses](step:2), and
[a finite amalgam whenever both target groups are finite](step:3).

Piotr Niemiec (2013), Universal valued Abelian groups, Lemma 2.19.
Handle: cite:niemiec-lemma-2-19; https://arxiv.org/abs/1103.1623. -/
def valuedAmalgamation : Sort 0 :=
  ∀ r : ℝ≥0∞, ValidDiameterParameter r → ∀ N : ℕ, ValidExponentParameter N →
  ∀ (G₀ G₁ G₂ : Type u) -- @realizes G_i(the three Abelian carrier groups)
    [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup G₂]
    (p₀ : AddGroupNorm G₀) (p₁ : AddGroupNorm G₁)
    (p₂ : AddGroupNorm G₂), -- @realizes p_i(the three genuine group values)
    InValuedClass G₀ p₀ r N → InValuedClass G₁ p₁ r N → InValuedClass G₂ p₂ r N →
    ∀ (φ₁ : WithValue G₀ p₀ →+ WithValue G₁ p₁)
      (φ₂ : WithValue G₀ p₀ →+ WithValue G₂ p₂),
      AmalgamationIsometricEmbeddings p₀ p₁ p₂ φ₁ φ₂ →
      (∃ (G : Type u) (_ : AddCommGroup G) (p : AddGroupNorm G)
        (ψ₁ : WithValue G₁ p₁ →+ WithValue G p)
        (ψ₂ : WithValue G₂ p₂ →+ WithValue G p), -- @realizes \psi_j(amalgam embeddings)
        InValuedClass G p r N ∧ Isometry ψ₁ ∧ Isometry ψ₂ ∧ ψ₁.comp φ₁ = ψ₂.comp φ₂) ∧
      (∀ Q : Set ℝ≥0, AmalgamationFiniteValueCase p₁ p₂ Q →
        ∃ (G : Type u) (_ : AddCommGroup G) (p : AddGroupNorm G)
          (ψ₁ : WithValue G₁ p₁ →+ WithValue G p)
          (ψ₂ : WithValue G₂ p₂ →+ WithValue G p),
          InValuedClass G p r N ∧ Finite G ∧ QValued G p Q ∧
            Isometry ψ₁ ∧ Isometry ψ₂ ∧ ψ₁.comp φ₁ = ψ₂.comp φ₂) ∧
      (Finite G₁ → Finite G₂ → ∃ (G : Type u) (_ : AddCommGroup G) (p : AddGroupNorm G)
        (ψ₁ : WithValue G₁ p₁ →+ WithValue G p)
        (ψ₂ : WithValue G₂ p₂ →+ WithValue G p),
        InValuedClass G p r N ∧ Finite G ∧ Isometry ψ₁ ∧ Isometry ψ₂ ∧
          ψ₁.comp φ₁ = ψ₂.comp φ₂)

end Papers.NiemiecUniversalGroups260925151v1
