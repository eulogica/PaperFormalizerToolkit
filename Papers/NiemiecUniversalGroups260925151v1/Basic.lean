module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Valued
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Algebra
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.ValueSpaces

/-! Shared assumptions, finite extension predicates, and the four universal-group clauses. -/

@[expose] public section

set_option linter.unusedVariables false

set_option linter.style.openClassical false
set_option warn.classDefReducibility false
open scoped Classical

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology

variable {H : Type u} [AddCommGroup H] -- @realizes H(domain Abelian group)
variable {G : Type u} [AddCommGroup G]

-- @node: ass:extension-property-for-g-r-n-closed-subgroup
/-- For [a group norm](hyp:q) and [a subgroup of the resulting metric group](hyp:K),
[the closed-subgroup condition](goal) means that the subgroup is closed in that metric topology.

@realizes K(subgroup closed in the topology induced by q)
-/
def ExtensionClosedSubgroup (q : AddGroupNorm H) (K : AddSubgroup (WithValue H q)) : Prop :=
  IsClosed (K : Set (WithValue H q))

-- @node: ass:extension-property-for-g-r-n-homomorphism
/-- For [a norm on the source group](hyp:q), [a norm on the target group](hyp:p),
[a subgroup of the source](hyp:K), and [an additive map from that subgroup to the target](hyp:φ),
[the compact-range continuity condition](goal) requires [the map to be continuous](step:1)
and [the closure of its image to be compact](step:2).

@realizes \varphi(continuous additive homomorphism with compact closure of its range)
-/
def ExtensionCompactRangeHom (q : AddGroupNorm H) (p : AddGroupNorm G)
    (K : AddSubgroup (WithValue H q)) (φ : K →+ WithValue G p) : Prop :=
  Continuous φ ∧ -- @realizes \varphi(continuity for the two actual values)
    IsCompact (closure (Set.range φ)) -- @realizes \varphi(compact closure of range)

-- @node: ass:extension-property-for-g-r-n-embedding-case
/-- For [a source norm](hyp:q), [a target norm](hyp:p), [a source subgroup](hyp:K),
and [an additive map from this subgroup to the target](hyp:φ),
[the embedding requirement](goal) is that the map preserve distances when
[the isometry flag](hyp:isometric) is true, and be a topological embedding otherwise. -/
def ExtensionEmbeddingCase (q : AddGroupNorm H) (p : AddGroupNorm G)
    (K : AddSubgroup (WithValue H q)) (φ : K →+ WithValue G p)
    (isometric : Bool) : Prop :=
  if isometric then Isometry φ else Topology.IsEmbedding φ

-- @node: ass:characterizing-niemiec-groups-approximate-extension
/-- For [a target group norm](hyp:p), [a diameter parameter](hyp:r),
[an exponent parameter](hyp:N), and [a set of allowed nonnegative values](hyp:Q),
[the approximate extension property](goal) requires every distance-preserving additive map
from a subgroup of a finite group in the corresponding valued class, with values in the allowed
set, to admit an injective additive map on the whole finite group for each tolerance strictly
between zero and one; this map distorts norms by factors between one minus and one plus the
tolerance, and differs from the original map on the subgroup by at most that tolerance. -/
def ApproximateExtensionProperty (p : AddGroupNorm G) (r : ℝ≥0∞) (N : ℕ)
    (Q : Set ℝ≥0) : Prop :=
  ∀ (H : Type u) [AddCommGroup H] (q : AddGroupNorm H),
    InValuedClass H q r N → Finite H → QValued H q Q →
    ∀ (K : AddSubgroup (WithValue H q)) (φ : K →+ WithValue G p), Isometry φ →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ ψ : WithValue H q →+ WithValue G p, Function.Injective ψ ∧
        AlmostIsometry (WithValue H q) (normAddGroupNorm (WithValue H q))
          (normAddGroupNorm (WithValue G p)) ε ψ ∧
        ∀ k : K, p (ψ k - φ k) ≤ ε

-- @node: ass:amalgamation-isometric-embeddings
/-- Given [a norm on the common source](hyp:p₀), [a norm on the first target](hyp:p₁),
[a norm on the second target](hyp:p₂), [an additive map to the first target](hyp:φ₁),
and [an additive map to the second target](hyp:φ₂), [the joint isometry condition](goal)
requires [the first map to preserve distances](step:1) and
[the second map to preserve distances](step:2). -/
def AmalgamationIsometricEmbeddings {G₀ G₁ G₂ : Type u}
    [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup G₂]
    (p₀ : AddGroupNorm G₀) (p₁ : AddGroupNorm G₁) (p₂ : AddGroupNorm G₂)
    (φ₁ : WithValue G₀ p₀ →+ WithValue G₁ p₁)
    (φ₂ : WithValue G₀ p₀ →+ WithValue G₂ p₂) : Prop := Isometry φ₁ ∧ Isometry φ₂
    -- @realizes \varphi_j(two isometric additive embeddings from the common group)

-- @node: ass:amalgamation-finite-q-valued-case
/-- For [a norm on the first group](hyp:p₁), [a norm on the second group](hyp:p₂),
and [a set of allowed nonnegative values](hyp:Q), [the finite-value amalgamation condition](goal)
requires [zero to be allowed](step:1), [the allowed values to be dense](step:2),
[the allowed values to be closed under addition](step:3), [the first group to be finite](step:4),
[the second group to be finite](step:5), [the first norm to take only allowed values](step:6),
and [the second norm to take only allowed values](step:7). -/
def AmalgamationFiniteValueCase {G₁ G₂ : Type u} [AddCommGroup G₁] [AddCommGroup G₂]
    (p₁ : AddGroupNorm G₁) (p₂ : AddGroupNorm G₂) (Q : Set ℝ≥0) : Prop :=
  0 ∈ Q ∧ Dense Q ∧ (∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ Q) ∧
    Finite G₁ ∧ Finite G₂ ∧ QValued G₁ p₁ Q ∧ QValued G₂ p₂ Q

/-- For [an abelian group](hyp:G), [its norm](hyp:p), [a diameter parameter](hyp:r),
and [an exponent parameter](hyp:N), [the universal-group specification](goal) requires
[completeness and membership in the corresponding valued class](step:1),
[a distance-preserving additive embedding of every finite group in that class](step:2),
[extension of every distance-preserving additive map between finite subgroups to a
distance-preserving automorphism of the whole group](step:3), and
[density of finite-order elements when the exponent parameter is zero](step:4). -/
def UniversalGroupSpecification (G : Type u) [AddCommGroup G] (p : AddGroupNorm G)
    (r : ℝ≥0∞) (N : ℕ) : Prop :=
  (CompleteSpace (WithValue G p) ∧ -- @realizes \mathbb{G}_r(N)(complete)
    InValuedClass G p r N) ∧ -- @realizes \mathbb{G}_r(N)(the r,N valued-group class)
  (∀ (H : Type u) [AddCommGroup H] (q : AddGroupNorm H),
    Finite H → InValuedClass H q r N → -- @realizes H(finite group in the r,N class)
      ∃ f : WithValue H q →+ WithValue G p, Isometry f) ∧
  (∀ (K L : AddSubgroup (WithValue G p)), Finite K → Finite L →
    ∀ f : K →+ L, Isometry f →
      ∃ F : WithValue G p ≃+ WithValue G p, Isometry F ∧ ∀ k : K, F k = f k) ∧
  (N = 0 → DenseFiniteOrderElements G p) -- @realizes \mathbb{G}_r(N)(dense torsion at N=0)

/-- For [a source norm](hyp:q), [a target norm](hyp:p), [a subgroup of the source](hyp:K),
and [an additive map from that subgroup to the target](hyp:φ), [the extension conclusion](goal)
requires [a continuous additive extension to the whole source whose kernel is exactly the
original kernel viewed inside the source](step:1), [a continuous additive extension that is
a topological embedding whenever the original map is a topological embedding](step:2), and
[a continuous additive extension that preserves distances whenever the original map does](step:3).
-/
def ExtensionConclusion (q : AddGroupNorm H) (p : AddGroupNorm G)
    (K : AddSubgroup (WithValue H q)) (φ : K →+ WithValue G p) : Prop :=
  (∃ Φ : WithValue H q →+ WithValue G p, -- @realizes \Phi(additive extension carrier)
    Continuous Φ ∧ -- @realizes \Phi(continuous extension)
    (∀ k : K, Φ k = φ k) ∧ -- @realizes \Phi(agrees with the original map on K)
    Φ.ker = φ.ker.map K.subtype) ∧ -- @realizes \Phi(the same kernel inside H)
  (ExtensionEmbeddingCase q p K φ false → ∃ Φ : WithValue H q →+ WithValue G p,
    Continuous Φ ∧ (∀ k : K, Φ k = φ k) ∧ Topology.IsEmbedding Φ) ∧
  (ExtensionEmbeddingCase q p K φ true → ∃ Φ : WithValue H q →+ WithValue G p,
    Continuous Φ ∧ (∀ k : K, Φ k = φ k) ∧ Isometry Φ)
    -- @realizes \Phi(continuous additive extension, correct kernel, and embedding refinements)

/-- Given [a family of abelian groups indexed by diameter and exponent parameters](hyp:U),
[a norm on each group in that family](hyp:v), [a diameter parameter](hyp:r), and
[an exponent parameter](hyp:N), [the completion-value set](goal) consists of the invariant
norms on the corresponding countable direct sum, bounded by one when the diameter parameter
is one, whose metric completions are additively isometric to the designated member of the
family. -/
def NiemiecCompletionValues (U : ℝ≥0∞ → ℕ → Type u) [∀ r N, AddCommGroup (U r N)]
    (v : ∀ r N, AddGroupNorm (U r N)) (r : ℝ≥0∞) (N : ℕ) :
    Set (invariantValues (gammaFraisse N) r) :=
  {lam | Nonempty (IsometricAddEquiv (valuedCompletion (gammaFraisse N) lam.val)
    (WithValue (U r N) (v r N)))}
    -- @realizes \mathcal{F}_{r,N}(values whose completions are isometric additive copies)

end Papers.NiemiecUniversalGroups260925151v1

