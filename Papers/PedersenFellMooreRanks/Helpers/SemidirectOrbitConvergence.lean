module
public import Papers.PedersenFellMooreRanks.Helpers.SemidirectOrbitTopology
public import Papers.PedersenFellMooreRanks.Helpers.CitedOpenSubgroup
public import Papers.PedersenFellMooreRanks.Helpers.AbelianGroupFourier

/-! # Convergence controls the finite character orbit

An exact C0 bump, transported by the proved Fourier isomorphism and the published canonical
open-subgroup embedding, gives a full C*-element that detects the limit orbit. Its action
on translated character eigenvectors vanishes outside that orbit neighborhood. Those vectors
span each irreducible, giving kernel-open control and compactness of the character sequence.
-/
@[expose] public section
noncomputable section
universe u
namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology ZeroAtInfty
variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F)
/-- For [the abelian topological group](hyp:B), [the finite group](hyp:F), and [its continuous
action on the abelian group](hyp:φ), the [canonical embedding of the abelian group's C*-algebra
into the semidirect product's C*-algebra](goal) is the embedding induced by the open subgroup. -/
noncomputable def semidirectAbelianCStarEmbedding :
    GroupAlgebra B →⋆ₙₐ[ℂ] GroupAlgebra (SemidirectGroup B F φ) :=
  Classical.choose (lee_openSubgroupCStarEmbedding_exists B (SemidirectGroup B F φ)
    SemidirectProduct.inl (semidirect_inl_isOpenEmbedding B F φ))

/-- [Applying the integrated representation to an embedded abelian C*-algebra element gives
the same operator as first restricting the representation to the abelian subgroup and then
applying its integrated representation](goal). -/
lemma semidirectAbelianCStarEmbedding_integrated
    (π : GroupUnitaryRepresentation (SemidirectGroup B F φ)) (a : GroupAlgebra B) :
    (show π.H →L[ℂ] π.H from (groupIntegratedRepresentation (SemidirectGroup B F φ) π).ρ
      (semidirectAbelianCStarEmbedding B F φ a)) =
    (show π.H →L[ℂ] π.H from (groupIntegratedRepresentation B
      (restrictUnitary π SemidirectProduct.inl (semidirect_inl_isOpenEmbedding B F φ).continuous)).ρ a) :=
  (Classical.choose_spec (lee_openSubgroupCStarEmbedding_exists B (SemidirectGroup B F φ)
    SemidirectProduct.inl (semidirect_inl_isOpenEmbedding B F φ))).2 π a

/-- If [the vector transforms under the abelian subgroup by the character](hyp:hξ), then
[the embedded abelian C*-algebra element acts on that vector by multiplication by its Fourier
transform evaluated at the inverse character](goal). -/
lemma semidirectFourier_eigen
    (π : GroupUnitaryRepresentation (SemidirectGroup B F φ))
    (x : SemidirectCharacters B F φ) (ξ : π.H)
    (hξ : ∀ b, π.op (SemidirectProduct.inl b) ξ = (x b : ℂ) • ξ) (a : GroupAlgebra B) :
    (groupIntegratedRepresentation (SemidirectGroup B F φ) π).ρ
      (semidirectAbelianCStarEmbedding B F φ a) ξ =
      (abelianGroupFourierEquiv B a) (show PontryaginDual B from x)⁻¹ • ξ := by
  let πB := restrictUnitary π SemidirectProduct.inl (semidirect_inl_isOpenEmbedding B F φ).continuous
  have hB := abelianGroupFourier_integrated_eigen B πB (show PontryaginDual B from x) ξ hξ a
  have hJ := semidirectAbelianCStarEmbedding_integrated B F φ π a
  exact (congrArg (fun T : π.H →L[ℂ] π.H ↦ T ξ) hJ).trans hB

/-- If [the irreducible representation lies over the character](hyp:hx) and [the Fourier
transform of the abelian C*-algebra element is nonzero at the inverse character](hyp:ha), then
[the embedded element acts as a nonzero operator in that representation](goal). -/
lemma semidirectFourier_nonzero
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    (x : SemidirectCharacters B F φ) (hx : liesOver B F φ π x) (a : GroupAlgebra B)
    (ha : (abelianGroupFourierEquiv B a) (show PontryaginDual B from x)⁻¹ ≠ 0) :
    (groupIntegratedRepresentation (SemidirectGroup B F φ) π.1).ρ
      (semidirectAbelianCStarEmbedding B F φ a) ≠ 0 := by
  obtain ⟨ξ, hξ, hχ⟩ := hx
  intro hz
  have h := semidirectFourier_eigen B F φ π.1 x ξ hχ a
  have heq : (abelianGroupFourierEquiv B a) (show PontryaginDual B from x)⁻¹ • ξ = 0 :=
    h.symm.trans (congrArg (fun T : π.1.H →L[ℂ] π.1.H ↦ T ξ) hz)
  exact (smul_eq_zero.mp heq).elim ha hξ

/-- If [the irreducible representation lies over the character](hyp:hx) and [the Fourier
transform of the abelian C*-algebra element vanishes at the inverse of every character in its
finite-group orbit](hyp:ha), then [the embedded element acts as the zero operator in that
representation](goal). -/
lemma semidirectFourier_zero_off_orbit
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    (x : SemidirectCharacters B F φ) (hx : liesOver B F φ π x) (a : GroupAlgebra B)
    (ha : ∀ f : F, (abelianGroupFourierEquiv B a) (show PontryaginDual B from f • x)⁻¹ = 0) :
    (groupIntegratedRepresentation (SemidirectGroup B F φ) π.1).ρ
      (semidirectAbelianCStarEmbedding B F φ a) = 0 := by
  obtain ⟨ξ, hξ, hχ⟩ := hx
  let T := (groupIntegratedRepresentation (SemidirectGroup B F φ) π.1).ρ
    (semidirectAbelianCStarEmbedding B F φ a)
  have hzero (f : F) : T (π.1.op (SemidirectProduct.inr f) ξ) = 0 := by
    have he := semidirectFourier_eigen B F φ π.1 (f • x) (π.1.op (SemidirectProduct.inr f) ξ)
      (semidirect_weight_translate B F φ π.1 x ξ hχ f) a
    exact he.trans (by rw [ha f, zero_smul]; rfl)
  have hker : Submodule.span ℂ (Set.range (fun f : F ↦ π.1.op (SemidirectProduct.inr f) ξ)) ≤
      T.toLinearMap.ker := Submodule.span_le.mpr (by rintro v ⟨f, rfl⟩; exact hzero f)
  have hspan := semidirect_liesOver_span B F φ π x ξ hξ hχ
  apply ContinuousLinearMap.ext
  intro v
  exact hker (by rw [hspan]; trivial)

/-- If [the representation classes converge to the given class](hyp:hq), [each class in the
sequence lies over its corresponding character](hyp:hz), and [the limiting class lies over the
given character](hyp:hx), then any [open set](hyp:hU) [containing the entire orbit of that
character](hyp:hOrbit) [contains all sufficiently late characters in the sequence](goal). -/
lemma semidirect_orbit_eventually_of_dual_tendsto
    (q : ℕ → UnitaryDual (SemidirectGroup B F φ))
    (π : UnitaryDual (SemidirectGroup B F φ)) (z : ℕ → SemidirectCharacters B F φ)
    (hq : Filter.Tendsto q Filter.atTop (𝓝 π)) (hz : ∀ i, classLiesOver B F φ (q i) (z i))
    (x : SemidirectCharacters B F φ) (hx : classLiesOver B F φ π x)
    (U : Set (SemidirectCharacters B F φ)) (hU : IsOpen U)
    (hOrbit : Set.range (fun f : F ↦ f • x) ⊆ U) :
    ∀ᶠ i in Filter.atTop, z i ∈ U := by
  obtain ⟨h, hx1, hh⟩ := semidirect_orbit_bump B F φ x U hU hOrbit
  let aB : GroupAlgebra B := (abelianGroupFourierEquiv B).symm h
  have haB : abelianGroupFourierEquiv B aB = h := (abelianGroupFourierEquiv B).apply_symm_apply h
  let a := semidirectAbelianCStarEmbedding B F φ aB
  have hπ : (groupIntegratedRepresentation (SemidirectGroup B F φ) (Quotient.out π).1).ρ a ≠ 0 := by
    apply semidirectFourier_nonzero B F φ (Quotient.out π) x hx aB
    exact fun hn ↦ one_ne_zero ((hx1.symm.trans (congrArg (fun h : C₀(PontryaginDual B, ℂ) ↦
      h (show PontryaginDual B from x)⁻¹) haB).symm).trans hn)
  have ho : IsOpen {p : UnitaryDual (SemidirectGroup B F φ) |
      (groupIntegratedRepresentation (SemidirectGroup B F φ) (Quotient.out p).1).ρ a ≠ 0} :=
    TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_range_self a)
  have he := hq (ho.mem_nhds hπ)
  filter_upwards [he] with i hi
  by_contra hn
  apply hi
  apply semidirectFourier_zero_off_orbit B F φ (Quotient.out (q i)) (z i) (hz i) aB
  intro f
  exact (congrArg (fun h : C₀(PontryaginDual B, ℂ) ↦
    h (show PontryaginDual B from f • z i)⁻¹) haB).trans (hh (z i) hn f)


/-- If [the representation classes converge to the given class](hyp:hq) and [each class in
the sequence lies over its corresponding character](hyp:hz), then [the character sequence has
a cluster point, and the limiting representation class lies over every such cluster point](goal). -/
lemma semidirect_liesOver_clusterPoints_map
    (q : ℕ → UnitaryDual (SemidirectGroup B F φ))
    (π : UnitaryDual (SemidirectGroup B F φ)) (z : ℕ → SemidirectCharacters B F φ)
    (hq : Tendsto q atTop (𝓝 π)) (hz : ∀ i, classLiesOver B F φ (q i) (z i)) :
    (∃ x, MapClusterPt x atTop z) ∧
      ∀ x, MapClusterPt x atTop z → classLiesOver B F φ π x := by
  obtain ⟨x, hx⟩ := semidirect_irreducible_liesOver B F φ (Quotient.out π)
  have hcontrol (U : Set (SemidirectCharacters B F φ)) (hU : IsOpen U)
      (hOrbit : Set.range (fun f : F ↦ f • x) ⊆ U) : ∀ᶠ i in atTop, z i ∈ U :=
    semidirect_orbit_eventually_of_dual_tendsto B F φ q π z hq hz x hx U hU hOrbit
  have hc := compact_cluster_of_open_control (Set.range (fun f : F ↦ f • x))
    (Set.finite_range _).isCompact z hcontrol
  refine ⟨hc.1, ?_⟩
  intro y hy
  obtain ⟨f, rfl⟩ := hc.2 y hy
  exact semidirect_liesOver_orbit B F φ (Quotient.out π) x hx f

end Papers.PedersenFellMooreRanks
