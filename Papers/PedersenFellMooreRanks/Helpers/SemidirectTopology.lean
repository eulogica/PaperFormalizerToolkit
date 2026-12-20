module
public import Papers.PedersenFellMooreRanks.Helpers.Induced
public import Mathlib.Order.Filter.Finite

/-!
# Topology of the character coordinates and their finite stabilizers

The compact-open character topology is locally compact Hausdorff. Fixed-point sets of the
finite action are closed, so a convergent character sequence eventually has stabilizer
contained in the limit stabilizer. No assertion about representation-dual convergence is assumed.
-/

@[expose] public section

universe u
namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology
variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F)

/-- For [the abelian group](hyp:B), [the finite group](hyp:F), and [its continuous action](hyp:φ),
the [Hausdorff topology on the character space](goal) separates any two distinct characters by
disjoint open neighborhoods. -/
instance semidirectCharactersHausdorff : T2Space (SemidirectCharacters B F φ) := by
  change T2Space (PontryaginDual B)
  infer_instance

/-- For [the locally compact abelian group](hyp:B), [the finite group](hyp:F), and [its continuous
action](hyp:φ), the [local compactness of the character space](goal) gives each character a
compact neighborhood. -/
instance semidirectCharactersLocallyCompact : LocallyCompactSpace (SemidirectCharacters B F φ) := by
  change LocallyCompactSpace (PontryaginDual B)
  infer_instance

omit [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [TopologicalSpace F] [DiscreteTopology F] [Finite F] in
/-- [Evaluating a character at the fixed abelian group element, as a complex number, depends
continuously on the character](goal). -/
lemma semidirectCharacterEval_continuous (b : B) :
    Continuous (fun x : SemidirectCharacters B F φ ↦ (x b : ℂ)) := by
  change Continuous (fun x : PontryaginDual B ↦ (x b : ℂ))
  exact continuous_subtype_val.comp
    (continuous_eval_const (F := B →ₜ* Circle) b)

/-- [Translating characters by a fixed finite-group element is a continuous map on the character
space](goal). -/
lemma semidirectCharacterAction_continuous (f : F) :
    Continuous (fun x : SemidirectCharacters B F φ ↦ f • x) := by
  let ρ : B →ₜ* B :=
    { toMonoidHom := (φ.1 f⁻¹).toMonoidHom, continuous_toFun := φ.2 f⁻¹ }
  have heq : (fun x : SemidirectCharacters B F φ ↦ f • x) =
      (fun x : PontryaginDual B ↦ PontryaginDual.map ρ x) := by
    funext x
    apply PontryaginDual.ext
    intro b
    exact Classical.choose_spec (dualAction_exists B F φ) f x b
  rw [heq]
  exact (PontryaginDual.map ρ).continuous

/-- [The characters fixed by a given finite-group element form a closed subset of the character
space](goal). -/
lemma semidirectStabilizer_fixed_isClosed (f : F) :
    IsClosed {x : SemidirectCharacters B F φ | f ∈ semidirectStabilizer B F φ x} := by
  change IsClosed {x : SemidirectCharacters B F φ | f • x = x}
  exact isClosed_eq (semidirectCharacterAction_continuous B F φ f) continuous_id

/-- If [a sequence of characters converges to a character](hyp:hz), then [the stabilizer of
each sufficiently late character is contained in the stabilizer of the limiting character](goal). -/
lemma semidirectStabilizer_eventually_le
    {z : ℕ → SemidirectCharacters B F φ} {x : SemidirectCharacters B F φ}
    (hz : Tendsto z atTop (𝓝 x)) :
    ∀ᶠ i in atTop, semidirectStabilizer B F φ (z i) ≤ semidirectStabilizer B F φ x := by
  have hevent (f : F) :
      ∀ᶠ i in atTop, f ∉ semidirectStabilizer B F φ x →
        f ∉ semidirectStabilizer B F φ (z i) := by
    by_cases hf : f ∈ semidirectStabilizer B F φ x
    · exact Filter.Eventually.of_forall (fun _ h ↦ (h hf).elim)
    · have hn : {y : SemidirectCharacters B F φ |
          f ∉ semidirectStabilizer B F φ y} ∈ 𝓝 x :=
        (semidirectStabilizer_fixed_isClosed B F φ f).isOpen_compl.mem_nhds hf
      have hi : ∀ᶠ i in atTop, f ∉ semidirectStabilizer B F φ (z i) := hz hn
      exact hi.mono (fun i hi _ ↦ hi)
  filter_upwards [Filter.eventually_all.mpr hevent] with i hi
  intro f hf
  by_contra hfx
  exact hi f hfx hf

end Papers.PedersenFellMooreRanks
