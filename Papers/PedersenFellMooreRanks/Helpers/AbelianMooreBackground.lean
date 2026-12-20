module
public import Papers.PedersenFellMooreRanks.Helpers.Semidirect
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedralMoore

/-!
# Every locally compact Abelian group is Moore

This assembles the existing general finite-Abelian semidirect source with the trivial finite
factor and an actual continuous surjective group homomorphism. No countability is assumed.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

-- @node: helper:locally-compact-abelian-moore
/-- Every [locally compact Hausdorff abelian topological group B](hyp:B)
[is a Moore group: all its irreducible strongly continuous unitary representations are
finite-dimensional](goal). -/
theorem locallyCompactAbelian_isMoore (B : Type u) [CommGroup B] [TopologicalSpace B]
    [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B] : IsMooreGroup B := by
  let φ : {ψ : PUnit.{u + 1} →* MulAut B // ∀ f, Continuous (ψ f)} :=
    ⟨1, fun _ ↦ continuous_id⟩
  let : TopologicalSpace (SemidirectProduct B PUnit.{u + 1} 1) :=
    TopologicalSpace.induced
      (fun s : SemidirectProduct B PUnit.{u + 1} 1 ↦ (s.left, s.right)) inferInstance
  let f : SemidirectProduct B PUnit.{u + 1} 1 →* B := {
    toFun := fun s ↦ s.left
    map_one' := rfl
    map_mul' := fun _ _ ↦ rfl }
  have hs : Function.Surjective f := by
    intro b
    exact ⟨SemidirectProduct.inl b, rfl⟩
  let e : SemidirectProduct B PUnit.{u + 1} 1 ≃ₜ B := {
    toFun := f
    invFun := SemidirectProduct.inl
    left_inv := fun s ↦ by
      apply SemidirectProduct.ext
      · rfl
      · exact Subsingleton.elim _ _
    right_inv := fun _ ↦ rfl
    continuous_toFun := by
      change Continuous (fun s : SemidirectProduct B PUnit.{u + 1} 1 ↦ s.left)
      have hc : Continuous (fun s : SemidirectProduct B PUnit.{u + 1} 1 ↦
          (s.left, s.right)) := continuous_induced_dom
      exact continuous_fst.comp hc
    continuous_invFun := by
      rw [continuous_induced_rng]
      exact continuous_id.prodMk continuous_const }
  have htop : IsTopologicalGroup (SemidirectProduct B PUnit.{u + 1} 1) :=
    e.isInducing.topologicalGroup f
  have hlc : LocallyCompactSpace (SemidirectProduct B PUnit.{u + 1} 1) :=
    e.isOpenEmbedding.locallyCompactSpace
  have ht2 : T2Space (SemidirectProduct B PUnit.{u + 1} 1) := e.isEmbedding.t2Space
  have hS : IsMooreGroup (SemidirectProduct B PUnit.{u + 1} 1) :=
    mooreFiniteAbelianSemidirectProduct_source B PUnit.{u + 1} φ
    inferInstance inferInstance inferInstance inferInstance inferInstance htop hlc ht2
  exact isMooreGroup_of_continuous_surjective f e.continuous hs hS

end Papers.PedersenFellMooreRanks
