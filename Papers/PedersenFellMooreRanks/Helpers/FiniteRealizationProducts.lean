module
public import Papers.PedersenFellMooreRanks.Basic
public import Papers.PedersenFellMooreRanks.Helpers.SecondFamily
public import Papers.PedersenFellMooreRanks.Helpers.SemidirectOrbitTopology
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Finite products of the actual realization factors
These are continuous group isomorphisms to dependent products indexed by `Fin n`.
The family coordinate changes include the extra complex coordinate explicitly.
-/

@[expose] public section
noncomputable section
namespace Papers.PedersenFellMooreRanks

/-- Given [a topological group isomorphism from G to A](hyp:e) and
[one from H to B](hyp:f), the [product isomorphism](goal) applies these maps to the
two coordinates of the direct product. -/
noncomputable def realizationProductCongr {G H A B : Type}
    [Group G] [Group H] [Group A] [Group B]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace A] [TopologicalSpace B]
    (e : G ≃ₜ* A) (f : H ≃ₜ* B) : G × H ≃ₜ* A × B where
  toEquiv := (e.toHomeomorph.prodCongr f.toHomeomorph).toEquiv
  map_mul' _ _ := Prod.ext (map_mul e _ _) (map_mul f _ _)
  continuous_toFun := e.continuous.prodMap f.continuous
  continuous_invFun := e.symm.continuous.prodMap f.symm.continuous

/-- For [a family of topological groups indexed by the disjoint union of S and T](hyp:A),
the [splitting isomorphism](goal) identifies its product with the pair of products over
S and over T. -/
noncomputable def realizationPiSumEquiv {S T : Type} (A : S ⊕ T → Type)
    [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)] :
    ((i : S ⊕ T) → A i) ≃ₜ* ((i : S) → A (.inl i)) × ((i : T) → A (.inr i)) where
  toEquiv := (Homeomorph.sumPiEquivProdPi S T A).toEquiv
  map_mul' _ _ := rfl
  continuous_toFun := (Homeomorph.sumPiEquivProdPi S T A).continuous
  continuous_invFun := (Homeomorph.sumPiEquivProdPi S T A).symm.continuous

/-- For [a family of topological groups indexed by T](hyp:A) and
[a bijection from S to T](hyp:e), the [reindexing isomorphism](goal) identifies the
product over T with the same product indexed by S through that bijection. -/
noncomputable def realizationPiReindex {S T : Type} (A : T → Type)
    [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)] (e : S ≃ T) :
    ((i : T) → A i) ≃ₜ* ((i : S) → A (e i)) where
  toEquiv := (Homeomorph.piCongrLeft (Y := A) e).symm.toEquiv
  map_mul' _ _ := rfl
  continuous_toFun := (Homeomorph.piCongrLeft (Y := A) e).symm.continuous
  continuous_invFun := (Homeomorph.piCongrLeft (Y := A) e).continuous

/-- If [G is a realization factor](hyp:hG), then
[G is isomorphic as a topological group to a finite product of realization factors](goal). -/
lemma isFiniteRealizationProduct_of_factor (G : Type) [Group G] [TopologicalSpace G]
    (hG : IsRealizationFactor G) : IsFiniteRealizationProduct G := by
  let A : Fin 1 → Type := fun _ ↦ G
  refine ⟨1, A, (fun _ ↦ inferInstance), (fun _ ↦ inferInstance), (fun _ ↦ hG), ?_⟩
  refine ⟨{
    toFun := fun g _ ↦ g
    invFun := fun f ↦ f 0
    left_inv := fun _ ↦ rfl
    right_inv := ?_
    map_mul' := fun _ _ ↦ rfl
    continuous_toFun := continuous_pi fun _ ↦ continuous_id
    continuous_invFun := continuous_apply 0 }⟩
  intro f
  funext i
  exact congrArg f (Subsingleton.elim _ _)

/-- Given a topological group isomorphism from G to H, if
[H is a finite product of realization factors up to topological group isomorphism](hyp:hH),
then [G is also such a finite product](goal). -/
lemma IsFiniteRealizationProduct.of_equiv {G H : Type} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    (e : G ≃ₜ* H) (hH : IsFiniteRealizationProduct H) : IsFiniteRealizationProduct G := by
  rcases hH with ⟨n, A, g, t, hf, ⟨f⟩⟩
  exact ⟨n, A, g, t, hf, ⟨e.trans f⟩⟩

/-- If [G is a finite product of realization factors up to topological group
isomorphism](hyp:hG) and [H has the same property](hyp:hH), then
[the direct product of G and H has this property](goal). -/
lemma IsFiniteRealizationProduct.prod {G H : Type} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    (hG : IsFiniteRealizationProduct G) (hH : IsFiniteRealizationProduct H) :
    IsFiniteRealizationProduct (G × H) := by
  rcases hG with ⟨n, A, gA, tA, hA, ⟨eG⟩⟩
  rcases hH with ⟨m, B, gB, tB, hB, ⟨eH⟩⟩
  let := gA
  let := tA
  let := gB
  let := tB
  let C : Fin n ⊕ Fin m → Type := Sum.elim A B
  let gC : ∀ i, Group (C i) := fun i ↦ match i with
    | .inl i => gA i
    | .inr i => gB i
  let tC : ∀ i, TopologicalSpace (C i) := fun i ↦ match i with
    | .inl i => tA i
    | .inr i => tB i
  let := gC
  let := tC
  have hC : ∀ i, IsRealizationFactor (C i) := by
    rintro (i | i)
    · exact hA i
    · exact hB i
  let ι : Fin (n + m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm
  let D : Fin (n + m) → Type := fun i ↦ C (ι i)
  let gD : ∀ i, Group (D i) := fun i ↦ gC (ι i)
  let tD : ∀ i, TopologicalSpace (D i) := fun i ↦ tC (ι i)
  let := gD
  let := tD
  refine ⟨n + m, D, gD, tD, (fun i ↦ hC (ι i)), ?_⟩
  exact ⟨(realizationProductCongr eG eH).trans
    ((realizationPiSumEquiv C).symm.trans (realizationPiReindex C ι))⟩

/-- Every finite discrete group [is isomorphic as a topological group to a finite product
of realization factors](goal). -/
lemma isFiniteRealizationProduct_finite (G : Type) [Group G] [TopologicalSpace G]
    [Finite G] [DiscreteTopology G] : IsFiniteRealizationProduct G :=
  isFiniteRealizationProduct_of_factor G (Or.inl ⟨inferInstance, inferInstance⟩)

/-- [The special unitary group in dimension two is isomorphic as a topological group to
a finite product of realization factors](goal). -/
lemma specialUnitaryTwo_isFiniteRealizationProduct :
    IsFiniteRealizationProduct SpecialUnitaryTwo :=
  isFiniteRealizationProduct_of_factor _ (Or.inr (Or.inl ⟨ContinuousMulEquiv.refl _⟩))

/-- [The infinite dihedral group is isomorphic as a topological group to a finite product
of realization factors](goal). -/
lemma infiniteDihedral_isFiniteRealizationProduct :
    IsFiniteRealizationProduct infiniteDihedralGroup :=
  isFiniteRealizationProduct_of_factor _
    (Or.inr (Or.inr (Or.inl ⟨ContinuousMulEquiv.refl _⟩)))

-- keep: Preserve the verified public infiniteDihedralPower_isFiniteRealizationProduct interface in FiniteRealizationProducts from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- For any natural number n, [the direct product of n copies of the infinite dihedral
group is isomorphic as a topological group to a finite product of realization factors](goal). -/
lemma infiniteDihedralPower_isFiniteRealizationProduct (n : ℕ) :
    IsFiniteRealizationProduct (Fin n → infiniteDihedralGroup) := by
  exact ⟨n, (fun _ ↦ infiniteDihedralGroup), (fun _ ↦ inferInstance),
    (fun _ ↦ inferInstance), (fun _ ↦ Or.inr (Or.inr (Or.inl ⟨ContinuousMulEquiv.refl _⟩))),
    ⟨ContinuousMulEquiv.refl _⟩⟩

/-- If [k is at least one](hyp:hk), then [the finite group Γ indexed by k is isomorphic
as a topological group to a finite product of realization factors](goal). -/
lemma gammaGroup_isFiniteRealizationProduct (k : ℕ) (hk : 1 ≤ k) :
    IsFiniteRealizationProduct (gammaGroup k hk) :=
  isFiniteRealizationProduct_finite _



/-- Given [a continuous action of F on the commutative group B](hyp:φ) and
[a topological group isomorphism from B to C](hyp:e), the
[transported action on C](goal) first [conjugates each action map by the isomorphism](step:1)
and then [equips the resulting action with continuity](step:2). -/
noncomputable def realizationSemidirectConjugateAction
    {B C F : Type} [CommGroup B] [CommGroup C] [Group F]
    [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace F]
    (φ : ContinuousFiniteAction B F) (e : B ≃ₜ* C) : ContinuousFiniteAction C F := by
  let ψ : F →* MulAut C := {
    toFun := fun f ↦ e.symm.toMulEquiv.trans ((φ.1 f).trans e.toMulEquiv)
    map_one' := by
      apply MulEquiv.ext
      intro c
      change e (φ.1 1 (e.symm c)) = c
      rw [map_one]
      exact e.apply_symm_apply c
    map_mul' := by
      intro f g
      apply MulEquiv.ext
      intro c
      change e (φ.1 (f * g) (e.symm c)) =
        e (φ.1 f (e.symm (e (φ.1 g (e.symm c)))))
      rw [map_mul, e.symm_apply_apply, MulAut.mul_apply] }
  exact ⟨ψ, fun f ↦ e.continuous.comp ((φ.2 f).comp e.symm.continuous)⟩

/-- Given [a continuous action of F on B](hyp:φ) and
[a topological group isomorphism from B to C](hyp:e), the
[induced isomorphism of semidirect products](goal) uses
[the transported action on C](step:1), [the coordinate map that changes B to C and fixes
F](step:2), and [that map as a continuous group isomorphism](step:3). -/
noncomputable def realizationSemidirectConjugateEquiv
    {B C F : Type} [CommGroup B] [CommGroup C] [Group F]
    [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace F]
    (φ : ContinuousFiniteAction B F) (e : B ≃ₜ* C) :
    SemidirectGroup B F φ ≃ₜ*
      SemidirectGroup C F (realizationSemidirectConjugateAction φ e) := by
  let ψ := realizationSemidirectConjugateAction φ e
  let T := (semidirectHomeomorphProd B F φ).trans
    ((e.toHomeomorph.prodCongr (Homeomorph.refl F)).trans
      (semidirectHomeomorphProd C F ψ).symm)
  refine {
    toEquiv := T.toEquiv
    continuous_toFun := T.continuous
    continuous_invFun := T.symm.continuous
    map_mul' := ?_ }
  intro g j
  apply SemidirectProduct.ext
  · change e (g.left * φ.1 g.right j.left) = e g.left * ψ.1 g.right (e j.left)
    rw [map_mul]
    change e g.left * e (φ.1 g.right j.left) =
      e g.left * e (φ.1 g.right (e.symm (e j.left)))
    rw [e.symm_apply_apply]
  · rfl

/-- For [a natural number k](hyp:k), the [complex coordinate isomorphism](goal)
identifies a k-dimensional complex additive group together with one extra complex
coordinate with a complex additive group of dimension k plus one, placing the extra
coordinate first. -/
noncomputable def realizationComplexExtraEquiv (k : ℕ) :
    Multiplicative ((Fin k → ℂ) × ℂ) ≃ₜ* Multiplicative (Fin (k + 1) → ℂ) where
  toFun z := Multiplicative.ofAdd (Fin.cons z.toAdd.2 z.toAdd.1)
  invFun z := Multiplicative.ofAdd (Fin.tail z.toAdd, z.toAdd 0)
  left_inv z := by
    apply Multiplicative.toAdd.injective
    rfl
  right_inv z := by
    apply Multiplicative.toAdd.injective
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  map_mul' z t := by
    apply Multiplicative.toAdd.injective
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  continuous_toFun := by
    change Continuous (fun z : Multiplicative ((Fin k → ℂ) × ℂ) ↦
      (Fin.cons z.toAdd.2 z.toAdd.1 : Fin (k + 1) → ℂ))
    apply continuous_pi
    intro i
    exact Fin.cases continuous_snd (fun j ↦ (continuous_apply j).comp continuous_fst) i
  continuous_invFun := by
    change Continuous (fun z : Multiplicative (Fin (k + 1) → ℂ) ↦ (Fin.tail z.toAdd, z.toAdd 0))
    exact (continuous_pi fun i ↦ continuous_apply i.succ).prodMk (continuous_apply 0)

/-- Given a continuous action of a finite discrete group F on a commutative group B
and a topological group isomorphism from B to a d-dimensional complex additive group,
[the resulting semidirect product is a realization factor](goal). -/
lemma isRealizationFactor_semidirect_of_complex_equiv
    {B F : Type} [CommGroup B] [Group F]
    [TopologicalSpace B] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    (φ : ContinuousFiniteAction B F) (d : ℕ)
    (e : B ≃ₜ* Multiplicative (Fin d → ℂ)) :
    IsRealizationFactor (SemidirectGroup B F φ) :=
  Or.inr (Or.inr (Or.inr ⟨d, F, inferInstance, inferInstance, inferInstance, inferInstance,
    realizationSemidirectConjugateAction φ e, ⟨realizationSemidirectConjugateEquiv φ e⟩⟩))

/-- If [m is positive and less than k](hyp:h), [p is prime](hyp:hp),
[p is congruent to one modulo k](hyp:hpk), and [the unit r modulo p has order k](hyp:hr),
then [the corresponding first-family group is isomorphic as a topological group to
a finite product of realization factors](goal). -/
lemma firstFamily_isFiniteRealizationProduct
    (m k : ℕ) (h : Assumptions.first_family_parameters m k)
    (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
    (r : (ZMod p)ˣ) (hr : orderOf r = k) :
    IsFiniteRealizationProduct (firstFamilyGroup m k h p hp hpk r hr) :=
  isFiniteRealizationProduct_of_factor _
    (isRealizationFactor_semidirect_of_complex_equiv
      (firstFamilyGroupAction m k h p hp hpk r hr) k (ContinuousMulEquiv.refl _))

/-- If [m is positive](hyp:h), [k is prime](hyp:hk), [m is less than k](hyp:hmk),
[p is prime](hyp:hp), [p is congruent to one modulo k](hyp:hpk), and
[the unit r modulo p has order k](hyp:hr), then [the corresponding second-family group
is isomorphic as a topological group to a finite product of realization factors](goal). -/
lemma secondFamily_isFiniteRealizationProduct
    (m : ℕ) (h : Assumptions.second_family_parameter m)
    (k : ℕ) (hk : k.Prime) (hmk : m < k)
    (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
    (r : (ZMod p)ˣ) (hr : orderOf r = k) :
    IsFiniteRealizationProduct (secondFamilyGroup m h k hk hmk p hp hpk r hr) :=
  isFiniteRealizationProduct_of_factor _
    (isRealizationFactor_semidirect_of_complex_equiv
      (secondFamilyGroupAction m h k hk hmk p hp hpk r hr) (k + 1) (realizationComplexExtraEquiv k))

end Papers.PedersenFellMooreRanks

