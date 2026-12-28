module
public import Papers.PedersenFellMooreRanks.Helpers.GroupRanks
public import Papers.PedersenFellMooreRanks.Helpers.FiniteIndexMoore
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Algebra.Group.Action.End

/-!
# Topological semidirect products and their characters
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open Set
-- @env: S4
variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]

/-- For [an abelian topological group B](hyp:B) and [a finite discrete group F](hyp:F),
a [continuous action of F on B by automorphisms](goal) is a group homomorphism from F
to the automorphisms of B whose value at every element of F is continuous. -/
def ContinuousFiniteAction := {φ : F →* MulAut B // ∀ f, Continuous (φ f)}

variable (φ : ContinuousFiniteAction B F)

/-- For [an abelian group B](hyp:B), [a finite group F](hyp:F), and
[a continuous action of F on B by automorphisms](hyp:φ), the [semidirect product group](goal)
has pairs from B and F as elements, with multiplication twisted by the action. -/
def SemidirectGroup := SemidirectProduct B F φ.1 -- @realizes G(concrete semidirect group)
/-- For [an abelian group B](hyp:B), [a finite group F](hyp:F), and
[a continuous action of F on B](hyp:φ), the [group structure on their semidirect product](goal)
is the usual multiplication twisted by that action. -/
instance semidirectGroupGroup : Group (SemidirectGroup B F φ) :=
  inferInstanceAs (Group (SemidirectProduct B F φ.1))
/-- For [an abelian topological group B](hyp:B), [a finite discrete group F](hyp:F), and
[a continuous action of F on B](hyp:φ), the [topology on their semidirect product](goal)
is induced by its identification with the product of B and F. -/
instance semidirectGroupTopology : TopologicalSpace (SemidirectGroup B F φ) :=
  TopologicalSpace.induced (fun g : SemidirectGroup B F φ ↦ (g.left, g.right)) inferInstance

/-- [Multiplication and inversion in the semidirect product are continuous](goal). -/
lemma semidirectGroup_topological : IsTopologicalGroup (SemidirectGroup B F φ) := by
  let S := SemidirectGroup B F φ
  have hcoords : Continuous (fun x : S ↦ (x.left, x.right)) := continuous_induced_dom
  have hleft : Continuous (fun x : S ↦ x.left) := continuous_fst.comp hcoords
  have hright : Continuous (fun x : S ↦ x.right) := continuous_snd.comp hcoords
  have hact : Continuous (fun p : F × B ↦ (φ.1 p.1) p.2) := by
    apply continuous_prod_of_discrete_left.mpr
    intro f
    exact φ.2 f
  have hmulCoords : Continuous (fun p : S × S ↦ ((p.1 * p.2).left, (p.1 * p.2).right)) := by
    have hact' : Continuous (fun p : S × S ↦ (φ.1 p.1.right) p.2.left) :=
      hact.comp (Continuous.prodMk (hright.comp continuous_fst) (hleft.comp continuous_snd))
    have hleftmul : Continuous (fun p : S × S ↦ p.1.left * (φ.1 p.1.right) p.2.left) :=
      continuous_mul.comp (Continuous.prodMk (hleft.comp continuous_fst) hact')
    have hrightmul : Continuous (fun p : S × S ↦ p.1.right * p.2.right) :=
      continuous_mul.comp (Continuous.prodMk (hright.comp continuous_fst)
        (hright.comp continuous_snd))
    change Continuous (fun p : S × S ↦
      (p.1.left * (φ.1 p.1.right) p.2.left, p.1.right * p.2.right))
    exact Continuous.prodMk hleftmul hrightmul
  have hmul : Continuous (fun p : S × S ↦ p.1 * p.2) := by
    rw [continuous_induced_rng
      (f := fun x : S ↦ (x.left, x.right))
      (g := fun p : S × S ↦ p.1 * p.2)]
    exact hmulCoords
  have hinvF : Continuous (fun f : F ↦ f⁻¹) := continuous_of_discreteTopology
  have hinvCoords : Continuous (fun x : S ↦ (x⁻¹.left, x⁻¹.right)) := by
    change Continuous (fun x : S ↦ ((φ.1 (x.right⁻¹)) (x.left⁻¹), x.right⁻¹))
    exact Continuous.prodMk
      (hact.comp (Continuous.prodMk (hinvF.comp hright) (continuous_inv.comp hleft)))
      (hinvF.comp hright)
  have hinv : Continuous (fun x : S ↦ x⁻¹) := by
    rw [continuous_induced_rng
      (f := fun x : S ↦ (x.left, x.right))
      (g := fun x : S ↦ x⁻¹)]
    exact hinvCoords
  change IsTopologicalGroup S
  letI : ContinuousMul S := ContinuousMul.mk hmul
  letI : ContinuousInv S := ContinuousInv.mk hinv
  exact IsTopologicalGroup.mk
/-- For [an abelian topological group B](hyp:B), [a finite discrete group F](hyp:F), and
[a continuous action of F on B](hyp:φ), the [semidirect product is a topological group](goal)
with its product topology. -/
instance semidirectGroupIsTopological : IsTopologicalGroup (SemidirectGroup B F φ) :=
  semidirectGroup_topological B F φ
/-- [The semidirect product is locally compact](goal). -/
lemma semidirectGroup_locallyCompact : LocallyCompactSpace (SemidirectGroup B F φ) := by
  let f := fun g : SemidirectGroup B F φ ↦ (g.left, g.right)
  have hsurj : Function.Surjective f := by
    intro p
    exact ⟨SemidirectProduct.equivProd.symm p, by simp [f]⟩
  exact Topology.IsInducing.locallyCompactSpace (Topology.IsInducing.induced f)
    (by
      rw [Set.range_eq_univ.mpr hsurj]
      exact IsClosed.isLocallyClosed isClosed_univ)
/-- For [a locally compact abelian group B](hyp:B), [a finite discrete group F](hyp:F), and
[a continuous action of F on B](hyp:φ), the [semidirect product has a locally compact topology](goal). -/
instance semidirectGroupLocallyCompact : LocallyCompactSpace (SemidirectGroup B F φ) :=
  semidirectGroup_locallyCompact B F φ
/-- [Any two distinct points of the semidirect product have disjoint open neighborhoods](goal). -/
lemma semidirectGroup_hausdorff : T2Space (SemidirectGroup B F φ) := by
  exact T2Space.of_injective_continuous
    SemidirectProduct.equivProd.injective continuous_induced_dom
/-- For [a Hausdorff abelian group B](hyp:B), [a finite discrete group F](hyp:F), and
[a continuous action of F on B](hyp:φ), the [semidirect product has a Hausdorff topology](goal). -/
instance semidirectGroupHausdorff : T2Space (SemidirectGroup B F φ) :=
  semidirectGroup_hausdorff B F φ
/-- [The topology of the semidirect product has a countable base of open sets](goal). -/
lemma semidirectGroup_secondCountable : SecondCountableTopology (SemidirectGroup B F φ) := by
  exact TopologicalSpace.secondCountableTopology_induced
    (α := SemidirectGroup B F φ) (β := B × F)
    (fun g : SemidirectGroup B F φ ↦ (g.left, g.right))
/-- For [a second countable abelian group B](hyp:B), [a finite discrete group F](hyp:F), and
[a continuous action of F on B](hyp:φ), the [semidirect product has a second countable topology](goal). -/
instance semidirectGroupSecondCountable : SecondCountableTopology (SemidirectGroup B F φ) :=
  semidirectGroup_secondCountable B F φ

/-- For [an abelian topological group B](hyp:B), [a finite discrete group F](hyp:F), and
[a continuous action of F on B](hyp:_φ), the [character space of the abelian factor](goal)
consists of the continuous homomorphisms from B to the unit circle. -/
def SemidirectCharacters (_φ : ContinuousFiniteAction B F) := PontryaginDual B -- @realizes X(scope)
/-- For [an abelian topological group B](hyp:B), [a finite discrete group F](hyp:F), and
[a continuous action of F on B](hyp:φ), the [topology on the character space](goal)
is the compact-open topology of the Pontryagin dual of B. -/
instance semidirectCharactersTopology : TopologicalSpace (SemidirectCharacters B F φ) :=
  inferInstanceAs (TopologicalSpace (PontryaginDual B))
/-- For [an abelian topological group B](hyp:B), [a finite discrete group F](hyp:F), and
[a continuous action of F on B](hyp:φ), [evaluation of characters as functions](goal)
assigns to each character its unit-circle-valued function on B. -/
noncomputable instance semidirectCharactersCoeFun : CoeFun (SemidirectCharacters B F φ) (fun _
  ↦ B → Circle) :=
  ⟨fun x b ↦ (show PontryaginDual B from x) b⟩ -- @realizes \chi_x(continuous unitary character)

/-- [There exists an action of F by automorphisms of the character group of B such that
the character obtained by acting with f evaluates at b as the original character
evaluates at the image of b under the inverse of f](goal). -/
lemma dualAction_exists : ∃ a : F →* MulAut (PontryaginDual B),
    ∀ f x b, (a f x) b = x (φ.1 f⁻¹ b) := by
  let ρ (f : F) : B →ₜ* B :=
    { toFun := φ.1 f
      map_one' := map_one (φ.1 f)
      map_mul' := map_mul (φ.1 f)
      continuous_toFun := φ.2 f }
  let d (f : F) : PontryaginDual B →* PontryaginDual B :=
    (PontryaginDual.map (ρ (f⁻¹))).toMonoidHom
  have hd_bij (f : F) : Function.Bijective (d f) := by
    constructor
    · intro x y hxy
      ext b
      have h := congrArg (fun χ : PontryaginDual B ↦ χ ((φ.1 f) b)) hxy
      simp [d, ρ, PontryaginDual.map_apply, map_inv] at h
      change x (MulEquiv.symm (φ.1 f) ((φ.1 f) b)) =
        y (MulEquiv.symm (φ.1 f) ((φ.1 f) b)) at h
      rw [MulEquiv.symm_apply_apply] at h
      exact congrArg (fun z : Circle ↦ (z : ℂ)) h
    · intro x
      refine ⟨d (f⁻¹) x, ?_⟩
      ext b
      simp [d, PontryaginDual.map_apply, inv_inv]
      have hb : ρ f (ρ (f⁻¹) b) = b := by
        change (φ.1 f) ((φ.1 f⁻¹) b) = b
        rw [map_inv]
        exact MulEquiv.apply_symm_apply (φ.1 f) b
      rw [hb]
  let a : F →* MulAut (PontryaginDual B) := {
    toFun := fun f => MulEquiv.ofBijective (d f) (hd_bij f)
    map_one' := by
      have hinvone : MulEquiv.symm (1 : MulAut B) = 1 := by
        change (1 : MulAut B)⁻¹ = 1
        exact inv_one
      apply MulEquiv.ext
      intro x
      change d 1 x = x
      ext b
      simp [d, ρ, map_one, map_inv, hinvone]
      rfl
    map_mul' := by
      intro f g
      apply MulEquiv.ext
      intro x
      change d (f * g) x = d f (d g x)
      ext b
      simp [d, PontryaginDual.map_apply, mul_inv_rev]
      have hmul : ρ (g⁻¹ * f⁻¹) b = ρ g⁻¹ (ρ f⁻¹ b) := by
        change (φ.1 (g⁻¹ * f⁻¹)) b = (φ.1 g⁻¹) ((φ.1 f⁻¹) b)
        rw [map_mul]
        rfl
      rw [hmul]
  }
  refine ⟨a, ?_⟩
  intro f x b
  rfl
/-- For [an abelian topological group B](hyp:B), [a finite discrete group F](hyp:F), and
[a continuous action of F on B](hyp:φ), the [dual action on characters](goal)
acts by precomposing each character with the automorphism associated to the inverse group element. -/
noncomputable def dualAction : F →* MulAut (PontryaginDual B) :=
  Classical.choose (dualAction_exists B F φ)
/-- For [an abelian topological group B](hyp:B), [a finite discrete group F](hyp:F), and
[a continuous action of F on B](hyp:φ), the [action of F on the character space](goal)
is induced by precomposition with inverse automorphisms of B. -/
noncomputable instance semidirectCharactersAction : MulAction F (SemidirectCharacters B F φ) :=
  MulAction.compHom (PontryaginDual B) (dualAction B F φ)

-- @node: def:semidirect-product
/-- For [an abelian topological group B](hyp:B), [a finite discrete group F](hyp:F), and
[a continuous action of F on B](hyp:φ), the [semidirect product and dual-action data](goal)
are the pair consisting of the semidirect product group and the induced action on characters of B. -/
noncomputable def semidirectDualData := (SemidirectGroup B F φ, dualAction B F φ)

-- @node: def:stabilizer
/-- For [an abelian topological group B](hyp:B), [a finite discrete group F](hyp:F),
[a continuous action of F on B](hyp:φ), and [a character x of B](hyp:x),
the [stabilizer of x](goal) is the subgroup of F whose elements leave x unchanged under the dual action. -/
noncomputable def semidirectStabilizer (x : SemidirectCharacters B F φ) : Subgroup F :=
  MulAction.stabilizer F x -- @realizes H_x(full stabilizer, with equality to F allowed)

-- @node: def:definition-10
/-- For [an abelian topological group B](hyp:B), [a finite discrete group F](hyp:F),
[a continuous action of F on B](hyp:φ), [an irreducible unitary representation π of their
semidirect product](hyp:π), and [a character x of B](hyp:x), [π lies over x](goal)
means there is a vector in its representation space that [is nonzero](step:1) and
[is multiplied by x evaluated at b whenever the element b of B acts](step:2). -/
def liesOver (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    (x : SemidirectCharacters B F φ) : Prop :=
  ∃ ξ : π.1.H, ξ ≠ 0 ∧ ∀ b : B,
    π.1.op (SemidirectProduct.inl b) ξ = (x b : ℂ) • ξ

/-- For [an abelian topological group B](hyp:B), [a finite discrete group F](hyp:F),
[a continuous action of F on B](hyp:φ), [an equivalence class q of irreducible unitary
representations of their semidirect product](hyp:q), and [a character x of B](hyp:x),
[q lies over x](goal) means that a chosen representative has a nonzero vector on which
every element b of B acts by multiplication by x evaluated at b. -/
def classLiesOver (q : UnitaryDual (SemidirectGroup B F φ))
    (x : SemidirectCharacters B F φ) : Prop := liesOver B F φ (Quotient.out q) x

namespace Assumptions
-- @node: helper:legacy-pin-18
/-- For [an abelian topological group B](hyp:B), [a finite topological group F](hyp:F), and
[an action of F on B by continuous automorphisms](hyp:φ), the [action and topology convention](goal)
requires that [F is discrete](step:1), [each automorphism in the action is continuous](step:2),
and [the topology of the semidirect product is induced by its coordinates in B and F](step:3). -/
def pin_18 : Prop := DiscreteTopology F ∧ (∀ f, Continuous (φ.1 f)) ∧
  (inferInstance : TopologicalSpace (SemidirectGroup B F φ)) =
    TopologicalSpace.induced (fun g : SemidirectGroup B F φ ↦ (g.left, g.right)) inferInstance
-- @node: helper:legacy-pin-19
/-- For [an abelian topological group B](hyp:B), [a finite discrete group F](hyp:F), and
[a continuous action of F on B](hyp:φ), the [full stabilizer convention](goal) says that,
for every character x and element f of F, f belongs to the stabilizer of x exactly when f fixes x. -/
def pin_19 : Prop := ∀ (x : SemidirectCharacters B F φ) (f : F),
  f ∈ semidirectStabilizer B F φ x ↔ f • x = x

/-- For [an abelian topological group B](hyp:B), [a finite topological group F](hyp:F), and
[an action of F on B by continuous automorphisms](hyp:φ), the [canonical action and topology
convention](goal) requires discreteness of F, continuity of each acting automorphism,
and the product topology on the semidirect product. -/
-- @node: ass:pin-33
def pin_33 : Prop := pin_18 B F φ

/-- For [an abelian topological group B](hyp:B), [a finite discrete group F](hyp:F), and
[a continuous action of F on B](hyp:φ), the [canonical full stabilizer convention](goal)
identifies membership in a character's stabilizer with fixing that character,
allowing the stabilizer to equal all of F. -/
-- @node: ass:pin-34
def pin_34 : Prop := pin_19 B F φ
end Assumptions

/-!
An abelian group has only one-dimensional irreducible unitary representations, by Schur's lemma,
and a group with a finite-index Moore subgroup is a Moore group, by
`isMooreGroup_of_finiteIndex` (one half of Proposition 2.1 of C. C. Moore, 1972, printed
pp. 403–404). Hence every irreducible unitary representation of the semidirect product is
finite-dimensional.
The paper cites Proposition 2.1 at node `lem:moore-type-i`. The statement is used at
`prop:proposition-5` and `prop:proposition-6`.
-/
/-- If [B is a topological group](hyp:hBtop), [B is locally compact](hyp:hBLC),
[B is Hausdorff](hyp:hBT2), [F is discrete](hyp:hFdisc), [F is finite](hyp:hFfin),
[the semidirect product is a topological group](hyp:hGtop), [it is locally compact](hyp:hGLC),
and [it is Hausdorff](hyp:hGT2), then [every irreducible unitary representation of the
semidirect product is finite dimensional](goal). -/
theorem mooreFiniteAbelianSemidirectProduct_source
    (hBtop : IsTopologicalGroup B) (hBLC : LocallyCompactSpace B) (hBT2 : T2Space B)
    (hFdisc : DiscreteTopology F) (hFfin : Finite F)
    (hGtop : IsTopologicalGroup (SemidirectGroup B F φ))
    (hGLC : LocallyCompactSpace (SemidirectGroup B F φ))
    (hGT2 : T2Space (SemidirectGroup B F φ)) :
    IsMooreGroup (SemidirectGroup B F φ) := by
  let p : SemidirectGroup B F φ →* F := SemidirectProduct.rightHom
  have h1 : p.ker.FiniteIndex := Subgroup.finiteIndex_ker p
  refine isMooreGroup_of_finiteIndex _ p.ker h1 (isMooreGroup_of_commute _ ?_)
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  have hx' : x.right = 1 := hx
  have hy' : y.right = 1 := hy
  refine Subtype.ext (SemidirectProduct.ext ?_ ?_)
  · change x.left * φ.1 x.right y.left = y.left * φ.1 y.right x.left
    rw [hx', hy', map_one, MulAut.one_apply, MulAut.one_apply, mul_comm]
  · change x.right * y.right = y.right * x.right
    rw [hx', hy']

/-- [Every irreducible unitary representation of the semidirect product is finite dimensional](goal). -/
lemma semidirectGroup_moore : IsMooreGroup (SemidirectGroup B F φ) := by
  exact mooreFiniteAbelianSemidirectProduct_source B F φ
    inferInstance inferInstance inferInstance inferInstance inferInstance
    (semidirectGroup_topological B F φ)
    (semidirectGroup_locallyCompact B F φ)
    (semidirectGroup_hausdorff B F φ)


end Papers.PedersenFellMooreRanks
