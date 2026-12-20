module
public import Papers.PedersenFellMooreRanks.Helpers.AbelianMooreBackground
public import Papers.PedersenFellMooreRanks.Helpers.AbelianGroupFourier
public import Papers.PedersenFellMooreRanks.Helpers.UnitarySchur
public import Papers.PedersenFellMooreRanks.Helpers.CommonEigencharacters
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.UrysohnsLemma

/-! # The complete Abelian unitary dual as the Pontryagin character space

The representation carrier is a line in the same universe as the group. The
Fourier convention evaluates the integrated character at the inverse character.
-/
@[expose] public section
noncomputable section
universe u
namespace Papers.PedersenFellMooreRanks.AbelianUnitaryDual
open Set
open scoped InnerProductSpace Topology ZeroAtInfty
variable (B : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B]

/-- For a locally compact Hausdorff abelian group and [an irreducible unitary
representation](hyp:π), [there is exactly one continuous circle-valued character such that
every group element acts on every vector by multiplication by its character value](goal). -/
lemma irrep_exists_unique_character (π : GroupIrreducibleRepresentation B) :
    ∃! χ : PontryaginDual B, ∀ b v, π.1.op b v = (χ b : ℂ) • v := by
  let : FiniteDimensional ℂ π.1.H := locallyCompactAbelian_isMoore B π
  let : Nontrivial π.1.H := π.2.1
  obtain ⟨χ, v, hv, hχ⟩ := abelianUnitary_exists_eigencharacter π.1
  have hd : Module.finrank ℂ π.1.H = 1 := abelian_irreducible_finrank_eq_one π
  have hχall : ∀ b w, π.1.op b w = (χ b : ℂ) • w := by
    intro b w
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hd w
    rw [map_smul, hχ b, smul_comm]
  refine ⟨χ, hχall, ?_⟩
  intro ψ hψ
  ext b
  have he := (hψ b v).symm.trans (hχall b v)
  exact smul_left_injective ℂ hv he

/-- For [a locally compact Hausdorff abelian group](hyp:B) and [an irreducible unitary
representation](hyp:π), [the associated character](goal) is the unique continuous
circle-valued character whose values give the scalar action of the representation. -/
def irrepCharacter (π : GroupIrreducibleRepresentation B) : PontryaginDual B :=
  Classical.choose (irrep_exists_unique_character B π)

/-- For [an irreducible unitary representation](hyp:π) of a locally compact Hausdorff
abelian group, [a group element](hyp:b), and [a vector in the representation
space](hyp:v), [the element acts on the vector by multiplication by the associated
character's value at that element](goal). -/
lemma irrepCharacter_spec (π : GroupIrreducibleRepresentation B) (b : B) (v : π.1.H) :
    π.1.op b v = (irrepCharacter B π b : ℂ) • v :=
  (Classical.choose_spec (irrep_exists_unique_character B π)).1 b v

/-- For [two irreducible unitary representations](hyp:π,σ) of a locally compact Hausdorff
abelian group, if [the representations are unitarily equivalent](hyp:h),
[their associated characters are equal](goal). -/
lemma irrepCharacter_eq_of_equivalent (π σ : GroupIrreducibleRepresentation B)
    (h : GroupRepresentationUnitaryEquivalent B π.1 σ.1) :
    irrepCharacter B π = irrepCharacter B σ := by
  let : Nontrivial π.1.H := π.2.1
  obtain ⟨U, hU⟩ := h
  obtain ⟨v, hv⟩ := exists_ne (0 : π.1.H)
  have hUv : U v ≠ 0 := fun he ↦ hv (U.injective (he.trans (map_zero U).symm))
  ext b
  have he := hU b v
  rw [irrepCharacter_spec, map_smul, irrepCharacter_spec] at he
  exact smul_left_injective ℂ hUv he

/-- For [a locally compact Hausdorff abelian group](hyp:B), [the map from its unitary dual
to its character space](goal) assigns to each unitary equivalence class of irreducible
representations the character describing its scalar action. -/
def toCharacter : UnitaryDual B → PontryaginDual B :=
  Quotient.lift (irrepCharacter B) (fun π σ h ↦ irrepCharacter_eq_of_equivalent B π σ h)

/-- For [an irreducible unitary representation](hyp:π) of a locally compact Hausdorff
abelian group, [the character assigned to its unitary equivalence class is the
character associated with the representation itself](goal). -/
@[simp] lemma toCharacter_mk (π : GroupIrreducibleRepresentation B) :
    toCharacter B (Quotient.mk _ π) = irrepCharacter B π := rfl

/-- For [a unitary equivalence class of irreducible representations](hyp:q) of
a locally compact Hausdorff abelian group, [a group element](hyp:b), and
[a vector in the chosen representative's space](hyp:v), [the chosen representative acts
on that vector by multiplication by the class's character value at the element](goal). -/
lemma toCharacter_out_spec (q : UnitaryDual B) (b : B) (v : (Quotient.out q).1.H) :
    (Quotient.out q).1.op b v = (toCharacter B q b : ℂ) • v := by
  have h := irrepCharacter_spec B (Quotient.out q) b v
  simpa only [← toCharacter_mk, Quotient.out_eq] using h

/-- For [two irreducible unitary representations](hyp:π,σ) of a locally compact Hausdorff
abelian group, if [their associated characters are equal](hyp:h),
[the representations are unitarily equivalent](goal). -/
lemma equivalent_of_character_eq (π σ : GroupIrreducibleRepresentation B)
    (h : irrepCharacter B π = irrepCharacter B σ) :
    GroupRepresentationUnitaryEquivalent B π.1 σ.1 := by
  let : FiniteDimensional ℂ π.1.H := locallyCompactAbelian_isMoore B π
  let : FiniteDimensional ℂ σ.1.H := locallyCompactAbelian_isMoore B σ
  let : Nontrivial π.1.H := π.2.1
  let e : π.1.H ≃ₗ[ℂ] σ.1.H := LinearEquiv.ofFinrankEq _ _
    ((abelian_irreducible_finrank_eq_one π).trans (abelian_irreducible_finrank_eq_one σ).symm)
  let T : π.1.H →L[ℂ] σ.1.H := ⟨e.toLinearMap, e.toLinearMap.continuous_of_finiteDimensional⟩
  have hT : T ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : π.1.H)
    intro he
    exact hv (e.injective ((congrArg (fun S : π.1.H →L[ℂ] σ.1.H ↦ S v) he).trans
      (map_zero e).symm))
  apply groupUnitaryEquivalent_of_nonzero_intertwiner π.1 σ.1 π.2 σ.2 T hT
  intro b v
  rw [irrepCharacter_spec, map_smul, irrepCharacter_spec, h]

-- @node: helper:abelian-unitary-dual-character-injective
/-- For a locally compact Hausdorff abelian group, [the map from the unitary dual
to the character space is injective: two classes with the same character are equal](goal). -/
lemma toCharacter_injective : Function.Injective (toCharacter B) := by
  intro q r
  induction q using Quotient.inductionOn with | _ π =>
    induction r using Quotient.inductionOn with | _ σ =>
      intro h
      exact Quotient.sound (equivalent_of_character_eq B π σ h)

/-- For [an abelian topological group](hyp:B) and [a continuous circle-valued
character](hyp:χ), [the character representation](goal) acts on a one-dimensional complex
Euclidean space by multiplying vectors by the character's value at each group element. -/
def characterRepresentation (χ : PontryaginDual B) : GroupUnitaryRepresentation B where
  H := EuclideanSpace ℂ (ULift.{u} (Fin 1))
  op b := (χ b : ℂ) • 1
  map_one := by simp
  map_mul b c := by
    apply ContinuousLinearMap.ext
    intro v
    change (χ (b * c) : ℂ) • v = (χ b : ℂ) • ((χ c : ℂ) • v)
    rw [map_mul, Circle.coe_mul, smul_smul]
  isUnitary b := by
    constructor
    · simp only [star_smul, star_one, smul_mul_smul, one_mul]
      rw [show star (χ b : ℂ) = (χ b⁻¹ : ℂ) by
        simp only [map_inv, Circle.coe_inv_eq_conj, Complex.star_def]]
      simp
    · simp only [star_smul, star_one, smul_mul_smul, one_mul]
      rw [show star (χ b : ℂ) = (χ b⁻¹ : ℂ) by
        simp only [map_inv, Circle.coe_inv_eq_conj, Complex.star_def]]
      simp
  stronglyContinuous v := by
    change Continuous (fun b ↦ (χ b : ℂ) • v)
    exact (continuous_subtype_val.comp χ.continuous).smul continuous_const

omit [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B] in
/-- For an abelian group equipped with a topology and [a continuous circle-valued
character](hyp:χ), [the character's one-dimensional unitary representation is
irreducible](goal). -/
lemma characterRepresentation_irreducible (χ : PontryaginDual B) :
    (characterRepresentation B χ).IsIrreducible := by
  have hd : Module.finrank ℂ (characterRepresentation B χ).H = 1 := by
    change Module.finrank ℂ (EuclideanSpace ℂ (ULift.{u} (Fin 1))) = 1
    rw [finrank_euclideanSpace]
    simp
  let : IsSimpleOrder (Submodule ℂ (characterRepresentation B χ).H) :=
    is_simple_module_of_finrank_eq_one hd
  exact ⟨Module.nontrivial_of_finrank_eq_succ hd, fun W _ _ ↦ eq_bot_or_eq_top W⟩

/-- For [a locally compact Hausdorff abelian group](hyp:B) and [a continuous circle-valued
character](hyp:χ), [the corresponding point of the unitary dual](goal) is the unitary
equivalence class of the character's one-dimensional representation. -/
def ofCharacter (χ : PontryaginDual B) : UnitaryDual B :=
  Quotient.mk _ ⟨characterRepresentation B χ, characterRepresentation_irreducible B χ⟩

/-- For [a continuous circle-valued character](hyp:χ) of a locally compact Hausdorff
abelian group, [passing to its one-dimensional representation class and then
back to a character recovers the original character](goal). -/
@[simp] lemma toCharacter_ofCharacter (χ : PontryaginDual B) :
    toCharacter B (ofCharacter B χ) = χ := by
  exact ((Classical.choose_spec (irrep_exists_unique_character B
    ⟨characterRepresentation B χ, characterRepresentation_irreducible B χ⟩)).2
      χ (fun _ _ ↦ rfl)).symm

-- @node: helper:abelian-unitary-dual-character-equivalence
/-- For [a locally compact Hausdorff abelian group](hyp:B), [the bijection between its
unitary dual and its character space](goal) sends a representation class to its scalar
character, with inverse sending a character to its one-dimensional representation class. -/
def characterEquiv : UnitaryDual B ≃ PontryaginDual B where
  toFun := toCharacter B
  invFun := ofCharacter B
  left_inv q := toCharacter_injective B (toCharacter_ofCharacter B (toCharacter B q))
  right_inv := toCharacter_ofCharacter B

/-- For a locally compact Hausdorff abelian group, [an irreducible representation
class](hyp:q), and [an element of the group C*-algebra](hyp:a), [the integrated operator in
the chosen representative is nonzero exactly when the element's Fourier transform is
nonzero at the inverse of the class's associated character](goal). -/
lemma integrated_ne_zero_iff (q : UnitaryDual B) (a : GroupAlgebra B) :
    (groupIntegratedRepresentation B (Quotient.out q).1).ρ a ≠ 0 ↔
      (abelianGroupFourierEquiv B a) (toCharacter B q)⁻¹ ≠ 0 := by
  let : Nontrivial (Quotient.out q).1.H := (Quotient.out q).2.1
  have hscalar : (groupIntegratedRepresentation B (Quotient.out q).1).ρ a =
      ((abelianGroupFourierEquiv B a) (toCharacter B q)⁻¹) • 1 := by
    apply ContinuousLinearMap.ext
    intro v
    exact abelianGroupFourier_integrated_eigen B (Quotient.out q).1
      (toCharacter B q) v (toCharacter_out_spec B q · v) a
  have hone : (1 : (groupIntegratedRepresentation B (Quotient.out q).1).H →L[ℂ]
      (groupIntegratedRepresentation B (Quotient.out q).1).H) ≠ 0 := by
    intro he
    obtain ⟨v, hv⟩ := exists_ne (0 : (Quotient.out q).1.H)
    exact hv (congrArg (fun T : (Quotient.out q).1.H →L[ℂ] (Quotient.out q).1.H ↦ T v) he)
  rw [hscalar, smul_ne_zero_iff]
  exact and_iff_left hone

-- @node: helper:abelian-character-unitary-dual-continuous
/-- For a locally compact Hausdorff abelian group, [sending a character to the
unitary equivalence class of its one-dimensional representation is continuous](goal). -/
lemma ofCharacter_continuous : Continuous (ofCharacter B) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨a, rfl⟩
  have heq : (ofCharacter B) ⁻¹'
      {q | (groupIntegratedRepresentation B (Quotient.out q).1).ρ a ≠ 0} =
      {χ | (abelianGroupFourierEquiv B a) χ⁻¹ ≠ 0} := by
    ext χ
    simp only [mem_preimage, mem_ofPred_eq, integrated_ne_zero_iff, toCharacter_ofCharacter]
  rw [heq]
  exact isOpen_ne_fun ((abelianGroupFourierEquiv B a).continuous.comp continuous_inv)
    continuous_const

-- @node: helper:abelian-unitary-dual-character-continuous
/-- For a locally compact Hausdorff abelian group, [sending an irreducible unitary
representation class to its associated character is continuous](goal). -/
lemma toCharacter_continuous : Continuous (toCharacter B) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  intro q hq
  let χ := toCharacter B q
  let V : Set (PontryaginDual B) := (fun ψ ↦ ψ⁻¹) ⁻¹' U
  have hV : IsOpen V := hU.preimage continuous_inv
  have hχ : χ⁻¹ ∈ V := by simpa only [V, mem_preimage, inv_inv] using hq
  obtain ⟨f, hf1, hfc, hfs, -⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_singleton (x := χ⁻¹)) hV (singleton_subset_iff.mpr hχ)
  let g : C₀(PontryaginDual B, ℂ) := {
    toFun := fun ψ ↦ (f ψ : ℂ)
    continuous_toFun := Complex.continuous_ofReal.comp f.continuous
    zero_at_infty' := (HasCompactSupport.comp_left hfc Complex.ofReal_zero).is_zero_at_infty }
  let a : GroupAlgebra B := (abelianGroupFourierEquiv B).symm g
  let K : Set (UnitaryDual B) :=
    {r | (groupIntegratedRepresentation B (Quotient.out r).1).ρ a ≠ 0}
  refine ⟨K, ?_, ?_, ?_⟩
  · intro r hr
    have hn : (f (toCharacter B r)⁻¹ : ℂ) ≠ 0 := by
      change g (toCharacter B r)⁻¹ ≠ 0
      simpa only [a, StarAlgEquiv.apply_symm_apply] using (integrated_ne_zero_iff B r a).mp hr
    have hs : (toCharacter B r)⁻¹ ∈ tsupport f :=
      subset_tsupport f (by exact_mod_cast hn)
    simpa only [V, mem_preimage, inv_inv] using hfs hs
  · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩
  · apply (integrated_ne_zero_iff B q a).mpr
    rw [show abelianGroupFourierEquiv B a = g from (abelianGroupFourierEquiv B).apply_symm_apply g]
    change g χ⁻¹ ≠ 0
    change (f χ⁻¹ : ℂ) ≠ 0
    rw [hf1 (mem_singleton _)]
    norm_num

-- @node: helper:abelian-unitary-dual-pontryagin-homeomorphism
/-- For [a locally compact Hausdorff abelian group](hyp:B), [the homeomorphism from its
unitary dual to its character space](goal) identifies each irreducible representation class
with its scalar character, continuously in both directions. -/
def characterHomeomorph : UnitaryDual B ≃ₜ PontryaginDual B where
  toEquiv := characterEquiv B
  continuous_toFun := toCharacter_continuous B
  continuous_invFun := ofCharacter_continuous B

/-- For [a locally compact Hausdorff abelian group](hyp:B), [a topological group
automorphism](hyp:e), and [an irreducible unitary representation](hyp:π), [the pulled-back
irreducible representation](goal) acts on the same Hilbert space by applying the original
representation to the automorphism's image of each group element. -/
def pullbackIrrep (e : B ≃ₜ* B) (π : GroupIrreducibleRepresentation B) :
    GroupIrreducibleRepresentation B := by
  refine ⟨restrictUnitary π.1 e.toMonoidHom e.continuous, π.2.1, ?_⟩
  intro W hW hWi
  apply π.2.2 W hW
  intro b v hv
  obtain ⟨c, rfl⟩ := e.surjective b
  exact hWi c v hv

/-- For [a locally compact Hausdorff abelian group](hyp:B) and [a topological group
automorphism](hyp:e), [the pullback map on the unitary dual](goal) sends each representation
class to the class obtained by precomposing a representative with the automorphism. -/
def pullback (e : B ≃ₜ* B) : UnitaryDual B → UnitaryDual B :=
  Quotient.map (pullbackIrrep B e) (by
    intro π σ h
    obtain ⟨U, hU⟩ := h
    exact ⟨U, fun b v ↦ hU (e b) v⟩)

-- @node: helper:abelian-unitary-dual-character-automorphism-naturality
/-- For a locally compact Hausdorff abelian group, [a topological group
automorphism](hyp:e), and [an irreducible unitary representation class](hyp:q), [the character
of the pulled-back class is the original class's character precomposed with the
automorphism](goal). -/
lemma character_pullback (e : B ≃ₜ* B) (q : UnitaryDual B) :
    toCharacter B (pullback B e q) =
      PontryaginDual.map (show B →ₜ* B from
        { toMonoidHom := e.toMonoidHom, continuous_toFun := e.continuous }) (toCharacter B q) := by
  induction q using Quotient.inductionOn with | _ π =>
    apply ((Classical.choose_spec (irrep_exists_unique_character B (pullbackIrrep B e π))).2 _ _).symm
    intro b v
    exact irrepCharacter_spec B π (e b) v

/-- For a locally compact Hausdorff abelian group, [a topological group
automorphism](hyp:e), [an irreducible unitary representation class](hyp:q), and [a group
element](hyp:b), [evaluating the pulled-back class's character at the element equals
evaluating the original character at the automorphism's image of that element](goal). -/
lemma character_pullback_eval (e : B ≃ₜ* B) (q : UnitaryDual B) (b : B) :
    toCharacter B (pullback B e q) b = toCharacter B q (e b) := by
  rw [character_pullback]
  rfl

section Actions
variable {F : Type u} [Group F] [TopologicalSpace F]

/-- For [a locally compact Hausdorff abelian group](hyp:B), [an action by continuous group
automorphisms](hyp:φ), and [an element of the acting group](hyp:f), [the inverse-action
automorphism](goal) is the topological group automorphism given by the action of the
inverse of that element. -/
def inverseActionAutomorphism (φ : ContinuousFiniteAction B F) (f : F) : B ≃ₜ* B where
  toMulEquiv := φ.1 f⁻¹
  continuous_toFun := φ.2 f⁻¹
  continuous_invFun := by
    have he : (φ.1 f⁻¹).symm = φ.1 f := by
      change (φ.1 f⁻¹)⁻¹ = φ.1 f
      rw [map_inv, inv_inv]
    change Continuous ((φ.1 f⁻¹).symm : B → B)
    rw [he]
    exact φ.2 f

/-- For [a locally compact Hausdorff abelian group](hyp:B), [an action by continuous group
automorphisms](hyp:φ), and [an element of the acting group](hyp:f), [the induced map on
irreducible representation classes](goal) precomposes each representation with the
automorphism given by the inverse element, keeping the same Hilbert space. -/
def inverseActionPullback (φ : ContinuousFiniteAction B F) (f : F) :
    UnitaryDual B → UnitaryDual B := pullback B (inverseActionAutomorphism B φ f)

-- @node: helper:abelian-unitary-dual-character-action-naturality
/-- For a locally compact Hausdorff abelian group with a countable base and a
finite discrete acting group, given [an action by continuous group automorphisms](hyp:φ),
[an acting group element](hyp:f), and [an irreducible representation class](hyp:q),
[taking the character after acting on the representation class gives the same result as
applying the dual action to its character](goal). -/
lemma character_action_naturality [SecondCountableTopology B] [DiscreteTopology F] [Finite F]
    (φ : ContinuousFiniteAction B F) (f : F)
    (q : UnitaryDual B) :
    toCharacter B (inverseActionPullback B φ f q) =
      (show PontryaginDual B from
        (dualAction B F φ f) (show PontryaginDual B from toCharacter B q)) := by
  ext b
  have he := character_pullback_eval B (inverseActionAutomorphism B φ f) q b
  have hd := Classical.choose_spec (dualAction_exists B F φ) f (toCharacter B q) b
  exact congrArg (fun z : Circle ↦ (z : ℂ)) (he.trans hd.symm)

end Actions

end Papers.PedersenFellMooreRanks.AbelianUnitaryDual
