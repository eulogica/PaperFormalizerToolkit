module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableLanguageActionTopology
public import Papers.ComplexityPolishSubgroups20261115.Helpers.MembershipCodeAction
public import Papers.ComplexityPolishSubgroups20261115.Helpers.MembershipCodeNormalize
public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures

open FirstOrder Set

instance instPermNatIsTopologicalGroup : IsTopologicalGroup (Equiv.Perm ℕ) where
  continuous_mul := continuous_perm_mul
  continuous_inv := continuous_perm_inv

/-- Reduction by a measurable map, preserving and reflecting the relation. -/
def BorelReducible {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) : Prop :=
  ∃ f : X → Y, Measurable f ∧ ∀ x y, E x y ↔ F (f x) (f y)

def StructureIsomorphic {L : Language} (c d : LanguageCode L) : Prop :=
  Nonempty (@Language.Equiv L ℕ ℕ c.toStructure d.toStructure)

/-- Classifiability by structures in a countable first-order language. -/
-- @node: ass:countable-structures-classifiability
def CountableStructuresClassifiability {X : Type*} [MeasurableSpace X] (E : X → X → Prop) : Prop :=
  ∃ L : Language.{0, 0}, (∀ n, Countable (L.Functions n)) ∧ (∀ n, Countable (L.Relations n)) ∧
    @BorelReducible X (LanguageCode L) inferInstance (borel (LanguageCode L)) E StructureIsomorphic

namespace MembershipCode

/-- Recover the data of a pointed membership structure from its first-order coordinates. -/
def ofLanguageCode (x : LanguageCode language) : MembershipCode :=
  ((fun n ↦ x.2 1 MembershipRelationSymbol.active (fun _ ↦ n), x.1 0 RootSymbol.root Fin.elim0),
    fun m n ↦ x.2 2 MembershipRelationSymbol.edge (fun i ↦ if i = 0 then m else n))

theorem ofLanguageCode_toLanguageCode (c : MembershipCode) : ofLanguageCode (toLanguageCode c) = c := by
  apply Prod.ext
  · apply Prod.ext
    · funext n
      rfl
    · rfl
  · funext m n
    change c.2 (if (0 : Fin 2) = 0 then m else n) (if (1 : Fin 2) = 0 then m else n) = c.2 m n
    simp

theorem toLanguageCode_injective : Function.Injective toLanguageCode := by
  intro c d he
  simpa only [ofLanguageCode_toLanguageCode] using congrArg ofLanguageCode he

theorem continuous_ofLanguageCode : Continuous ofLanguageCode := by
  apply Continuous.prodMk
  · apply Continuous.prodMk
    · apply continuous_pi
      intro n
      exact (continuous_apply (fun _ : Fin 1 ↦ n)).comp
        ((continuous_apply MembershipRelationSymbol.active).comp ((continuous_apply 1).comp continuous_snd))
    · exact (continuous_apply (Fin.elim0 : Fin 0 → ℕ)).comp
        ((continuous_apply RootSymbol.root).comp ((continuous_apply 0).comp continuous_fst))
  · apply continuous_pi
    intro m
    apply continuous_pi
    intro n
    exact (continuous_apply (fun i : Fin 2 ↦ if i = 0 then m else n)).comp
      ((continuous_apply MembershipRelationSymbol.edge).comp ((continuous_apply 2).comp continuous_snd))

theorem relabel_one (c : MembershipCode) : relabel 1 c = c := by
  apply toLanguageCode_injective
  rw [toLanguageCode_relabel, one_smul]

theorem relabel_mul (σ τ : Equiv.Perm ℕ) (c : MembershipCode) :
    relabel (σ * τ) c = relabel σ (relabel τ c) := by
  apply toLanguageCode_injective
  simp only [toLanguageCode_relabel, mul_smul]

instance instRelabelMulAction : MulAction (Equiv.Perm ℕ) MembershipCode where
  smul := relabel
  one_smul := relabel_one
  mul_smul := relabel_mul

theorem continuous_membership_relabel : Continuous (fun p : Equiv.Perm ℕ × MembershipCode ↦ relabel p.1 p.2) := by
  have ht : Continuous (fun p : Equiv.Perm ℕ × MembershipCode ↦ (p.1, toLanguageCode p.2)) :=
    continuous_fst.prodMk (continuous_toLanguageCode.comp continuous_snd)
  convert continuous_ofLanguageCode.comp (continuous_relabel_smul.comp ht) using 1
  funext p
  change relabel p.1 p.2 = ofLanguageCode (p.1 • toLanguageCode p.2)
  rw [← toLanguageCode_relabel, ofLanguageCode_toLanguageCode]

abbrev BoundedCode (α : CountableOrdinal) := {c : MembershipCode // c.valid α}

/-- The relabeling action restricts to the actual bounded-rank Borel class. -/
instance instBoundedCodeMulAction (α : CountableOrdinal) : MulAction (Equiv.Perm ℕ) (BoundedCode α) where
  smul σ c := ⟨relabel σ c.val, valid_relabel c.property σ⟩
  one_smul c := Subtype.ext (relabel_one c.val)
  mul_smul σ τ c := Subtype.ext (relabel_mul σ τ c.val)

theorem continuous_bounded_relabel (α : CountableOrdinal) :
    Continuous (fun p : Equiv.Perm ℕ × BoundedCode α ↦ p.1 • p.2) := by
  have ht : Continuous (fun p : Equiv.Perm ℕ × BoundedCode α ↦ (p.1, p.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  exact (continuous_membership_relabel.comp ht).subtype_mk (fun p ↦ valid_relabel p.2.property p.1)

theorem boundedOrbit_iff_languageIso {α : CountableOrdinal} (c d : BoundedCode α) :
    (∃ σ : Equiv.Perm ℕ, σ • c = d) ↔ StructureIsomorphic (toLanguageCode c.val) (toLanguageCode d.val) := by
  rw [StructureIsomorphic, ← LanguageCode.relabelOrbit_iff_structureEquiv]
  apply exists_congr
  intro σ
  constructor
  · intro he
    rw [← toLanguageCode_relabel]
    exact congrArg (fun x : BoundedCode α ↦ toLanguageCode x.val) he
  · intro he
    apply Subtype.ext
    apply toLanguageCode_injective
    change toLanguageCode (relabel σ c.val) = toLanguageCode d.val
    rwa [toLanguageCode_relabel]

theorem measurableSet_boundedOrbit (α : CountableOrdinal) :
    MeasurableSet {p : BoundedCode α × BoundedCode α | ∃ σ : Equiv.Perm ℕ, σ • p.1 = p.2} := by
  let f (p : BoundedCode α × BoundedCode α) : MembershipCode × MembershipCode := (p.1.val, p.2.val)
  have hf : Measurable f := (measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp measurable_snd)
  have hEq : {p : BoundedCode α × BoundedCode α | ∃ σ : Equiv.Perm ℕ, σ • p.1 = p.2} =
      f ⁻¹' {p | p.1.valid α ∧ p.2.valid α ∧ StructureIsomorphic
        (toLanguageCode p.1) (toLanguageCode p.2)} := by
    ext p
    exact ⟨fun h ↦ ⟨p.1.property, p.2.property, (boundedOrbit_iff_languageIso _ _).mp h⟩,
      fun h ↦ (boundedOrbit_iff_languageIso _ _).mpr h.2.2⟩
  rw [hEq]
  exact (measurableSet_valid_languageIso α).preimage hf

theorem normalize_languageIso_iff {α : CountableOrdinal} {c d : MembershipCode}
    (hc : c.RawValid α) (hd : d.RawValid α) :
    StructureIsomorphic (toLanguageCode (normalize α c)) (toLanguageCode (normalize α d)) ↔
      relationCollapse hc.wellFounded c.root = relationCollapse hd.wellFounded d.root := by
  rw [StructureIsomorphic, ← collapse_root_eq_iff_languageIso (normalize_valid hc) (normalize_valid hd),
    collapse_normalize_root hc, collapse_normalize_root hd]

end MembershipCode
end Papers.ComplexityPolishSubgroups20261115.CountableStructures
