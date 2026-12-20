module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeTransitiveNumberGraphs
public import Mathlib.SetTheory.ZFC.VonNeumann

/-!
# The relative constructible hierarchy

This is the definable-subset construction of Jech, *Set Theory*,
Chapter 13, equations (13.20) and (13.22). At each successor the set
parameter is read as a unary predicate on the preceding stage.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open FirstOrder Order
open scoped ZFSet

universe u w

/-- The oracle predicate and membership in the relative language. -/
inductive RelativeRelation : ℕ → Type where
  | oracle : RelativeRelation 1
  | membership : RelativeRelation 2

def relativeMembershipLanguage : Language :=
  ⟨fun _ => Empty, RelativeRelation⟩

/-- Interpret the predicate as the intersection of the parameter with
the domain. -/
def relativeMembershipStructure (a s : ZFSet.{u}) :
    relativeMembershipLanguage.Structure {z : ZFSet.{u} // z ∈ s} where
  funMap := by
    intro n f
    cases f
  RelMap := by
    intro n r args
    cases r with
    | oracle => exact (args 0).val ∈ a
    | membership => exact (args 0).val ∈ (args 1).val

private def oracleAt {α : Type w} (x : α) : relativeMembershipLanguage.Formula α :=
  Language.Relations.formula₁ (L := relativeMembershipLanguage) RelativeRelation.oracle (.var x)

private def relativeMemAt {α : Type w} (x y : α) : relativeMembershipLanguage.Formula α :=
  Language.Relations.formula₂ (L := relativeMembershipLanguage)
    RelativeRelation.membership (.var x) (.var y)

private theorem oracleAt_realizes {α : Type w} (a s : ZFSet.{u})
    (v : α → {z : ZFSet.{u} // z ∈ s}) (x : α) :
    letI := relativeMembershipStructure a s
    (oracleAt x).Realize v ↔ (v x).val ∈ a := by
  letI := relativeMembershipStructure a s
  exact Iff.rfl

private theorem relativeMemAt_realizes {α : Type w} (a s : ZFSet.{u})
    (v : α → {z : ZFSet.{u} // z ∈ s}) (x y : α) :
    letI := relativeMembershipStructure a s
    (relativeMemAt x y).Realize v ↔ (v x).val ∈ (v y).val := by
  letI := relativeMembershipStructure a s
  exact Iff.rfl

/-- Definability over the stage using any finite tuple of parameters.
The variable `none` denotes the element being tested. -/
def RelativeDefinable (a s x : ZFSet.{u}) : Prop :=
  letI := relativeMembershipStructure a s
  ∃ (n : ℕ) (params : Fin n → {z : ZFSet.{u} // z ∈ s})
      (φ : relativeMembershipLanguage.Formula (Option (Fin n))),
    ∀ z : {z : ZFSet.{u} // z ∈ s},
      z.val ∈ x ↔ φ.Realize (fun i => i.elim z params)

/-- The subsets of a stage definable in the two-relation language. -/
noncomputable def relativeDef (a s : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (RelativeDefinable a s) s.powerset

theorem mem_relativeDef_iff {a s x : ZFSet.{u}} :
    x ∈ relativeDef a s ↔ x ⊆ s ∧ RelativeDefinable a s x := by
  rw [relativeDef, ZFSet.mem_sep, ZFSet.mem_powerset]

theorem subset_relativeDef (a : ZFSet.{u}) {s : ZFSet.{u}} (hTrans : s.IsTransitive) :
    s ⊆ relativeDef a s := by
  intro x hx
  refine mem_relativeDef_iff.mpr ⟨hTrans.subset_of_mem hx, ?_⟩
  refine ⟨1, (fun _ => ⟨x, hx⟩), relativeMemAt none (some 0), ?_⟩
  intro z
  exact (relativeMemAt_realizes a s
    (fun i : Option (Fin 1) => i.elim z (fun _ => ⟨x, hx⟩)) none (some 0)).symm

theorem relativeDef_isTransitive (a : ZFSet.{u}) {s : ZFSet.{u}} (hTrans : s.IsTransitive) :
    (relativeDef a s).IsTransitive := by
  intro x hx z hz
  exact subset_relativeDef a hTrans ((mem_relativeDef_iff.mp hx).1 hz)

theorem oracle_inter_mem_relativeDef (a s : ZFSet.{u}) : a ∩ s ∈ relativeDef a s := by
  refine mem_relativeDef_iff.mpr ⟨fun _ hz => (ZFSet.mem_inter.mp hz).2, ?_⟩
  refine ⟨0, Fin.elim0, oracleAt none, ?_⟩
  intro z
  exact ⟨fun hz => (oracleAt_realizes a s _ _).mpr (ZFSet.mem_inter.mp hz).1,
    fun hz => ZFSet.mem_inter.mpr ⟨(oracleAt_realizes a s _ _).mp hz, z.property⟩⟩

/-- The stages are unions of all earlier successor definitions. This
presentation supports well-founded recursion on the ordinal. -/
noncomputable def relativeStage (a : ZFSet.{u}) (o : Ordinal.{u}) : ZFSet.{u} :=
  ⋃ b : Set.Iio o, relativeDef a (relativeStage a b.val)
termination_by o
decreasing_by exact b.property

theorem mem_relativeStage_iff {a : ZFSet.{u}} {o : Ordinal.{u}} {x : ZFSet.{u}} :
    x ∈ relativeStage a o ↔ ∃ b < o, x ∈ relativeDef a (relativeStage a b) := by
  rw [relativeStage, ZFSet.mem_iUnion]
  exact ⟨fun ⟨b, h⟩ => ⟨b.val, b.property, h⟩, fun ⟨b, hb, h⟩ => ⟨⟨b, hb⟩, h⟩⟩

theorem relativeStage_isTransitive (a : ZFSet.{u}) (o : Ordinal.{u}) :
    (relativeStage a o).IsTransitive := by
  rw [relativeStage]
  exact ZFSet.IsTransitive.iUnion (fun b =>
    relativeDef_isTransitive a (relativeStage_isTransitive a b.val))
termination_by o
decreasing_by exact b.property

theorem relativeStage_mono (a : ZFSet.{u}) {b c : Ordinal.{u}} (h : b ≤ c) :
    relativeStage a b ⊆ relativeStage a c := by
  intro x hx
  obtain ⟨o, ho, hDef⟩ := mem_relativeStage_iff.mp hx
  exact mem_relativeStage_iff.mpr ⟨o, ho.trans_le h, hDef⟩

@[simp] theorem relativeStage_zero (a : ZFSet.{u}) : relativeStage a 0 = ∅ := by
  apply ZFSet.ext
  intro x
  simp [mem_relativeStage_iff]

@[simp] theorem relativeStage_add_one (a : ZFSet.{u}) (o : Ordinal.{u}) :
    relativeStage a (o + 1) = relativeDef a (relativeStage a o) := by
  apply ZFSet.ext
  intro x
  constructor
  · intro h
    obtain ⟨b, hb, hx⟩ := mem_relativeStage_iff.mp h
    rcases (lt_add_one_iff.mp hb).eq_or_lt with he | hlt
    · subst b
      exact hx
    · exact subset_relativeDef a (relativeStage_isTransitive a o)
        (mem_relativeStage_iff.mpr ⟨b, hlt, hx⟩)
  · intro hx
    exact mem_relativeStage_iff.mpr ⟨o, lt_add_one o, hx⟩

theorem relativeStage_limit (a : ZFSet.{u}) {o : Ordinal.{u}} (ho : IsSuccPrelimit o) :
    relativeStage a o = ⋃ b : Set.Iio o, relativeStage a b.val := by
  apply ZFSet.ext
  intro x
  rw [ZFSet.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨b, hb, hDef⟩ := mem_relativeStage_iff.mp hx
    obtain ⟨c, hc, hbc⟩ := ho.lt_iff_exists_lt.mp hb
    exact ⟨⟨c, hc⟩, mem_relativeStage_iff.mpr ⟨b, hbc, hDef⟩⟩
  · rintro ⟨b, hb⟩
    exact relativeStage_mono a b.property.le hb

/-- The class denoted by `L[a]`, given by membership in some stage. -/
def relativeConstructibleClass (a : ZFSet.{u}) : Set ZFSet.{u} :=
  {x | ∃ o : Ordinal.{u}, x ∈ relativeStage a o}

theorem relativeConstructibleClass_isTransitive (a : ZFSet.{u}) :
    IsTransitiveCarrier (relativeConstructibleClass a) := by
  intro x y hy hx
  obtain ⟨o, ho⟩ := hy
  exact ⟨o, (relativeStage_isTransitive a o).mem_trans hx ho⟩

/-- If all entries of the oracle are constructible, one stage contains
them all. The oracle itself is then defined at the successor by its
unary predicate. -/
theorem oracle_mem_relativeConstructibleClass (a : ZFSet.{u})
    (h : ∀ x ∈ a, x ∈ relativeConstructibleClass a) :
    a ∈ relativeConstructibleClass a := by
  let stageOf (x : a) : Ordinal.{u} := (h x.val x.property).choose
  let o : Ordinal.{u} := ⨆ x : a, stageOf x
  have hSubset : a ⊆ relativeStage a o := by
    intro x hx
    let z : a := ⟨x, hx⟩
    exact relativeStage_mono a (Ordinal.le_iSup stageOf z) (h z.val z.property).choose_spec
  have hInter : a ∩ relativeStage a o = a := by
    apply ZFSet.ext
    intro x
    exact ⟨fun hx => (ZFSet.mem_inter.mp hx).1, fun hx => ZFSet.mem_inter.mpr ⟨hx, hSubset hx⟩⟩
  refine ⟨o + 1, ?_⟩
  rw [relativeStage_add_one]
  have hOracle := oracle_inter_mem_relativeDef a (relativeStage a o)
  rwa [hInter] at hOracle

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
