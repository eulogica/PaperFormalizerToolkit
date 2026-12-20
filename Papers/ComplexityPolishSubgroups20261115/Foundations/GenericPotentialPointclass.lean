module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishRefinement

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set MeasureTheory

universe u

/-- A family of Borel sets on Polish spaces closed under continuous preimages. -/
structure PolishPointclass where
  Holds : (X : Type u) → TopologicalSpace X → Set X → Prop
  borel_of_holds {X : Type u} {t : TopologicalSpace X} (h : @PolishSpace X t)
    {A : Set X} : Holds X t A → @MeasurableSet X (@borel X t) A
  preimage {X Y : Type u} {tX : TopologicalSpace X} {tY : TopologicalSpace Y}
    (hX : @PolishSpace X tX) (hY : @PolishSpace Y tY)
    {f : X → Y} (hf : @Continuous X Y tX tY f) {A : Set Y} :
    Holds Y tY A → Holds X tX (f ⁻¹' A)

namespace PolishPointclass

/-- Ordinary differences of two sets in the same pointclass. -/
def difference (Γ : PolishPointclass.{u}) : PolishPointclass.{u} where
  Holds X t A := ∃ B C : Set X, Γ.Holds X t B ∧ Γ.Holds X t C ∧ A = B \ C
  borel_of_holds := by
    rintro X t h A ⟨B, C, hB, hC, rfl⟩
    exact (Γ.borel_of_holds h hB).diff (Γ.borel_of_holds h hC)
  preimage := by
    rintro X Y tX tY hX hY f hf A ⟨B, C, hB, hC, rfl⟩
    exact ⟨_, _, Γ.preimage hX hY hf hB, Γ.preimage hX hY hf hC, preimage_sdiff f B C⟩

/-- The pointclass of complements. -/
def dual (Γ : PolishPointclass.{u}) : PolishPointclass.{u} where
  Holds X t A := Γ.Holds X t Aᶜ
  borel_of_holds := by
    intro X t h A hA
    simpa only [compl_compl] using (Γ.borel_of_holds h hA).compl
  preimage := by
    intro X Y tX tY hX hY f hf A hA
    exact Γ.preimage hX hY hf hA

def SelfDual (Γ : PolishPointclass.{u}) : Prop := Γ = Γ.dual

def Exact (Γ : PolishPointclass.{u}) (X : Type u) [TopologicalSpace X] (A : Set X) : Prop :=
  ¬ Γ.SelfDual ∧ Γ.Holds X inferInstance A ∧ ¬ Γ.dual.Holds X inferInstance A

/-- The graph of the actual equivalence relation. -/
def graph {X : Type u} (E : Setoid X) : Set (X × X) := {p | E.r p.1 p.2}

/-- Potential complexity on the original measurable carrier. -/
def Potential (Γ : PolishPointclass.{u}) {X : Type u} [m : MeasurableSpace X] (E : Setoid X) : Prop :=
  ∃ t : TopologicalSpace X, @PolishSpace X t ∧ @borel X t = m ∧
    Γ.Holds (X × X) (@instTopologicalSpaceProd X X t t) (graph E)

/-- The target of the reduction is a Borel equivalence relation on a Polish space. -/
def HasBorelReduction (Γ : PolishPointclass.{u}) {X : Type u} [MeasurableSpace X]
    (E : Setoid X) : Prop :=
  ∃ (Y : Type u) (t : TopologicalSpace Y) (_ : @PolishSpace Y t) (F : Setoid Y),
    Γ.Holds (Y × Y) (@instTopologicalSpaceProd Y Y t t) (graph F) ∧
    @MeasurableSet (Y × Y) (@borel (Y × Y) (@instTopologicalSpaceProd Y Y t t)) (graph F) ∧
    ∃ f : X → Y, @Measurable X Y inferInstance (@borel Y t) f ∧
      ∀ x y, E.r x y ↔ F.r (f x) (f y)

/-- Potential membership is equivalent to Borel reducibility to an equivalence
relation in the given pointclass, for every standard Borel source. -/
theorem potential_iff_hasBorelReduction (Γ : PolishPointclass.{u}) {X : Type u}
    [m : MeasurableSpace X] [StandardBorelSpace X] (E : Setoid X) :
    Γ.Potential E ↔ Γ.HasBorelReduction E := by
  constructor
  · rintro ⟨t, hPolish, hBorel, hE⟩
    let : TopologicalSpace X := t
    let : PolishSpace X := hPolish
    refine ⟨X, t, hPolish, E, hE, Γ.borel_of_holds inferInstance hE, id, ?_, fun _ _ ↦ Iff.rfl⟩
    rw [hBorel]
    exact measurable_id
  · rintro ⟨Y, tY, hy, F, hF, _, f, hf, hr⟩
    obtain ⟨tX, hb, hx⟩ := @StandardBorelSpace.polish X m inferInstance
    let : TopologicalSpace X := tX
    let : PolishSpace X := hx
    let : BorelSpace X := hb
    let : TopologicalSpace Y := tY
    let : PolishSpace Y := hy
    let : MeasurableSpace Y := borel Y
    let : BorelSpace Y := ⟨rfl⟩
    obtain ⟨t', _, hPolish, hBorel, hContinuous⟩ :=
      PotentialComplexity.exists_polish_refinement_making_measurable_continuous hf
    refine ⟨t', hPolish, hBorel.trans hb.measurable_eq.symm, ?_⟩
    have he : (Prod.map f f) ⁻¹' graph F = graph E := by
      ext p
      exact (hr p.1 p.2).symm
    let : TopologicalSpace X := t'
    let : PolishSpace X := hPolish
    exact he ▸ Γ.preimage (f := Prod.map f f) inferInstance inferInstance
      (hContinuous.prodMap hContinuous) hF

end PolishPointclass
end Papers.ComplexityPolishSubgroups20261115
