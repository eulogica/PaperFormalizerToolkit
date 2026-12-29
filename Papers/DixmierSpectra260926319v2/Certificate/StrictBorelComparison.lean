module

public import Papers.DixmierSpectra260926319v2.Certificate.PublishedResults
public import Papers.DixmierSpectra260926319v2.PaperCantorBernsteinLifts
public import Mathlib.SetTheory.Cardinal.Free
public import Toolkit.Foundations.Topology.FreeGroupShiftComplexity

/-!
# The strict Borel comparison for the countable-quotient corollary

Kechris's upper endpoint and the paper's chosen upper endpoint have different presentations.
The strict comparison in the paper needs two facts about the shift of the free group on two
generators: eventual equality reduces to it, and it doesn't reduce to eventual equality. Both are
proved in `Toolkit.Foundations.Topology.FreeGroupShiftComplexity`, the second with the Haar measure
of the shift on three symbols. Theorem 5.10 of Kechris's book, which also separates the free part of
the shift from the universal relation, is only recorded here as a statement and isn't used.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

/-- A Borel reduction preserves and reflects the two relations. -/
def BorelReduces {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) : Prop :=
  ∃ f : X → Y, Measurable f ∧ ∀ x y, E x y ↔ F (f x) (f y)

/-- Borel reducibility in one direction only. -/
def StrictBorelReduces {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) : Prop :=
  BorelReduces E F ∧ ¬ BorelReduces F E

theorem BorelReduces.trans {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {E : X → X → Prop} {F : Y → Y → Prop} {H : Z → Z → Prop}
    (hEF : BorelReduces E F) (hFH : BorelReduces F H) :
    BorelReduces E H := by
  obtain ⟨f, hfm, hf⟩ := hEF
  obtain ⟨g, hgm, hg⟩ := hFH
  exact ⟨g ∘ f, hgm.comp hfm, fun x y ↦ (hf x y).trans (hg (f x) (f y))⟩

/-- The left shift, with the same inverse convention as Kechris §5.3. -/
def bernoulliShift {G A : Type*} [Group G] (g : G) (p : G → A) : G → A :=
  fun h ↦ p (g⁻¹ * h)

/-- The orbit relation of the full shift. -/
def bernoulliOrbit {G A : Type*} [Group G] (p q : G → A) : Prop :=
  ∃ g : G, bernoulliShift g p = q

/-- The carrier of the paper's binary shift of the free group on two generators. -/
abbrev PaperBinaryShift := FreeGroup (Fin 2) → Bool

/-- The free part of that binary shift. -/
abbrev FreeBinaryShift :=
  {p : PaperBinaryShift // ∀ g : FreeGroup (Fin 2), g ≠ 1 → bernoulliShift g p ≠ p}

/-- The carrier of the invariantly universal presentation in Kechris §5.3. -/
abbrev KechrisRealShift := FreeGroup ℕ → ℝ

/-- The restriction of the full binary orbit relation to its free part. -/
def freeBinaryOrbit (p q : FreeBinaryShift) : Prop := bernoulliOrbit p.val q.val

/-- The full binary shift orbit relation denoted by E∞ in the paper. -/
def paperEInfinity (p q : PaperBinaryShift) : Prop := bernoulliOrbit p q

/-- The shift orbit relation denoted by E∞ in Kechris §5.3. -/
def kechrisEInfinity (p q : KechrisRealShift) : Prop := bernoulliOrbit p q

/--
Theorem 5.10 in Kechris, *The Theory of Countable Borel Equivalence Relations*, Cambridge
Tracts in Mathematics 234, §5.4, p. 50, DOI 10.1017/9781009562256. The upper endpoint here is
the book's invariantly universal real-valued shift from §5.3. The paper invokes this theorem
at TeX 4348, for a comparison that is proved below without it. This is a statement, not an
assumption.
-/
def KechrisCBERTheorem510 : Prop :=
    StrictBorelReduces beckerKechrisE0 freeBinaryOrbit ∧
      StrictBorelReduces freeBinaryOrbit kechrisEInfinity

/--
Dougherty–Jackson–Kechris, *The Structure of Hyperfinite Borel Equivalence Relations*,
Trans. Amer. Math. Soc. 341 (1994), Proposition 1.8, printed p. 197. Every countable Borel
equivalence relation embeds by an injective Borel reduction in the full binary shift orbit
relation. This is the result cited at TeX 3212 and used for the endpoint comparison at 4348. It is
proved in `Toolkit.Foundations.Topology.FreeGroupShift`.
-/
theorem doughertyJacksonKechris1994_proposition_1_8
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (P : BorelQuotientPresentation X)
    (hCountable : ∀ x : X, Set.Countable {y | P.relation.r x y}) :
    ∃ f : X → PaperBinaryShift, Measurable f ∧ Function.Injective f ∧
      ∀ x y, P.relation.r x y ↔ paperEInfinity (f x) (f y) :=
  Toolkit.Foundations.Topology.exists_injective_reduction_freeGroup_shift P.relation
    P.relation_measurable hCountable

private def bernoulliSetoid (G A : Type*) [Group G] : Setoid (G → A) where
  r := bernoulliOrbit
  iseqv := by
    constructor
    · intro p
      exact ⟨1, by funext h; simp [bernoulliShift]⟩
    · rintro p _ ⟨g, rfl⟩
      exact ⟨g⁻¹, by funext h; simp [bernoulliShift, ← mul_assoc]⟩
    · rintro p _ _ ⟨g, rfl⟩ ⟨k, rfl⟩
      exact ⟨k * g, by funext h; simp [bernoulliShift, mul_inv_rev, mul_assoc]⟩

private theorem measurable_bernoulliShift {G A : Type*} [Group G] [MeasurableSpace A]
    (g : G) : Measurable (bernoulliShift g : (G → A) → (G → A)) :=
  measurable_pi_iff.mpr fun h ↦ measurable_pi_apply (g⁻¹ * h)

private def bernoulliPresentation (G A : Type*)
    [Group G] [Countable G] [MeasurableSpace A] [StandardBorelSpace A] :
    BorelQuotientPresentation (G → A) where
  relation := bernoulliSetoid G A
  relation_measurable := by
    let C : G → Set ((G → A) × (G → A)) :=
      fun g ↦ {p | bernoulliShift g p.1 = p.2}
    change MeasurableSet {p : (G → A) × (G → A) | bernoulliOrbit p.1 p.2}
    have hUnion : {p : (G → A) × (G → A) | bernoulliOrbit p.1 p.2} = ⋃ g, C g := by
      apply Set.ext
      intro p
      change (∃ g : G, bernoulliShift g p.1 = p.2) ↔ p ∈ ⋃ g, C g
      rw [Set.mem_iUnion] <;> rfl
    rw [hUnion]
    exact MeasurableSet.iUnion fun g ↦
      measurableSet_eq_fun ((measurable_bernoulliShift (A := A) g).comp measurable_fst)
        measurable_snd

/-- The strict comparison in TeX 4347–4348, with the paper's actual upper endpoint. -/
theorem e0_strictBorelReduces_paperEInfinity :
    StrictBorelReduces beckerKechrisE0 paperEInfinity := by
  obtain ⟨θ, hθ, -, h⟩ := Toolkit.Foundations.Topology.exists_reduction_eventuallyEq_freeGroup_shift
  exact ⟨⟨θ, hθ, h⟩,
    Toolkit.Foundations.Topology.not_exists_reduction_freeGroup_shift_eventuallyEq⟩

/-- The paper's full binary shift, with its original quotient sigma-algebra. -/
@[no_expose] def paperEInfinityPresentation : BorelQuotientPresentation PaperBinaryShift :=
  bernoulliPresentation (FreeGroup (Fin 2)) Bool

/-- The quotient presentation uses the paper's exact binary shift relation. -/
theorem paperEInfinityPresentation_rel_iff (p q : PaperBinaryShift) :
    paperEInfinityPresentation.relation.r p q ↔ paperEInfinity p q := Iff.rfl

/-- Each class of the full binary shift is an image of its countable group. -/
theorem countable_paperEInfinity_class (p : PaperBinaryShift) :
    Set.Countable {q | paperEInfinityPresentation.relation.r p q} := by
  change (Set.range fun g : FreeGroup (Fin 2) => bernoulliShift g p).Countable
  exact Set.countable_range _

end Papers.DixmierSpectra260926319v2.Certificate

end
