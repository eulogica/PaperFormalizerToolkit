module

public import Toolkit.Foundations.Operator.Intertwiners
public import Toolkit.Foundations.Topology.EventualEqualityEmbedding
public import Toolkit.Foundations.Topology.BeckerKechris
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.Representation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Published results used in the Dixmier spectra certificate

This layer contains source-matched statements of quoted published results. The uniqueness of the GNS
representation, Schur's lemma and the change-of-topology theorems of Becker and Kechris are proved
in the toolkit. Theorem 3.4.5 of Becker and Kechris is still an assumption; no other result uses it.
-/

@[expose] public section

universe u

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed

/--
The uniqueness clause of the GNS theorem.

Source: J. Dereziński and C. Gérard, *Mathematics of Quantization and Quantum Fields*, Cambridge
University Press, 2013, §6.2.6, Theorem 6.36, printed p. 148. The theorem states existence of a
cyclic representation for each state and uniqueness up to unitary equivalence. In the uniqueness
form below, both cyclic vector representations are assumed to represent the same unit-vector
functional; the conclusion is the unitary equivalence carrying one cyclic vector to the other and
intertwining the actions. It is proved in `Toolkit.Foundations.Operator.Intertwiners`.

It is applied by `Certificate.CommonStateGNSCandidate.commonTraceState_gnsCyclicSubrepresentations`
and is part of the composition `Certificate.CommonState.paper_lem_common_state`. -/
theorem derezinskiGerard_theorem_6_36_gns_uniqueness
    {B : Type u} [NonUnitalCStarAlgebra B]
    (π ρ : HilbertRepresentation B) (ξ : π.H) (η : ρ.H)
    (_hξ : ‖ξ‖ = 1) (_hη : ‖η‖ = 1)
    (hπ_cyclic : Dense (Submodule.span ℂ (Set.range fun b : B => π.hom b ξ) : Set π.H))
    (hρ_cyclic : Dense (Submodule.span ℂ (Set.range fun b : B => ρ.hom b η) : Set ρ.H))
    (hstate : ∀ b : B, inner ℂ ξ (π.hom b ξ) = inner ℂ η (ρ.hom b η)) :
    ∃ U : π.H ≃ₗᵢ[ℂ] ρ.H, U ξ = η ∧
      ∀ (b : B) (x : π.H), U (π.hom b x) = ρ.hom b (U x) := by
  have h (σ : HilbertRepresentation B) (ζ : σ.H) :
      (Submodule.span ℂ (Set.range fun b : B => σ.hom b ζ) : Set σ.H) =
        Set.range fun b : B => σ.hom b ζ := by
    let f : B →ₗ[ℂ] σ.H :=
      { toFun := fun b ↦ σ.hom b ζ
        map_add' := by intros; simp
        map_smul' := by intros; simp }
    have h1 : (Set.range fun b : B => σ.hom b ζ) = (LinearMap.range f : Set σ.H) := rfl
    rw [h1, Submodule.span_eq]
  exact Toolkit.Foundations.Operator.exists_unitary_of_cyclic π.hom ρ.hom
    (by rw [← h]; exact hπ_cyclic) (by rw [← h]; exact hρ_cyclic) hstate

/-- The bounded operators intertwining two representations. -/
def derezinskiGerardIntertwines
    {A : Type u} [NonUnitalCStarAlgebra A]
    (π ρ : IrreducibleRepresentation A)
    (T : π.val.H →L[ℂ] ρ.val.H) : Prop :=
  ∀ (a : A) (x : π.val.H), T (π.val.hom a x) = ρ.val.hom a (T x)

/--
The full intertwiner-space statement of Schur's lemma for C*-representations.

Source: J. Dereziński and C. Gérard, *Mathematics of Quantization and Quantum Fields*, Cambridge
University Press, 2013, §6.2.4, Theorem 6.29, printed p. 147. The theorem states that for two
irreducible representations the set of intertwiners is either `{0}` or the scalar multiples of a
unitary intertwiner.

Official full text:
https://www.cambridge.org/core/services/aop-cambridge-core/content/view/3F2652F5759A09E8165EE08E3F91CC35/9781009290821AR.pdf/Mathematics_of_Quantization_and_Quantum_Fields.pdf?event-type=FTLA

It is proved in `Toolkit.Foundations.Operator.Intertwiners`. The two forms used in the paper follow
below. -/
theorem derezinskiGerard_theorem_6_29_intertwiner_space
    {A : Type u} [NonUnitalCStarAlgebra A]
    (π ρ : IrreducibleRepresentation A) :
    (∀ T : π.val.H →L[ℂ] ρ.val.H,
      derezinskiGerardIntertwines π ρ T ↔ T = 0) ∨
    ∃ U : π.val.H ≃ₗᵢ[ℂ] ρ.val.H,
      ∀ T : π.val.H →L[ℂ] ρ.val.H,
        derezinskiGerardIntertwines π ρ T ↔
          ∃ c : ℂ, T = c • U.toContinuousLinearEquiv.toContinuousLinearMap := by
  have h (σ : IrreducibleRepresentation A) :
      Toolkit.Foundations.Operator.IsIrreducibleAction σ.val.hom :=
    ⟨σ.2.1, fun V hV hinv ↦ (σ.2.2 ⟨V, hV⟩ hinv).imp
      (congrArg ClosedSubmodule.toSubmodule) (congrArg ClosedSubmodule.toSubmodule)⟩
  by_cases h0 : ∀ T : π.val.H →L[ℂ] ρ.val.H, derezinskiGerardIntertwines π ρ T → T = 0
  · refine Or.inl fun T ↦ ⟨h0 T, ?_⟩
    rintro rfl a x
    simp
  · push Not at h0
    obtain ⟨T, hT, hT0⟩ := h0
    exact Or.inr ((h π).exists_unitary_intertwiner (h ρ) hT hT0)

/-- Every nonzero intertwiner is a nonzero scalar multiple of a unitary intertwiner. -/
theorem derezinskiGerard_theorem_6_29_schur
    {A : Type u} [NonUnitalCStarAlgebra A]
    (π ρ : IrreducibleRepresentation A)
    (T : π.val.H →L[ℂ] ρ.val.H)
    (hT : T ≠ 0)
    (hintertwines : ∀ a x, T (π.val.hom a x) = ρ.val.hom a (T x)) :
    ∃ (c : ℂ) (U : π.val.H ≃ₗᵢ[ℂ] ρ.val.H),
      c ≠ 0 ∧
      (∀ x, T x = c • U x) ∧
      (∀ (a : A) (x : π.val.H), U (π.val.hom a x) = ρ.val.hom a (U x)) := by
  rcases derezinskiGerard_theorem_6_29_intertwiner_space π ρ with hzero | ⟨U, hspan⟩
  · have hTzero : T = 0 := (hzero T).mp (by
      simpa [derezinskiGerardIntertwines] using hintertwines)
    exact False.elim (hT hTzero)
  · obtain ⟨c, hTc⟩ := (hspan T).mp (by
      simpa [derezinskiGerardIntertwines] using hintertwines)
    have hUInt : derezinskiGerardIntertwines π ρ
        U.toContinuousLinearEquiv.toContinuousLinearMap := by
      apply (hspan U.toContinuousLinearEquiv.toContinuousLinearMap).mpr
      exact ⟨1, by simp⟩
    have hc : c ≠ 0 := by
      intro hc0
      apply hT
      simpa [hc0] using hTc
    refine ⟨c, U, hc, ?_, ?_⟩
    · intro x
      simpa using congrArg (fun f : π.val.H →L[ℂ] ρ.val.H => f x) hTc
    · simpa [derezinskiGerardIntertwines] using hUInt

/-- Any two nonzero intertwiners are scalar multiples of each other. -/
theorem derezinskiGerard_theorem_6_29_intertwiners_scalar_multiple
    {A : Type u} [NonUnitalCStarAlgebra A]
    (π ρ : IrreducibleRepresentation A)
    (T S : π.val.H →L[ℂ] ρ.val.H)
    (hT : T ≠ 0) (hS : S ≠ 0)
    (hTintertwines : ∀ a x, T (π.val.hom a x) = ρ.val.hom a (T x))
    (hSintertwines : ∀ a x, S (π.val.hom a x) = ρ.val.hom a (S x)) :
    ∃ c : ℂ, T = c • S := by
  rcases derezinskiGerard_theorem_6_29_intertwiner_space π ρ with hzero | ⟨U, hspan⟩
  · have hTzero : T = 0 := (hzero T).mp (by
      simpa [derezinskiGerardIntertwines] using hTintertwines)
    exact False.elim (hT hTzero)
  · obtain ⟨cT, hTc⟩ := (hspan T).mp (by
      simpa [derezinskiGerardIntertwines] using hTintertwines)
    obtain ⟨cS, hSc⟩ := (hspan S).mp (by
      simpa [derezinskiGerardIntertwines] using hSintertwines)
    have hcS : cS ≠ 0 := by
      intro hcS0
      apply hS
      simpa [hcS0] using hSc
    refine ⟨cT / cS, ?_⟩
    calc
      T = cT • U.toContinuousLinearEquiv.toContinuousLinearMap := hTc
      _ = (cT / cS) • (cS • U.toContinuousLinearEquiv.toContinuousLinearMap) := by
        rw [smul_smul]
        congr 1
        field_simp [hcS]
      _ = (cT / cS) • S := by rw [hSc]
/--
Becker–Kechris, Corollary 5.1.6: for a Polish G-space and a countable family of invariant
Borel subsets, there is a finer Polish topology making every listed set clopen while keeping the
action continuous.

Source: H. Becker and A. S. Kechris, *The Descriptive Set Theory of Polish Group Actions*,
Cambridge University Press, 1996, §5.1, Corollary 5.1.6, printed p. 55. The statement was checked
against the supplied book scan. The as-used form follows the source conclusion; equality of the old
and new Borel structures is not included here and must be derived separately if needed.

Used in the inductive topology refinement for `thm:ch-quotient-isomorphism` at the v2 manuscript
direct citation/application at TeX lines 4013–4021 (topology requirement introduced at 3997–4012).
It is proved in `Toolkit.Foundations.Topology.BeckerKechris`.
-/
theorem beckerKechris1996_corollary_5_1_6
    {G X : Type*} [Group G]
    [tG : TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MulAction G X] [tX : TopologicalSpace X] [PolishSpace X]
    [ContinuousSMul G X]
    (J : Set (Set X)) (hJ_countable : J.Countable)
    (hJ_invariant : ∀ A ∈ J, ∀ (g : G) (x : X), x ∈ A ↔ g • x ∈ A)
    (hJ_borel : ∀ A ∈ J, @MeasurableSet X (@borel X tX) A) :
    ∃ t' : TopologicalSpace X,
      t' ≤ tX ∧ @PolishSpace X t' ∧
      (∀ A ∈ J, @IsClopen X t' A) ∧
      @ContinuousSMul G X (inferInstance : SMul G X) tG t' :=
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  Toolkit.Foundations.Topology.exists_finer_polish_topology_isClopen (G := G) inferInstance
    hJ_countable hJ_invariant hJ_borel
/--
Becker–Kechris, Theorem 5.1.3(b): the join of a countable sequence of Polish topologies is
Polish when they all refine one fixed Polish topology.

Source: H. Becker and A. S. Kechris, *The Descriptive Set Theory of Polish Group Actions*,
Cambridge University Press, 1996, §5.1, Theorem 5.1.3(b), printed p. 54. The statement was checked
against the supplied final-book scan. Mathlib orders topologies by refinement, so `t n ≤ t 0`
encodes the source condition that every open set of `t 0` is open in `t n`; the infimum `⨅ n, t n`
is the topology generated by the union. The manuscript invokes this result for the Polishness of
the countable join in `lem:continuous-smooth-hulls` (v2 TeX lines 3570–3575) and also gives a
diagonal proof of this same published subresult. The paper-specific preservation of the Borel
structure, continuity of the action, and orbit-locus identity are proved separately. The result is
Mathlib's `PolishSpace.iInf`.
-/
theorem beckerKechris1996_theorem_5_1_3_b
    {X : Type*} (t : ℕ → TopologicalSpace X)
    (hPolish : ∀ n, @PolishSpace X (t n))
    (hBase : ∀ n, t n ≤ t 0) :
    @PolishSpace X (⨅ n, t n) :=
  PolishSpace.iInf ⟨0, hBase⟩ hPolish

/-- Eventual equality, the standard equivalence relation `E₀` on Cantor space `2^ℕ`.
The underlying type `ℕ → Bool` carries its canonical product topology. -/
def beckerKechrisE0 (a b : ℕ → Bool) : Prop :=
  ∃ N : ℕ, ∀ n, N ≤ n → a n = b n

/-- The orbit equivalence relation for a group action. -/
def beckerKechrisOrbitRelation {G X : Type*} [SMul G X] (x y : X) : Prop :=
  ∃ g : G, g • x = y

/--
Becker–Kechris, Theorem 3.4.5: if a group acts on a Polish space by homeomorphisms, some orbit is
dense, and the full orbit relation is meager in the square, then `E₀` continuously embeds into the
orbit relation. It is proved in `Toolkit.Foundations.Topology.EventualEqualityEmbedding`.

Source: H. Becker and A. S. Kechris, *The Descriptive Set Theory of Polish Group Actions*,
Cambridge University Press, 1996, §3.4, Theorem 3.4.5, printed pp. 38–40. The printed hypotheses
use an abstract group, without a topology or jointly continuous action. The Bool-sequence domain
below is Cantor space with its canonical product topology; injectivity is part of the source's
continuous-embedding conclusion.

The cited manuscript passage is the fixed-fiber subresult inside the stronger uniform construction
in `lem:uniform-orbit-closure` (v2 TeX lines 3621–3624 and 3665–3708). For each fixed closed
invariant fiber with a dense orbit and meager restricted orbit relation, this gate gives a
continuous `E₀` embedding. It does not supply Borel dependence on the fiber, exact orbit-closure
control, or quotient-image/inverse measurability; those remain paper-owned obligations and cannot
be discharged by this gate. -/
theorem beckerKechris1996_theorem_3_4_5
    {G X : Type*} [tX : TopologicalSpace X] [PolishSpace X]
    [Group G] [MulAction G X]
    (hHomeomorph : ∀ g : G, ∃ h : X ≃ₜ X, ∀ x, h x = g • x)
    (hDenseOrbit : ∃ x : X, Dense {y : X | ∃ g : G, g • x = y})
    (hMeagerOrbitRelation : IsMeagre
      {p : X × X | beckerKechrisOrbitRelation (G := G) p.1 p.2}) :
    ∃ f : (ℕ → Bool) → X,
      Continuous f ∧ Function.Injective f ∧
      ∀ a b, beckerKechrisE0 a b ↔
        beckerKechrisOrbitRelation (G := G) (f a) (f b) :=
  Toolkit.Foundations.Topology.exists_continuous_embedding_eventuallyEq_orbit
    (fun g ↦ by
      obtain ⟨h, hh⟩ := hHomeomorph g
      exact h.continuous.congr hh) hDenseOrbit hMeagerOrbitRelation

/--
Becker–Kechris, Theorem 5.2.1, in its same-carrier reformulation. A Borel action of a Polish
group on a standard Borel space admits a compatible Polish topology making the action continuous.

Source: H. Becker and A. S. Kechris, *The Descriptive Set Theory of Polish Group Actions*,
Cambridge University Press, 1996, §5.2, Theorem 5.2.1 and its reformulation, printed p. 58.
The manuscript applies this result in `cor:ch-countable-quotients` at TeX lines 4340–4342. It is
proved in `Toolkit.Foundations.Topology.BeckerKechris`.
-/
theorem beckerKechris1996_theorem_5_2_1
    {G : Type*} {X : Type*} [Group G]
    [tG : TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [mX : MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    (hAction : Measurable fun gx : G × X ↦ gx.1 • gx.2) :
    ∃ tX : TopologicalSpace X,
      @PolishSpace X tX ∧ @borel X tX = mX ∧
      @ContinuousSMul G X (inferInstance : SMul G X) tG tX := by
  obtain ⟨tX, h1, h2, h3, -⟩ := Toolkit.Foundations.Topology.exists_polish_topology_of_borel_action
    hAction (C := ∅) Set.countable_empty fun A hA ↦ hA.elim
  exact ⟨tX, h1, h2, h3⟩

/-- The closed-graph union used after topological realization in the CH quotient corollary. -/
theorem countableOrbitRelation_closedUnion
    {G : Type*} {X : Type*} [Countable G] [TopologicalSpace G]
    [TopologicalSpace X] [T2Space X] [SMul G X] [ContinuousSMul G X] :
    ∃ C : Set (Set (X × X)), C.Countable ∧ (∀ s ∈ C, IsClosed s) ∧
      {p : X × X | beckerKechrisOrbitRelation (G := G) p.1 p.2} = ⋃₀ C := by
  let K : G → Set (X × X) := fun g ↦ {p | g • p.1 = p.2}
  refine ⟨Set.range K, Set.countable_range K, ?_, ?_⟩
  · rintro _ ⟨g, rfl⟩
    exact isClosed_eq ((continuous_const_smul g).comp continuous_fst) continuous_snd
  · apply Set.ext
    intro p
    change (∃ g : G, g • p.1 = p.2) ↔ p ∈ ⋃₀ Set.range K
    constructor
    · rintro ⟨g, hg⟩
      exact Set.mem_sUnion.mpr ⟨K g, ⟨g, rfl⟩, hg⟩
    · intro hp
      rcases Set.mem_sUnion.mp hp with ⟨_, ⟨g, rfl⟩, hg⟩
      exact ⟨g, hg⟩

/-- A countable Borel action has an orbit relation that is Fσ in a compatible Polish topology. -/
theorem countableBorelOrbitRelation_polishClosedUnion
    {G : Type*} {X : Type*} [Group G] [Countable G]
    [tG : TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [mX : MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    (hAction : Measurable fun gx : G × X ↦ gx.1 • gx.2) :
    ∃ tX : TopologicalSpace X,
      @PolishSpace X tX ∧ @borel X tX = mX ∧
      @ContinuousSMul G X (inferInstance : SMul G X) tG tX ∧
      (letI : TopologicalSpace X := tX
       ∃ C : Set (Set (X × X)), C.Countable ∧ (∀ s ∈ C, IsClosed s) ∧
         {p : X × X | beckerKechrisOrbitRelation (G := G) p.1 p.2} = ⋃₀ C) := by
  obtain ⟨tX, hPolish, hBorel, hContinuous⟩ := beckerKechris1996_theorem_5_2_1 hAction
  let : TopologicalSpace X := tX
  let : PolishSpace X := hPolish
  let : ContinuousSMul G X := hContinuous
  exact ⟨tX, hPolish, hBorel, hContinuous, countableOrbitRelation_closedUnion (G := G)⟩

end Papers.DixmierSpectra260926319v2.Certificate

end

