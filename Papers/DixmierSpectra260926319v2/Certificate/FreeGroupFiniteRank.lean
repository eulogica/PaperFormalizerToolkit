module

public import Papers.DixmierSpectra260926319v2.Certificate.AmenableGroupSpectra
public import Papers.DixmierSpectra260926319v2.Certificate.NuclearTheorems
public import Papers.DixmierSpectra260926319v2.Certificate.UniversalSimpleSpectrum
public import Toolkit.Staging.FreeGroupInduction.Measurability

/-!
# The unitary duals of the free groups of finite rank

The unitary dual of the free group of infinite rank reduces to that of the free group on two
generators, by induction of representations. This is a theorem of Thomas (2015, Theorem 1.10). Hence
the unitary dual of every countable group, and the spectrum of every separable C*-algebra, reduces
to the unitary dual of each countable free group of rank at least two, and the unitary dual of a
countable amenable group lies strictly below it.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory TopologicalSpace Set
open Toolkit.Foundations.Operator
open Toolkit.Foundations.Operator.Nuclearity
open Toolkit.Foundations.Operator.FreeGroupInduction
open Toolkit.Foundations.Operator.Schatten (BoundedOperator)
open DiscreteFullGroupCStar

universe u

attribute [local instance] weakDualBorel borelSpace_weakDualBorel

/-! ### The induced representation on the fixed Hilbert space -/

/-- [The Hilbert sum of infinitely many copies of a nonzero Hilbert space has infinite
dimension](goal). -/
theorem not_finiteDimensional_hilbertSum (ι : Type*) [Infinite ι] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] :
    ¬ FiniteDimensional ℂ (lp (fun _ : ι ↦ H) 2) := by
  classical
  intro h2
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have h3 : LinearIndependent ℂ fun n : ι ↦ (lp.single 2 n x : lp (fun _ : ι ↦ H) 2) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero
      (fun n h ↦ hx (by
        rw [← lp.single_apply_self (E := fun _ : ι ↦ H) 2 n x, h]
        rfl))
      fun m n hmn ↦ by
        change inner ℂ (lp.single 2 m x : lp (fun _ : ι ↦ H) 2) (lp.single 2 n x) = 0
        rw [lp.inner_single_left, lp.single_apply_ne _ _ _ hmn, inner_zero_right]
  exact (Set.infinite_univ (α := ι)) (Set.finite_univ_iff.mpr h3.finite)

/-- [An isometry of ℓ²(ℤ, H) onto ℓ²(ℕ), where H is the fixed Hilbert space](goal) of [a given
dimension](hyp:d). -/
noncomputable def inducedOutputEquiv (d : Option ℕ) :
    lp (fun _ : ℤ ↦ FixedHilbert d) 2 ≃ₗᵢ[ℂ] FixedHilbert none := by
  have := separableSpace_gnsModel (GNSPositiveDimensionIndex d)
  have h1 : SeparableSpace (lp (fun _ : ℤ ↦ FixedHilbert d) 2) := separableSpace_hilbertSum _
  exact (nonempty_linearIsometryEquiv_l2 (lp (fun _ : ℤ ↦ FixedHilbert d) 2)
    (not_finiteDimensional_hilbertSum ℤ (FixedHilbert d))).some

/-- [The action by unitary operators](goal) of [an irreducible representation on a fixed Hilbert
space](hyp:ρ). -/
noncomputable def GroupIrreducibleCode.action {G : Type} [Group G] {d : Option ℕ}
    (ρ : GroupIrreducibleCode G d) : G →* (FixedHilbert d ≃ₗᵢ[ℂ] FixedHilbert d) :=
  (Unitary.linearIsometryEquiv (𝕜 := ℂ) (H := FixedHilbert d)).toMonoidHom.comp ρ.val

theorem GroupIrreducibleCode.action_apply {G : Type} [Group G] {d : Option ℕ}
    (ρ : GroupIrreducibleCode G d) (g : G) (x : FixedHilbert d) :
    ρ.action g x = (ρ.val g : BoundedOperator (FixedHilbert d)) x := rfl

/-- [The irreducible representation on the fixed Hilbert space](goal) that is unitarily equivalent
to [an irreducible unitary representation on a Hilbert space K](hyp:π,h), along [an isometry of K
onto the fixed space](hyp:W). -/
noncomputable def codeOfRep {G : Type} [Group G] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {d : Option ℕ} (W : K ≃ₗᵢ[ℂ] FixedHilbert d) (π : G →* (K ≃ₗᵢ[ℂ] K))
    (h : ∀ V : Submodule ℂ K, IsClosed (V : Set K) → (∀ g, ∀ v ∈ V, π g v ∈ V) → V = ⊥ ∨ V = ⊤) :
    GroupIrreducibleCode G d :=
  ⟨{  toFun := fun g ↦ Unitary.linearIsometryEquiv.symm ((W.symm.trans (π g)).trans W)
      map_one' := by
        rw [map_one, ← map_one (Unitary.linearIsometryEquiv (𝕜 := ℂ) (H := FixedHilbert d)).symm]
        congr 1
        ext1 x
        exact W.apply_symm_apply x
      map_mul' := fun g h ↦ by
        rw [← map_mul]
        congr 1
        ext1 x
        change W (π (g * h) _) = W (π g (W.symm (W _)))
        rw [LinearIsometryEquiv.symm_apply_apply, rep_mul_apply]
        rfl },
    fun V hV hVπ ↦ by
      have h1 := h (V.comap W.toLinearEquiv.toLinearMap) (hV.preimage W.continuous) fun g f hf ↦ by
        have h2 : W (π g (W.symm (W f))) ∈ V := hVπ g (W f) hf
        rwa [W.symm_apply_apply] at h2
      refine h1.imp (fun h2 ↦ ?_) fun h2 ↦ ?_
      · refine (Submodule.eq_bot_iff V).mpr fun x hx ↦ ?_
        have h3 : W.symm x ∈ V.comap W.toLinearEquiv.toLinearMap := by
          change W (W.symm x) ∈ V
          rwa [W.apply_symm_apply]
        rw [h2, Submodule.mem_bot] at h3
        rw [← W.apply_symm_apply x, h3, map_zero]
      · refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
        have h3 : W.symm x ∈ V.comap W.toLinearEquiv.toLinearMap := h2 ▸ Submodule.mem_top
        change W (W.symm x) ∈ V at h3
        rwa [W.apply_symm_apply] at h3⟩

section CodeOfRep

variable {G : Type} [Group G] {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] {d d' : Option ℕ}

theorem codeOfRep_apply (W : K ≃ₗᵢ[ℂ] FixedHilbert d) (π : G →* (K ≃ₗᵢ[ℂ] K))
    (h : ∀ V : Submodule ℂ K, IsClosed (V : Set K) → (∀ g, ∀ v ∈ V, π g v ∈ V) → V = ⊥ ∨ V = ⊤)
    (g : G) (x : FixedHilbert d) :
    ((codeOfRep W π h).val g : BoundedOperator (FixedHilbert d)) x = W (π g (W.symm x)) := rfl

/-- [Unitary equivalence of the representations on the fixed spaces is unitary equivalence of the
given representations](goal). -/
theorem codeOfRep_equivalent_iff (W : K ≃ₗᵢ[ℂ] FixedHilbert d) (W' : K' ≃ₗᵢ[ℂ] FixedHilbert d')
    {π : G →* (K ≃ₗᵢ[ℂ] K)} {π' : G →* (K' ≃ₗᵢ[ℂ] K')}
    (h : ∀ V : Submodule ℂ K, IsClosed (V : Set K) → (∀ g, ∀ v ∈ V, π g v ∈ V) → V = ⊥ ∨ V = ⊤)
    (h' : ∀ V : Submodule ℂ K', IsClosed (V : Set K') → (∀ g, ∀ v ∈ V, π' g v ∈ V) →
      V = ⊥ ∨ V = ⊤) :
    UnitaryDualEquivalent ⟨d, codeOfRep W π h⟩ ⟨d', codeOfRep W' π' h'⟩ ↔
      ∃ U : K ≃ₗᵢ[ℂ] K', ∀ g v, U (π g v) = π' g (U v) := by
  constructor
  · rintro ⟨U, hU⟩
    refine ⟨(W.trans U).trans W'.symm, fun g f ↦ ?_⟩
    have h1 : U (W (π g (W.symm (W f)))) = W' (π' g (W'.symm (U (W f)))) := hU g (W f)
    rw [W.symm_apply_apply] at h1
    change W'.symm (U (W (π g f))) = _
    rw [h1, W'.symm_apply_apply]
    rfl
  · rintro ⟨U, hU⟩
    refine ⟨(W.symm.trans U).trans W', fun g x ↦ ?_⟩
    change W' (U (W.symm (W (π g (W.symm x))))) = W' (π' g (W'.symm (W' (U (W.symm x)))))
    rw [W.symm_apply_apply, W'.symm_apply_apply, hU]

end CodeOfRep

/-- [The induced representation of the free group on two generators, on ℓ²(ℕ)](goal), for [an
irreducible representation of the free group of infinite rank](hyp:ρ). -/
noncomputable def inducedCode {d : Option ℕ} (ρ : GroupIrreducibleCode (FreeGroup ℕ) d) :
    GroupIrreducibleCode (FreeGroup Bool) none :=
  codeOfRep (inducedOutputEquiv d) (inducedRep ρ.action)
    (inducedRep_irreducible (ρ := ρ.action) ρ.property)

theorem inducedCode_apply {d : Option ℕ} (ρ : GroupIrreducibleCode (FreeGroup ℕ) d)
    (g : FreeGroup Bool) (x : FixedHilbert none) :
    ((inducedCode ρ).val g : BoundedOperator (FixedHilbert none)) x =
      inducedOutputEquiv d (inducedRep ρ.action g ((inducedOutputEquiv d).symm x)) := rfl

theorem measurable_inducedCode (d : Option ℕ) :
    Measurable (inducedCode : GroupIrreducibleCode (FreeGroup ℕ) d → _) := by
  have := separableSpace_gnsModel (GNSPositiveDimensionIndex d)
  refine measurable_groupIrreducibleCode fun g v ↦ ?_
  let _ : MeasurableSpace (lp (fun _ : ℤ ↦ FixedHilbert d) 2) := borel _
  have : BorelSpace (lp (fun _ : ℤ ↦ FixedHilbert d) 2) := ⟨rfl⟩
  let _ : MeasurableSpace (FixedHilbert none) := borel _
  have : BorelSpace (FixedHilbert none) := ⟨rfl⟩
  exact (inducedOutputEquiv d).continuous.measurable.comp
    (measurable_inducedRep (r := fun ρ : GroupIrreducibleCode (FreeGroup ℕ) d ↦ ρ.action)
      (fun g v ↦ measurable_groupIrreducibleCode_eval d g v) g _)

/-- [Induction preserves and reflects unitary equivalence](goal). -/
theorem unitaryDualEquivalent_inducedCode_iff (ρ σ : UnitaryDualCode (FreeGroup ℕ)) :
    UnitaryDualEquivalent ρ σ ↔
      UnitaryDualEquivalent ⟨none, inducedCode ρ.2⟩ ⟨none, inducedCode σ.2⟩ :=
  (inducedRep_equivalent_iff ρ.2.action σ.2.action).trans
    (codeOfRep_equivalent_iff (inducedOutputEquiv ρ.1) (inducedOutputEquiv σ.1) _ _).symm

/-- **Reduction to rank two**: [the unitary dual of the free group of infinite rank reduces to that
of the free group on two generators, by a map whose values have infinite dimension](goal). -/
theorem unitaryDual_exists_reduction_rankTwo :
    ∃ f : UnitaryDualCode (FreeGroup ℕ) → UnitaryDualCode (FreeGroup Bool), Measurable f ∧
      (∀ ρ, (f ρ).1 = none) ∧
        ∀ ρ σ, UnitaryDualEquivalent ρ σ ↔ UnitaryDualEquivalent (f ρ) (f σ) :=
  ⟨fun ρ ↦ ⟨none, inducedCode ρ.2⟩, measurable_unitaryDualCode_of_fibers fun d ↦
    (measurable_unitaryDualCode_mk none).comp (measurable_inducedCode d), fun _ ↦ rfl,
    unitaryDualEquivalent_inducedCode_iff⟩

/-! ### Free groups of rank at least two -/

/-- **Thomas's theorem on representation universality**: [the unitary dual of every countable group
G reduces to that of each countable free group of rank at least two, by a map whose values have
infinite dimension](goal). -/
theorem unitaryDual_exists_reduction_to_freeGroup (G : Type) [Group G] [Countable G] (α : Type)
    [Nontrivial α] :
    ∃ f : UnitaryDualCode G → UnitaryDualCode (FreeGroup α), Measurable f ∧
      (∀ ρ, (f ρ).1 = none) ∧
        ∀ ρ σ, UnitaryDualEquivalent ρ σ ↔ UnitaryDualEquivalent (f ρ) (f σ) := by
  classical
  obtain ⟨f, hf, -, hfQ⟩ := unitaryDual_exists_reduction_to_free G
  obtain ⟨g, hg, hdim, hgQ⟩ := unitaryDual_exists_reduction_rankTwo
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let p : FreeGroup α →* FreeGroup Bool := FreeGroup.map fun c ↦ decide (c = a)
  have hp : Function.Surjective p := FreeGroup.map_surjective fun c ↦ by
    cases c with
    | true => exact ⟨a, by simp⟩
    | false => exact ⟨b, by simp [hab.symm]⟩
  obtain ⟨h1, h2⟩ := UnitaryDualCode.measurable_pullback p hp
  exact ⟨UnitaryDualCode.pullback p hp ∘ g ∘ f, h1.comp (hg.comp hf), fun ρ ↦ hdim (f ρ),
    fun ρ σ ↦ (hfQ ρ σ).trans ((hgQ _ _).trans (h2 _ _))⟩

/-- [The unitary dual of every countable group G reduces to that of each countable free group of
rank at least two](goal). -/
theorem unitaryDual_borelReduces_freeGroup (G : Type) [Group G] [Countable G] (α : Type)
    [Nontrivial α] : BorelReduces (UnitaryDualEquivalent (G := G))
      (UnitaryDualEquivalent (G := FreeGroup α)) := by
  obtain ⟨f, hf, -, hfQ⟩ := unitaryDual_exists_reduction_to_freeGroup G α
  exact ⟨f, hf, hfQ⟩

/-- [The spectrum of every separable C*-algebra D reduces to the unitary dual of each countable free
group of rank at least two](goal). -/
theorem pureState_borelReduces_freeGroup (D : Type u) [NonUnitalCStarAlgebra D] [SeparableSpace D]
    [hM : MeasurableSpace (WeakDual ℂ D)] [hB : BorelSpace (WeakDual ℂ D)] (α : Type)
    [Nontrivial α] : BorelReduces (pureStateGNSEquivalent (A := D))
      (UnitaryDualEquivalent (G := FreeGroup α)) := by
  obtain rfl : hM = borel _ := hB.measurable_eq
  exact ((spectrumBorelEmbeds_freeCStar D).borelReduces.trans
    (pureState_borelReduces_unitaryDualEquivalent (ULift.{0} (FreeGroup ℕ)))).trans
      (unitaryDual_borelReduces_freeGroup (ULift.{0} (FreeGroup ℕ)) α)

/-- **Strict comparison for finite rank**: the unitary dual of [a countable amenable group
H](hyp:hH) [is strictly below the unitary dual of each countable free group of rank at least
two](goal). -/
theorem unitaryDual_strictBorelReduces_freeGroup {H : Type} [Group H] [Countable H]
    (hH : DiscreteGroupAmenable H) (α : Type) [Nontrivial α] :
    StrictBorelReduces (UnitaryDualEquivalent (G := H))
      (UnitaryDualEquivalent (G := FreeGroup α)) :=
  ⟨unitaryDual_borelReduces_freeGroup H α, fun h ↦ (unitaryDual_strictBorelReduces_free hH).2
    ((unitaryDual_borelReduces_freeGroup (FreeGroup ℕ) α).trans h)⟩

/-- [The same strict comparison for the irreducible representations of infinite
dimension](goal). -/
theorem unitaryDual_infinite_strictBorelReduces_freeGroup {H : Type} [Group H] [Countable H]
    (hH : DiscreteGroupAmenable H) (α : Type) [Nontrivial α] :
    StrictBorelReduces (UnitaryDualEquivalentInfinite H)
      (UnitaryDualEquivalentInfinite (FreeGroup α)) := by
  have h1 (G : Type) [Group G] [Countable G] : BorelReduces (UnitaryDualEquivalentInfinite G)
      (UnitaryDualEquivalentInfinite (FreeGroup α)) := by
    obtain ⟨f, hf, hdim, hfQ⟩ := unitaryDual_exists_reduction_to_freeGroup G α
    exact ⟨fun ρ ↦ ⟨f ρ, hdim ρ⟩, (hf.comp measurable_subtype_coe).subtype_mk,
      fun ρ σ ↦ hfQ _ _⟩
  exact ⟨h1 H, fun h ↦ (unitaryDual_infinite_strictBorelReduces_free hH).2
    ((h1 (FreeGroup ℕ)).trans h)⟩

/-- [The spectrum of a separable nuclear C*-algebra](hyp:hD) [is strictly below the unitary dual of
each countable free group of rank at least two](goal). -/
theorem nuclear_strictBorelReduces_unitaryDual_freeGroup (D : Type u) [NonUnitalCStarAlgebra D]
    [SeparableSpace D] [hM : MeasurableSpace (WeakDual ℂ D)] [hB : BorelSpace (WeakDual ℂ D)]
    (hD : HasUniqueCStarTensorNorm.{u, u} D) (α : Type) [Nontrivial α] :
    StrictBorelReduces (pureStateGNSEquivalent (A := D))
      (UnitaryDualEquivalent (G := FreeGroup α)) := by
  obtain rfl : hM = borel _ := hB.measurable_eq
  exact ⟨pureState_borelReduces_freeGroup D α, fun h ↦
    (nuclear_strictBorelReduces_freeGroup D hD).2
      ((pureState_borelReduces_freeGroup FreeCStar.{0} α).trans h)⟩

end Papers.DixmierSpectra260926319v2.Certificate
