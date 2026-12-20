module

public import Papers.LiminaryCharacterization20261113.Helpers.SuccessorSeparable
public import Papers.LiminaryCharacterization20261113.Helpers.WeightedSingleton

/-! # Survival of infinity in the successor realization derivative

Open component locality transports derivatives into the one-point compactification.
Cofinal surviving components obstruct local constancy at infinity until the final stage.
-/

public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Filter
open scoped Topology

-- @node: weightDerivative_isOpenEmbedding_preimage
/-- If [a map identifies its domain homeomorphically with an open subset of its target](hyp:hf),
[the derivative of the pulled-back weight at any ordinal stage equals the inverse
image of the target weight's derivative](goal). -/
lemma weightDerivative_isOpenEmbedding_preimage
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (w : X → ℕ∞) (f : Y → X) (hf : Topology.IsOpenEmbedding f) (α : Ordinal.{u}) :
    weightDerivative (w ∘ f) α = f ⁻¹' weightDerivative w α := by
  let e : Y ≃ₜ Set.range f := hf.isEmbedding.toHomeomorph
  have he : w ∘ f = (fun x : Set.range f ↦ w x.1) ∘ e := rfl
  rw [he, weightDerivative_homeomorph_preimage,
    weightDerivative_open_preimage _ _ hf.isOpen_range]
  rfl

-- @node: onePoint_component_derivative
/-- [The derivative of the weight restricted to one component at any ordinal stage
equals the inverse image of the full derivative under that component's inclusion
into the one-point compactification](goal). -/
lemma onePoint_component_derivative
    {Y : ℕ → Type u} [∀ n, TopologicalSpace (Y n)]
    (w : OnePoint (Σ n, Y n) → ℕ∞) (n : ℕ) (α : Ordinal.{u}) :
    weightDerivative (fun y : Y n ↦ w (↑(⟨n, y⟩ : Σ n, Y n))) α =
      (fun y : Y n ↦ (↑(⟨n, y⟩ : Σ n, Y n) : OnePoint (Σ n, Y n))) ⁻¹'
        weightDerivative w α := by
  exact weightDerivative_isOpenEmbedding_preimage w _
    (OnePoint.isOpenEmbedding_coe.comp Topology.IsOpenEmbedding.sigmaMk) α

-- @node: onePoint_infty_not_localConstancyLocus
/-- If [every component point has weight different from infinity](hyp:hneq) and
[infinitely many components contain a point of S](hyp:hS), [infinity is not a point
where the weight is locally constant on S](goal). -/
lemma onePoint_infty_not_localConstancyLocus
    {Y : ℕ → Type u} [∀ n, TopologicalSpace (Y n)]
    (w : OnePoint (Σ n, Y n) → ℕ∞) (S : Set (OnePoint (Σ n, Y n)))
    (hneq : ∀ n (y : Y n), w (↑(⟨n, y⟩ : Σ n, Y n)) ≠ w OnePoint.infty)
    (hS : ∃ᶠ n in cofinite, ∃ y : Y n,
      (↑(⟨n, y⟩ : Σ n, Y n) : OnePoint (Σ n, Y n)) ∈ S) :
    OnePoint.infty ∉ localConstancyLocus w S := by
  intro hloc
  obtain ⟨_, U, hU, hin, hc⟩ := (localConstancyLocus_iff w S OnePoint.infty).mp hloc
  have hevent := onePoint_sigma_eventually_whole_components (hU.mem_nhds hin)
  obtain ⟨n, ⟨y, hy⟩, hn⟩ := (hS.and_eventually hevent).exists
  exact hneq n y (hc _ ⟨hn y, hy⟩)

-- @node: onePoint_infty_mem_derivative
/-- If [every component point has weight different from infinity](hyp:hneq) and
[at each stage below α infinitely many components have a nonempty derivative](hyp:hsurvive),
[infinity belongs to the derivative at stage α](goal). -/
lemma onePoint_infty_mem_derivative
    {Y : ℕ → Type u} [∀ n, TopologicalSpace (Y n)]
    (w : OnePoint (Σ n, Y n) → ℕ∞) (α : Ordinal.{u})
    (hneq : ∀ n (y : Y n), w (↑(⟨n, y⟩ : Σ n, Y n)) ≠ w OnePoint.infty)
    (hsurvive : ∀ γ < α, ∃ᶠ n in cofinite,
      (weightDerivative (fun y : Y n ↦ w (↑(⟨n, y⟩ : Σ n, Y n))) γ).Nonempty) :
    OnePoint.infty ∈ weightDerivative w α := by
  suffices h : ∀ δ : Ordinal.{u}, δ ≤ α → OnePoint.infty ∈ weightDerivative w δ from
    h α le_rfl
  intro δ
  induction δ using Ordinal.limitRecOn with
  | zero => intro _; rw [weightDerivative_zero]; exact mem_univ _
  | add_one δ ih =>
    intro hδ
    rw [weightDerivative_succ]
    refine ⟨ih ((lt_add_one δ).le.trans hδ), ?_⟩
    apply onePoint_infty_not_localConstancyLocus w _ hneq
    apply (hsurvive δ (lt_of_lt_of_le (lt_add_one δ) hδ)).mono
    rintro n ⟨y, hy⟩
    exact ⟨y, by simpa only [onePoint_component_derivative, mem_preimage] using hy⟩
  | limit δ hδ ih =>
    intro hδα
    rw [weightDerivative_limit w δ hδ]
    exact mem_iInter.mpr fun γ ↦ ih γ.1 γ.2 (γ.2.le.trans hδα)

-- @node: onePoint_singleton_derivative
/-- If [all component weights differ from the weight at infinity](hyp:hneq),
[infinitely many component derivatives survive at each stage below α](hyp:hsurvive),
and [every component derivative is empty at α](hyp:hexhaust), [the full derivative
at α consists exactly of infinity](goal). -/
lemma onePoint_singleton_derivative
    {Y : ℕ → Type u} [∀ n, TopologicalSpace (Y n)]
    (w : OnePoint (Σ n, Y n) → ℕ∞) (α : Ordinal.{u})
    (hneq : ∀ n (y : Y n), w (↑(⟨n, y⟩ : Σ n, Y n)) ≠ w OnePoint.infty)
    (hsurvive : ∀ γ < α, ∃ᶠ n in cofinite,
      (weightDerivative (fun y : Y n ↦ w (↑(⟨n, y⟩ : Σ n, Y n))) γ).Nonempty)
    (hexhaust : ∀ n,
      weightDerivative (fun y : Y n ↦ w (↑(⟨n, y⟩ : Σ n, Y n))) α = ∅) :
    weightDerivative w α = {OnePoint.infty} := by
  apply Set.Subset.antisymm
  · intro x hx
    induction x using OnePoint.rec with
    | infty => exact mem_singleton _
    | coe z =>
      have hz : z.2 ∈ weightDerivative
          (fun y : Y z.1 ↦ w (↑(⟨z.1, y⟩ : Σ n, Y n))) α := by
        rwa [onePoint_component_derivative]
      rw [hexhaust z.1] at hz
      exact False.elim hz
  · exact singleton_subset_iff.mpr (onePoint_infty_mem_derivative w α hneq hsurvive)

-- @node: cofinalChoice_eventually_le
/-- Given [nondecreasing sequences of earlier ordinals whose successor heights are
cofinal at each positive countable stage](hyp:hβ), if [α is positive](hyp:hpos),
[α is countable](hyp:hα), and [γ is below α](hyp:hγ), [all but finitely many terms
of the sequence chosen at α are at least γ](goal). -/
lemma cofinalChoice_eventually_le (β : Ordinal.{1} → ℕ → Ordinal.{1})
    (hβ : CofinalChoice β) {α γ : Ordinal.{1}}
    (hpos : 0 < α) (hα : α < omegaOne) (hγ : γ < α) :
    ∀ᶠ n in cofinite, γ ≤ β α n := by
  have hsup : γ < ⨆ n, β α n + 1 := by rwa [(hβ α hpos hα).2.2]
  obtain ⟨N, hN⟩ := Ordinal.lt_iSup_iff.mp hsup
  have hN' : γ ≤ β α N := Order.lt_succ_iff.mp hN
  rw [Nat.cofinite_eq_atTop]
  exact eventually_atTop.mpr ⟨N, fun n hn ↦ hN'.trans ((hβ α hpos hα).1 hn)⟩

-- @node: onePoint_singleton_derivative_of_cofinal_components
/-- Given [nondecreasing sequences of earlier ordinals with cofinal successor heights](hyp:hβ),
[a positive stage α](hyp:hpos) that [is countable](hyp:hα), and
[a chosen point in each component](hyp:p), suppose [every component weight differs
from the weight at infinity](hyp:hneq) and [each component's derivative at its chosen
earlier stage consists exactly of its chosen point](hyp:hlast). Then [the full derivative
at α consists exactly of infinity](goal). -/
lemma onePoint_singleton_derivative_of_cofinal_components
    {Y : ℕ → Type 1} [∀ n, TopologicalSpace (Y n)]
    (w : OnePoint (Σ n, Y n) → ℕ∞)
    (β : Ordinal.{1} → ℕ → Ordinal.{1}) (hβ : CofinalChoice β)
    {α : Ordinal.{1}} (hpos : 0 < α) (hα : α < omegaOne) (p : ∀ n, Y n)
    (hneq : ∀ n (y : Y n), w (↑(⟨n, y⟩ : Σ n, Y n)) ≠ w OnePoint.infty)
    (hlast : ∀ n, weightDerivative
      (fun y : Y n ↦ w (↑(⟨n, y⟩ : Σ n, Y n))) (β α n) = {p n}) :
    weightDerivative w α = {OnePoint.infty} := by
  apply onePoint_singleton_derivative w α hneq
  · intro γ hγ
    apply (cofinalChoice_eventually_le β hβ hpos hα hγ).frequently.mono
    intro n hn
    refine ⟨p n, weightDerivative_antitone _ hn ?_⟩
    rw [hlast n]
    exact mem_singleton _
  · intro n
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hle : β α n + 1 ≤ α := Order.succ_le_iff.mpr ((hβ α hpos hα).2.1 n)
    have hmem := weightDerivative_antitone
      (fun y : Y n ↦ w (↑(⟨n, y⟩ : Σ n, Y n))) hle hy
    rw [weightDerivative_succ_eq_empty_of_singleton _ _ _ (hlast n)] at hmem
    exact hmem

/-- Suppose [the homeomorphism sends x to infinity](hyp:he), and take
[nondecreasing sequences of earlier ordinals with cofinal successor heights](hyp:hβ),
[a positive stage α](hyp:hpos) that [is countable](hyp:hα), and
[a chosen point in each component](hyp:p). If [the transported weight at every component
point differs from its value at infinity](hyp:hneq) and [each transported component
derivative at its chosen earlier stage consists exactly of its chosen point](hyp:hlast),
[the derivative of the original weight at α consists exactly of x](goal). -/
-- @node: weightDerivative_singleton_of_cofinal_components
lemma weightDerivative_singleton_of_cofinal_components
    {X : Type 1} [TopologicalSpace X]
    {Y : ℕ → Type 1} [∀ n, TopologicalSpace (Y n)]
    (w : X → ℕ∞) (e : X ≃ₜ OnePoint (Σ n, Y n)) (x : X)
    (he : e x = OnePoint.infty)
    (β : Ordinal.{1} → ℕ → Ordinal.{1}) (hβ : CofinalChoice β)
    {α : Ordinal.{1}} (hpos : 0 < α) (hα : α < omegaOne) (p : ∀ n, Y n)
    (hneq : ∀ n (y : Y n),
      w (e.symm (↑(⟨n, y⟩ : Σ n, Y n))) ≠ w (e.symm OnePoint.infty))
    (hlast : ∀ n, weightDerivative
      (fun y : Y n ↦ w (e.symm (↑(⟨n, y⟩ : Σ n, Y n)))) (β α n) = {p n}) :
    weightDerivative w α = {x} := by
  have hD := onePoint_singleton_derivative_of_cofinal_components
    (w ∘ e.symm) β hβ hpos hα p hneq hlast
  rw [weightDerivative_homeomorph_preimage] at hD
  ext t
  constructor
  · intro ht
    have ht' : e t ∈ e.symm ⁻¹' weightDerivative w α := by
      simpa only [mem_preimage, e.symm_apply_apply] using ht
    rw [hD, mem_singleton_iff] at ht'
    exact mem_singleton_iff.mpr (e.injective (ht'.trans he.symm))
  · intro ht
    have hx' : e x ∈ e.symm ⁻¹' weightDerivative w α := by
      rw [hD, he]
      exact mem_singleton _
    have hx : x ∈ weightDerivative w α := by
      simpa only [mem_preimage, e.symm_apply_apply] using hx'
    rcases mem_singleton_iff.mp ht with rfl
    exact hx

end Papers.LiminaryCharacterization20261113

