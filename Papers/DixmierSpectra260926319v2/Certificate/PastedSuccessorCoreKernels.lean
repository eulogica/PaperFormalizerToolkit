module

public import Papers.DixmierSpectra260926319v2.Certificate.SuccessorCoreKernels

/-!
# Bernoulli samplers on the pasted successor cores

The active sampler takes values in the increment. Its inclusion into the
new core is transported by the pasted Borel representative lift. On each
sample, the quotient map therefore acts by the increment equivalence.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory Set

variable {X Y T : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y] [MeasurableSpace T]

/-- Include the active increment sampler into the union of the old core and
the increment, keeping its representatives. -/
def includeIncrementSampler (P : BorelQuotientPresentation X)
    (H : Set (Quotient P.relation)) {M : Set (Quotient P.relation)}
    (κ : T × (ℕ → Bool) → (P.quotientMap ⁻¹' M : Set X)) :
    T × (ℕ → Bool) → (P.quotientMap ⁻¹' (H ∪ M) : Set X) :=
  fun z ↦ ⟨(κ z).val, Or.inr (κ z).property⟩

theorem measurable_includeIncrementSampler (P : BorelQuotientPresentation X)
    (H : Set (Quotient P.relation)) {M : Set (Quotient P.relation)}
    (κ : T × (ℕ → Bool) → (P.quotientMap ⁻¹' M : Set X)) (hκ : Measurable κ) :
    Measurable (includeIncrementSampler P H κ) :=
  (measurable_subtype_coe.comp hκ).subtype_mk

theorem includeIncrementSampler_reduces (P : BorelQuotientPresentation X)
    (H : Set (Quotient P.relation)) {M : Set (Quotient P.relation)}
    (κ : T × (ℕ → Bool) → (P.quotientMap ⁻¹' M : Set X))
    (hReduce : ∀ t a b, pieceQuotientMap P M (κ (t, a)) = pieceQuotientMap P M (κ (t, b)) ↔
      beckerKechrisE0 a b) (t : T) (a b : ℕ → Bool) :
    pieceQuotientMap P (H ∪ M) (includeIncrementSampler P H κ (t, a)) =
      pieceQuotientMap P (H ∪ M) (includeIncrementSampler P H κ (t, b)) ↔
      beckerKechrisE0 a b := by
  constructor
  · intro h
    have hVal := congrArg (fun q : (H ∪ M : Set (Quotient P.relation)) => q.val) h
    exact (hReduce t a b).mp (Subtype.ext hVal)
  · intro h
    exact Subtype.ext (congrArg (fun q : M => q.val) ((hReduce t a b).mpr h))

namespace ClasswiseBorelPieceEquivalence

variable {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  {H M : Set (Quotient P.relation)} {K N : Set (Quotient R.relation)}
  (hH : MeasurableSet H) (hK : MeasurableSet K)
  (hHM : Disjoint H M) (hKN : Disjoint K N)
  (e : ClasswiseBorelPieceEquivalence P R H K) (f : ClasswiseBorelPieceEquivalence P R M N)
  (κ : T × (ℕ → Bool) → (P.quotientMap ⁻¹' M : Set X))

/-- The receiving sampler is the active sampler followed by the pasted
forward lift on the new cores. -/
noncomputable def pasteIncrementSampler :
    T × (ℕ → Bool) → (R.quotientMap ⁻¹' (K ∪ N) : Set Y) :=
  (paste hH hK hHM hKN e f).forwardLift ∘ includeIncrementSampler P H κ

theorem measurable_pasteIncrementSampler (hκ : Measurable κ) :
    Measurable (pasteIncrementSampler hH hK hHM hKN e f κ) :=
  (paste hH hK hHM hKN e f).measurable_forwardLift.comp
    (measurable_includeIncrementSampler P H κ hκ)

/-- The quotient of each receiving sample is the image of the active
increment sample under the increment equivalence. -/
theorem pasteIncrementSampler_quotient (z : T × (ℕ → Bool)) :
    pieceQuotientMap R (K ∪ N) (pasteIncrementSampler hH hK hHM hKN e f κ z) =
      ⟨(f.quotientEquiv (pieceQuotientMap P M (κ z))).val,
        Or.inr (f.quotientEquiv (pieceQuotientMap P M (κ z))).property⟩ :=
  ((paste hH hK hHM hKN e f).forward_commutes (includeIncrementSampler P H κ z)).trans
    (paste_quotientEquiv_right hH hK hHM hKN e f (pieceQuotientMap P M (κ z)))

theorem pasteIncrementSampler_mem_increment (z : T × (ℕ → Bool)) :
    R.quotientMap (pasteIncrementSampler hH hK hHM hKN e f κ z).val ∈ N := by
  have hVal : R.quotientMap (pasteIncrementSampler hH hK hHM hKN e f κ z).val =
      (f.quotientEquiv (pieceQuotientMap P M (κ z))).val :=
    congrArg Subtype.val (pasteIncrementSampler_quotient hH hK hHM hKN e f κ z)
  exact hVal.symm ▸ (f.quotientEquiv (pieceQuotientMap P M (κ z))).property

theorem pasteIncrementSampler_reduces
    (hReduce : ∀ t a b, pieceQuotientMap P M (κ (t, a)) = pieceQuotientMap P M (κ (t, b)) ↔
      beckerKechrisE0 a b) (t : T) (a b : ℕ → Bool) :
    pieceQuotientMap R (K ∪ N) (pasteIncrementSampler hH hK hHM hKN e f κ (t, a)) =
      pieceQuotientMap R (K ∪ N) (pasteIncrementSampler hH hK hHM hKN e f κ (t, b)) ↔
      beckerKechrisE0 a b :=
  (paste hH hK hHM hKN e f).transfer_cantorFiber_reduces (includeIncrementSampler P H κ)
    (includeIncrementSampler_reduces P H κ hReduce) t a b

theorem map_pasteIncrementSampler_coreCantorLaw (hκ : Measurable κ) (t : T) :
    (coreCantorLaw P (H ∪ M) (includeIncrementSampler P H κ) t).map
        (paste hH hK hHM hKN e f).quotientEquiv =
      coreCantorLaw R (K ∪ N) (pasteIncrementSampler hH hK hHM hKN e f κ) t :=
  (paste hH hK hHM hKN e f).map_coreCantorLaw (includeIncrementSampler P H κ)
    (measurable_includeIncrementSampler P H κ hκ) t

theorem pasteIncrementSampler_coreCantorLaw_image (hκ : Measurable κ) (t : T)
    {B : Set (H ∪ M : Set (Quotient P.relation))} (hB : MeasurableSet B) :
    coreCantorLaw R (K ∪ N) (pasteIncrementSampler hH hK hHM hKN e f κ) t
        ((paste hH hK hHM hKN e f).quotientEquiv '' B) =
      coreCantorLaw P (H ∪ M) (includeIncrementSampler P H κ) t B :=
  (paste hH hK hHM hKN e f).coreCantorLaw_image (includeIncrementSampler P H κ)
    (measurable_includeIncrementSampler P H κ hκ) t hB

/-- Old-label preservation on the increment gives the support conditions
for range absorption on both sides. -/
theorem pasteIncrementSampler_ae_oldLabel (hκ : Measurable κ)
    {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (c₀ : (Hᶜ : Set (Quotient P.relation)) → S) (hc₀ : Measurable c₀)
    (c₁ : (Kᶜ : Set (Quotient R.relation)) → S) (hc₁ : Measurable c₁)
    (r : T → S)
    (hSamples : ∀ t a, ∃ hp : P.quotientMap (κ (t, a)).val ∈ Hᶜ,
      c₀ ⟨P.quotientMap (κ (t, a)).val, hp⟩ = r t)
    (hLabels : ∀ (p : M) (hp : p.val ∈ Hᶜ) (hq : (f.quotientEquiv p).val ∈ Kᶜ),
      c₁ ⟨(f.quotientEquiv p).val, hq⟩ = c₀ ⟨p.val, hp⟩)
    (t : T) :
    (∀ᵐ p ∂coreCantorLaw P (H ∪ M) (includeIncrementSampler P H κ) t,
      ∃ hp : p.val ∈ Hᶜ, c₀ ⟨p.val, hp⟩ = r t) ∧
    (∀ᵐ q ∂coreCantorLaw R (K ∪ N) (pasteIncrementSampler hH hK hHM hKN e f κ) t,
      ∃ hq : q.val ∈ Kᶜ, c₁ ⟨q.val, hq⟩ = r t) := by
  constructor
  · exact coreCantorLaw_ae_oldLabel P hH c₀ hc₀ r (includeIncrementSampler P H κ)
      (measurable_includeIncrementSampler P H κ hκ) hSamples t
  · refine coreCantorLaw_ae_oldLabel R hK c₁ hc₁ r (pasteIncrementSampler hH hK hHM hKN e f κ)
      (measurable_pasteIncrementSampler hH hK hHM hKN e f κ hκ) ?_ t
    intro u a
    let p := pieceQuotientMap P M (κ (u, a))
    obtain ⟨hp, hLabel⟩ := hSamples u a
    have hq : (f.quotientEquiv p).val ∈ Kᶜ :=
      fun hk => Set.disjoint_left.mp hKN hk (f.quotientEquiv p).property
    have hVal : R.quotientMap (pasteIncrementSampler hH hK hHM hKN e f κ (u, a)).val =
        (f.quotientEquiv p).val :=
      congrArg Subtype.val (pasteIncrementSampler_quotient hH hK hHM hKN e f κ (u, a))
    refine ⟨hVal.symm ▸ hq, ?_⟩
    calc
      _ = c₁ ⟨(f.quotientEquiv p).val, hq⟩ := congrArg c₁ (Subtype.ext hVal)
      _ = c₀ ⟨p.val, hp⟩ := hLabels p hp hq
      _ = r u := hLabel

end ClasswiseBorelPieceEquivalence
end Papers.DixmierSpectra260926319v2.Certificate
