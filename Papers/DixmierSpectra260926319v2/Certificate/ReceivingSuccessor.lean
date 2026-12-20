module

public import Papers.DixmierSpectra260926319v2.Certificate.ReceivingResidualReservoir
public import Papers.DixmierSpectra260926319v2.Certificate.SuccessorIncrementImage

/-!
# Constructing the receiving successor from its old reservoir

The two fixed-bit copies of the old reservoir reserve a disjoint place
for the active increment and for the entire refined label space. The
new core pastes the old core equivalence to the increment embedding.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

local notation "P₀" => parametrizedEventualEqualityPresentation

variable {X Y S T : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace S] [StandardBorelSpace S]
  [MeasurableSpace T] [StandardBorelSpace T]

/-- Split the old receiving reservoir, add the labeled active increment
to the receiving core, and reparameterize the unused copy inside the
actual new residual. -/
theorem receivingSuccessor_from_labeled_increment
    (P : BorelQuotientPresentation X) (R : BorelQuotientPresentation Y)
    {H M : Set (Quotient P.relation)} {K : Set (Quotient R.relation)}
    (hH : MeasurableSet H) (hM : MeasurableSet M) (hK : MeasurableSet K)
    (hHM : Disjoint H M) (old : ClasswiseBorelPieceEquivalence P R H K) :
    letI : StandardBorelSpace (P.quotientMap ⁻¹' M : Set X) :=
      (P.measurable_quotientMap hM).standardBorel
    ∀ (c : Quotient (P.restrict (P.measurable_quotientMap hM)).relation ≃ᵐ M)
      (hc : ∀ x, c ((P.restrict (P.measurable_quotientMap hM)).quotientMap x) =
        pieceQuotientMap P M x)
      (I : ClasswiseBorelEmbedding (P.restrict (P.measurable_quotientMap hM)) (P₀ T))
      (activeLabel : M → T)
      (hI : ∀ q, parametrizedE0Label T (I.map q) = activeLabel (c q))
      (oldLabel : (Kᶜ : Set (Quotient R.relation)) → T) (hOldLabel : Measurable oldLabel)
      (V : ClasswiseBorelEmbedding (P₀ T) R) (hVOut : ∀ q, V.map q ∉ K)
      (hVLabel : ∀ q, oldLabel ⟨V.map q, hVOut q⟩ = parametrizedE0Label T q)
      (r : S → T) (s : T → S) (hr : Measurable r) (hs : Measurable s)
      (hSection : Function.RightInverse s r),
    ∃ N : Set (Quotient R.relation), MeasurableSet N ∧ N ⊆ range V.map ∧
      ∃ (hKN : Disjoint K N) (f : ClasswiseBorelPieceEquivalence P R M N),
        (∀ q : M, oldLabel ⟨(f.quotientEquiv q).val, fun h =>
          Set.disjoint_left.mp hKN h (f.quotientEquiv q).property⟩ = activeLabel q) ∧
        ∃ e : ClasswiseBorelPieceEquivalence P R (H ∪ M) (K ∪ N),
          (∀ q : H, e.quotientEquiv ⟨q.val, Or.inl q.property⟩ =
            ⟨(old.quotientEquiv q).val, Or.inl (old.quotientEquiv q).property⟩) ∧
          (∀ q : M, e.quotientEquiv ⟨q.val, Or.inr q.property⟩ =
            ⟨(f.quotientEquiv q).val, Or.inr (f.quotientEquiv q).property⟩) ∧
          ∃ (W' : ClasswiseBorelEmbedding (P₀ S) R)
            (newLabel : ((K ∪ N)ᶜ : Set (Quotient R.relation)) → S),
            range W'.map ⊆ range V.map ∧ Measurable newLabel ∧
            (∀ y : ((K ∪ N)ᶜ : Set (Quotient R.relation)),
              r (newLabel y) = oldLabel ⟨y.val, fun h => y.property (Or.inl h)⟩) ∧
            (∀ y : ((K ∪ N)ᶜ : Set (Quotient R.relation)), y.val ∉ range W'.map →
              newLabel y = s (oldLabel ⟨y.val, fun h => y.property (Or.inl h)⟩)) ∧
            (∃ hOutside : ∀ q, W'.map q ∉ K ∪ N,
              ∀ q, newLabel ⟨W'.map q, hOutside q⟩ = parametrizedE0Label S q) ∧
            ∃ j : S → ((K ∪ N)ᶜ : Set (Quotient R.relation)),
              Measurable j ∧ Function.RightInverse j newLabel ∧
                ∀ t, (j t).val ∈ range W'.map := by
  letI : StandardBorelSpace (P.quotientMap ⁻¹' M : Set X) :=
    (P.measurable_quotientMap hM).standardBorel
  intro c hc I activeLabel hI oldLabel hOldLabel V hVOut hVLabel r s hr hs hSection
  obtain ⟨F₀, F₁, hSplit, hLabel₀, hLabel₁⟩ := parametrizedEventualEquality_two_reservoirs T
  let E := (V.comp F₀).comp I
  let W := V.comp F₁
  let N := range E.map
  have hN : MeasurableSet N := E.map_embedding.measurableSet_range
  have hInOldReservoir : N ⊆ range V.map := by
    rintro _ ⟨x, rfl⟩
    exact ⟨F₀.map (I.map x), rfl⟩
  have hKN : Disjoint K N := Set.disjoint_left.mpr (by
    intro q hKq hNq
    obtain ⟨u, hu⟩ := hInOldReservoir hNq
    exact hVOut u (hu.symm ▸ hKq))
  have hNW : Disjoint N (range W.map) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx⟩ ⟨y, hy⟩
    have hEq : F₀.map (I.map x) = F₁.map y :=
      V.map_embedding.injective (hx.trans hy.symm)
    exact Set.disjoint_left.mp hSplit ⟨I.map x, rfl⟩ ⟨y, hEq.symm⟩
  have hOutside (q : Quotient (P₀ T).relation) : W.map q ∉ K ∪ N := by
    rintro (h | h)
    · exact hVOut (F₁.map q) h
    · exact Set.disjoint_left.mp hNW h ⟨q, rfl⟩
  have hWLabel (q : Quotient (P₀ T).relation) :
      oldLabel ⟨W.map q, fun h => hOutside q (Or.inl h)⟩ = parametrizedE0Label T q :=
    (hVLabel (F₁.map q)).trans (hLabel₁ q)
  let f := ClasswiseBorelPieceEquivalence.ofRestrictedEmbedding hM c hc E
  have hIncrementLabel (q : M) :
      oldLabel ⟨(f.quotientEquiv q).val, fun h =>
        Set.disjoint_left.mp hKN h (f.quotientEquiv q).property⟩ = activeLabel q := by
    have hEq : (⟨(f.quotientEquiv q).val, fun h =>
        Set.disjoint_left.mp hKN h (f.quotientEquiv q).property⟩ : (Kᶜ : Set (Quotient R.relation))) =
        ⟨V.map (F₀.map (I.map (c.symm q))), hVOut _⟩ :=
      Subtype.ext (ClasswiseBorelPieceEquivalence.ofRestrictedEmbedding_quotientEquiv_val hM c hc E q)
    rw [hEq, hVLabel, hLabel₀, hI, MeasurableEquiv.apply_symm_apply]
  let e := ClasswiseBorelPieceEquivalence.paste hH hK hHM hKN old f
  obtain ⟨W', newLabel, hRange, hMeas, hFactor, hOff, hOn, j, hj, hjRight, hjRange⟩ :=
    receivingResidualReservoir R (K := K) (L := K ∪ N) subset_union_left (hK.union hN)
      oldLabel hOldLabel r s hr hs hSection W hOutside hWLabel
  have hWSub : range W'.map ⊆ range V.map := by
    rw [hRange]
    rintro _ ⟨q, rfl⟩
    exact ⟨F₁.map q, rfl⟩
  exact ⟨N, hN, hInOldReservoir, hKN, f, hIncrementLabel, e,
    ClasswiseBorelPieceEquivalence.paste_quotientEquiv_left hH hK hHM hKN old f,
    ClasswiseBorelPieceEquivalence.paste_quotientEquiv_right hH hK hHM hKN old f,
    W', newLabel, hWSub, hMeas, hFactor, hOff, hOn, j, hj, hjRight, hjRange⟩

end Papers.DixmierSpectra260926319v2.Certificate
