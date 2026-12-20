module

public import Papers.DixmierSpectra260926319v2.PaperCantorBernsteinLifts
public import Mathlib.Logic.Equiv.Set

/-!
# Classwise equivalence on unions of disjoint Borel quotient pieces

The successor core equivalence agrees with the old equivalence on the
old cores and with the increment equivalence on the disjoint new pieces.
Both representative lifts are pasted on saturated Borel pieces.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

section Union

variable {α : Type*} [MeasurableSpace α] {A B : Set α}

private noncomputable def unionSum (hA : MeasurableSet A) (hd : Disjoint A B) :
    (A ∪ B : Set α) ≃ᵐ A ⊕ B := by
  classical
  refine { toEquiv := Equiv.Set.union hd, measurable_toFun := ?_, measurable_invFun := ?_ }
  · change Measurable (fun x : (A ∪ B : Set α) =>
      if hx : x.val ∈ A then Sum.inl (⟨x.val, hx⟩ : A)
      else Sum.inr (⟨x.val, x.property.resolve_left hx⟩ : B))
    let S : Set (↑(A ∪ B) : Type _) := Subtype.val ⁻¹' A
    have hS : MeasurableSet S := hA.preimage measurable_subtype_coe
    let f (x : S) : A ⊕ B := Sum.inl ⟨x.val.val, x.property⟩
    let g (x : (Sᶜ : Set ↑(A ∪ B))) : A ⊕ B :=
      Sum.inr ⟨x.val.val, x.val.property.resolve_left x.property⟩
    have hf : Measurable f :=
      measurable_inl.comp ((measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk)
    have hg : Measurable g :=
      measurable_inr.comp ((measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk)
    exact Measurable.dite hf hg hS
  · change Measurable (Sum.elim (fun a : A => (⟨a.val, Or.inl a.property⟩ : (A ∪ B : Set α)))
        (fun b : B => (⟨b.val, Or.inr b.property⟩ : (A ∪ B : Set α))))
    exact measurable_subtype_coe.subtype_mk.sumElim measurable_subtype_coe.subtype_mk

private theorem unionSum_left (hA : MeasurableSet A) (hd : Disjoint A B)
    (x : (A ∪ B : Set α)) (hx : x.val ∈ A) :
    unionSum hA hd x = Sum.inl ⟨x.val, hx⟩ := by
  classical
  exact Equiv.Set.union_apply_left hd hx

private theorem unionSum_right (hA : MeasurableSet A) (hd : Disjoint A B)
    (x : (A ∪ B : Set α)) (hx : x.val ∈ B) :
    unionSum hA hd x = Sum.inr ⟨x.val, hx⟩ := by
  classical
  exact Equiv.Set.union_apply_right hd hx

private theorem unionSum_symm_inl (hA : MeasurableSet A) (hd : Disjoint A B) (a : A) :
    (unionSum hA hd).symm (Sum.inl a) = ⟨a.val, Or.inl a.property⟩ := rfl

private theorem unionSum_symm_inr (hA : MeasurableSet A) (hd : Disjoint A B) (b : B) :
    (unionSum hA hd).symm (Sum.inr b) = ⟨b.val, Or.inr b.property⟩ := rfl

end Union

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y]

/-- The quotient map with domain and codomain restricted to a quotient piece. -/
def pieceQuotientMap (P : BorelQuotientPresentation X) (H : Set (Quotient P.relation))
    (x : (P.quotientMap ⁻¹' H : Set X)) : H :=
  ⟨P.quotientMap x.val, x.property⟩

/-- A measurable equivalence of quotient pieces with Borel lifts on their
saturated representative spaces. -/
structure ClasswiseBorelPieceEquivalence
    (P : BorelQuotientPresentation X) (R : BorelQuotientPresentation Y)
    (H : Set (Quotient P.relation)) (K : Set (Quotient R.relation)) where
  quotientEquiv : H ≃ᵐ K
  forwardLift : (P.quotientMap ⁻¹' H : Set X) → (R.quotientMap ⁻¹' K : Set Y)
  measurable_forwardLift : Measurable forwardLift
  forward_commutes : ∀ x, pieceQuotientMap R K (forwardLift x) =
    quotientEquiv (pieceQuotientMap P H x)
  inverseLift : (R.quotientMap ⁻¹' K : Set Y) → (P.quotientMap ⁻¹' H : Set X)
  measurable_inverseLift : Measurable inverseLift
  inverse_commutes : ∀ y, pieceQuotientMap P H (inverseLift y) =
    quotientEquiv.symm (pieceQuotientMap R K y)

namespace ClasswiseBorelPieceEquivalence

variable {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  {H M : Set (Quotient P.relation)} {K N : Set (Quotient R.relation)}

/-- Reverse a classwise equivalence by exchanging the two lifts. -/
def symm (e : ClasswiseBorelPieceEquivalence P R H K) :
    ClasswiseBorelPieceEquivalence R P K H where
  quotientEquiv := e.quotientEquiv.symm
  forwardLift := e.inverseLift
  measurable_forwardLift := e.measurable_inverseLift
  forward_commutes := e.inverse_commutes
  inverseLift := e.forwardLift
  measurable_inverseLift := e.measurable_forwardLift
  inverse_commutes := e.forward_commutes

private theorem disjoint_preimages (P : BorelQuotientPresentation X)
    {A B : Set (Quotient P.relation)} (hd : Disjoint A B) :
    Disjoint (P.quotientMap ⁻¹' A) (P.quotientMap ⁻¹' B) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact Set.disjoint_left.mp hd
    (show P.quotientMap x ∈ A from hx) (show P.quotientMap x ∈ B from hy)

private noncomputable def splitReps (P : BorelQuotientPresentation X)
    {A B : Set (Quotient P.relation)} (hA : MeasurableSet A) (hd : Disjoint A B) :
    (P.quotientMap ⁻¹' (A ∪ B) : Set X) ≃ᵐ
      (P.quotientMap ⁻¹' A : Set X) ⊕ (P.quotientMap ⁻¹' B : Set X) :=
  unionSum (hA.preimage P.measurable_quotientMap) (disjoint_preimages P hd)

private theorem split_pieceQuotientMap (P : BorelQuotientPresentation X)
    {A B : Set (Quotient P.relation)} (hA : MeasurableSet A) (hd : Disjoint A B)
    (x : (P.quotientMap ⁻¹' (A ∪ B) : Set X)) :
    unionSum hA hd (pieceQuotientMap P (A ∪ B) x) =
      Sum.map (pieceQuotientMap P A) (pieceQuotientMap P B) (splitReps P hA hd x) := by
  rcases x.property with hx | hx
  · have hQ : (pieceQuotientMap P (A ∪ B) x).val ∈ A := hx
    have hX : x.val ∈ P.quotientMap ⁻¹' A := hx
    rw [unionSum_left hA hd _ hQ]
    have hSplit : splitReps P hA hd x = Sum.inl ⟨x.val, hX⟩ :=
      unionSum_left (hA.preimage P.measurable_quotientMap) (disjoint_preimages P hd) x hX
    rw [hSplit] <;> rfl
  · have hQ : (pieceQuotientMap P (A ∪ B) x).val ∈ B := hx
    have hX : x.val ∈ P.quotientMap ⁻¹' B := hx
    rw [unionSum_right hA hd _ hQ]
    have hSplit : splitReps P hA hd x = Sum.inr ⟨x.val, hX⟩ :=
      unionSum_right (hA.preimage P.measurable_quotientMap) (disjoint_preimages P hd) x hX
    rw [hSplit] <;> rfl

variable (hH : MeasurableSet H) (hK : MeasurableSet K)
  (hHM : Disjoint H M) (hKN : Disjoint K N)
  (e : ClasswiseBorelPieceEquivalence P R H K) (f : ClasswiseBorelPieceEquivalence P R M N)

private noncomputable def pasteEquiv : (H ∪ M : Set (Quotient P.relation)) ≃ᵐ
    (K ∪ N : Set (Quotient R.relation)) :=
  (unionSum hH hHM).trans ((e.quotientEquiv.sumCongr f.quotientEquiv).trans (unionSum hK hKN).symm)

private noncomputable def pasteLift (x : (P.quotientMap ⁻¹' (H ∪ M) : Set X)) :
    (R.quotientMap ⁻¹' (K ∪ N) : Set Y) :=
  (splitReps R hK hKN).symm (Sum.map e.forwardLift f.forwardLift (splitReps P hH hHM x))

private theorem measurable_pasteLift : Measurable (pasteLift hH hK hHM hKN e f) :=
  (splitReps R hK hKN).symm.measurable.comp
    ((e.measurable_forwardLift.sumMap f.measurable_forwardLift).comp (splitReps P hH hHM).measurable)

private theorem pasteLift_commutes (x : (P.quotientMap ⁻¹' (H ∪ M) : Set X)) :
    pieceQuotientMap R (K ∪ N) (pasteLift hH hK hHM hKN e f x) =
      pasteEquiv hH hK hHM hKN e f (pieceQuotientMap P (H ∪ M) x) := by
  apply (unionSum hK hKN).injective
  change unionSum hK hKN (pieceQuotientMap R (K ∪ N) (pasteLift hH hK hHM hKN e f x)) =
    unionSum hK hKN ((unionSum hK hKN).symm
      ((e.quotientEquiv.sumCongr f.quotientEquiv) (unionSum hH hHM (pieceQuotientMap P (H ∪ M) x))))
  rw [MeasurableEquiv.apply_symm_apply, split_pieceQuotientMap R, split_pieceQuotientMap P]
  unfold pasteLift
  rw [MeasurableEquiv.apply_symm_apply]
  cases splitReps P hH hHM x with
  | inl a => exact congrArg Sum.inl (e.forward_commutes a)
  | inr b => exact congrArg Sum.inr (f.forward_commutes b)

/-- Paste two classwise equivalences on disjoint measurable quotient pieces.
Measurability of each first piece suffices for the partition on the union. -/
@[no_expose] noncomputable def paste : ClasswiseBorelPieceEquivalence P R (H ∪ M) (K ∪ N) where
  quotientEquiv := pasteEquiv hH hK hHM hKN e f
  forwardLift := pasteLift hH hK hHM hKN e f
  measurable_forwardLift := measurable_pasteLift hH hK hHM hKN e f
  forward_commutes := pasteLift_commutes hH hK hHM hKN e f
  inverseLift := pasteLift hK hH hKN hHM e.symm f.symm
  measurable_inverseLift := measurable_pasteLift hK hH hKN hHM e.symm f.symm
  inverse_commutes := by
    intro y
    have h := pasteLift_commutes hK hH hKN hHM e.symm f.symm y
    refine h.trans ?_
    change (unionSum hH hHM).symm
      ((e.quotientEquiv.symm.sumCongr f.quotientEquiv.symm)
        (unionSum hK hKN (pieceQuotientMap R (K ∪ N) y))) =
      (unionSum hH hHM).symm
        ((e.quotientEquiv.sumCongr f.quotientEquiv).symm
          (unionSum hK hKN (pieceQuotientMap R (K ∪ N) y)))
    congr 1 <;> cases unionSum hK hKN (pieceQuotientMap R (K ∪ N) y) <;> rfl

/-- The pasted equivalence extends the left equivalence on the entire old core. -/
theorem paste_quotientEquiv_left (x : H) :
    (paste hH hK hHM hKN e f).quotientEquiv ⟨x.val, Or.inl x.property⟩ =
      ⟨(e.quotientEquiv x).val, Or.inl (e.quotientEquiv x).property⟩ := by
  change (unionSum hK hKN).symm ((e.quotientEquiv.sumCongr f.quotientEquiv)
    (unionSum hH hHM ⟨x.val, Or.inl x.property⟩)) = _
  rw [unionSum_left hH hHM _ x.property] <;>
    exact unionSum_symm_inl hK hKN (e.quotientEquiv x)

/-- The pasted equivalence agrees with the increment equivalence on the new piece. -/
theorem paste_quotientEquiv_right (x : M) :
    (paste hH hK hHM hKN e f).quotientEquiv ⟨x.val, Or.inr x.property⟩ =
      ⟨(f.quotientEquiv x).val, Or.inr (f.quotientEquiv x).property⟩ := by
  change (unionSum hK hKN).symm ((e.quotientEquiv.sumCongr f.quotientEquiv)
    (unionSum hH hHM ⟨x.val, Or.inr x.property⟩)) = _
  rw [unionSum_right hH hHM _ x.property] <;>
    exact unionSum_symm_inr hK hKN (f.quotientEquiv x)

end ClasswiseBorelPieceEquivalence
end Papers.DixmierSpectra260926319v2.Certificate
