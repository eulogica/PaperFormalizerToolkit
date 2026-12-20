module

public import Papers.DixmierSpectra260926319v2.Certificate.ClasswiseCorePasting

/-!
# Matching events under a pasted quotient equivalence

If an event matches under the old core equivalence and under the fresh
increment equivalence, the actual pasted equivalence matches it on the
union cores.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y]

namespace ClasswiseBorelPieceEquivalence

variable {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  {H M : Set (Quotient P.relation)} {K N : Set (Quotient R.relation)}

/-- Event matching on the old cores and on the new increment is preserved by
the actual pasted equivalence on the union cores. -/
theorem paste_event_image_eq
    (hH : MeasurableSet H) (hK : MeasurableSet K)
    (hHM : Disjoint H M) (hKN : Disjoint K N)
    (e : ClasswiseBorelPieceEquivalence P R H K)
    (f : ClasswiseBorelPieceEquivalence P R M N)
    (D₀ : Set (Quotient P.relation)) (D₁ : Set (Quotient R.relation))
    (hOld : e.quotientEquiv '' ((Subtype.val : H → _) ⁻¹' D₀) =
      (Subtype.val : K → _) ⁻¹' D₁)
    (hFresh : ∀ p : M, p.val ∈ D₀ ↔ (f.quotientEquiv p).val ∈ D₁) :
    (paste hH hK hHM hKN e f).quotientEquiv ''
      ((Subtype.val : (H ∪ M : Set (Quotient P.relation)) → _) ⁻¹' D₀) =
      (Subtype.val : (K ∪ N : Set (Quotient R.relation)) → _) ⁻¹' D₁ := by
  let e' := paste hH hK hHM hKN e f
  ext y
  constructor
  · rintro ⟨x, hxD₀, hxy⟩
    change y.val ∈ D₁
    rcases x.property with hxH | hxM
    · let xH : H := ⟨x.val, hxH⟩
      have hxD₀H : xH ∈ (Subtype.val : H → _) ⁻¹' D₀ := hxD₀
      have hImage : e.quotientEquiv xH ∈
          e.quotientEquiv '' ((Subtype.val : H → _) ⁻¹' D₀) :=
        ⟨xH, hxD₀H, rfl⟩
      have hyD₁H : e.quotientEquiv xH ∈ (Subtype.val : K → _) ⁻¹' D₁ :=
        hOld ▸ hImage
      have hxEq : x = ⟨x.val, Or.inl hxH⟩ := Subtype.ext rfl
      rw [hxEq] at hxy
      have hPart := paste_quotientEquiv_left hH hK hHM hKN e f xH
      have hVal : (e.quotientEquiv xH).val = y.val :=
        congrArg Subtype.val (hPart.symm.trans hxy)
      change (e.quotientEquiv xH).val ∈ D₁ at hyD₁H
      exact hVal ▸ hyD₁H
    · let xM : M := ⟨x.val, hxM⟩
      have hxEq : x = ⟨x.val, Or.inr hxM⟩ := Subtype.ext rfl
      rw [hxEq] at hxy
      have hPart := paste_quotientEquiv_right hH hK hHM hKN e f xM
      have hVal : (f.quotientEquiv xM).val = y.val :=
        congrArg Subtype.val (hPart.symm.trans hxy)
      have hxD₁M : (f.quotientEquiv xM).val ∈ D₁ := (hFresh xM).mp hxD₀
      exact hVal ▸ hxD₁M
  · intro hyD₁
    change y.val ∈ D₁ at hyD₁
    rcases y.property with hyK | hyN
    · let yK : K := ⟨y.val, hyK⟩
      have hyD₁K : yK ∈ (Subtype.val : K → _) ⁻¹' D₁ := hyD₁
      have hImage : yK ∈ e.quotientEquiv '' ((Subtype.val : H → _) ⁻¹' D₀) :=
        hOld.symm ▸ hyD₁K
      obtain ⟨xH, hxD₀H, hEq⟩ := hImage
      let x : (H ∪ M : Set (Quotient P.relation)) := ⟨xH.val, Or.inl xH.property⟩
      have hxD₀ : x ∈ (Subtype.val : (H ∪ M : Set (Quotient P.relation)) → _) ⁻¹' D₀ :=
        hxD₀H
      have hPart := paste_quotientEquiv_left hH hK hHM hKN e f xH
      have hEq' : e'.quotientEquiv x = y := by
        calc
          e'.quotientEquiv x =
              ⟨(e.quotientEquiv xH).val, Or.inl (e.quotientEquiv xH).property⟩ := hPart
          _ = y := Subtype.ext (congrArg (fun z : K => z.val) hEq)
      exact ⟨x, hxD₀, hEq'⟩
    · let yN : N := ⟨y.val, hyN⟩
      let xM : M := f.quotientEquiv.symm yN
      have hEq : f.quotientEquiv xM = yN := f.quotientEquiv.apply_symm_apply yN
      have hVal : (f.quotientEquiv xM).val = y.val := congrArg Subtype.val hEq
      have hxD₀M : xM.val ∈ D₀ := (hFresh xM).mpr (hVal.symm ▸ hyD₁)
      let x : (H ∪ M : Set (Quotient P.relation)) := ⟨xM.val, Or.inr xM.property⟩
      have hxD₀ : x ∈ (Subtype.val : (H ∪ M : Set (Quotient P.relation)) → _) ⁻¹' D₀ :=
        hxD₀M
      have hPart := paste_quotientEquiv_right hH hK hHM hKN e f xM
      have hEq' : e'.quotientEquiv x = y := by
        calc
          e'.quotientEquiv x =
              ⟨(f.quotientEquiv xM).val, Or.inr (f.quotientEquiv xM).property⟩ := hPart
          _ = y := Subtype.ext hVal
      exact ⟨x, hxD₀, hEq'⟩

end ClasswiseBorelPieceEquivalence
end Papers.DixmierSpectra260926319v2.Certificate
