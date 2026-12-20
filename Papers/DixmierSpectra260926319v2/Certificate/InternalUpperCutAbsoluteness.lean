module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalRealUpperCuts

/-!
# Upper-cut transport under membership embeddings

The only member coverage needed concerns the supplied rational carrier and
the cut. The strict-order comparison is required on represented rationals.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (InternalRelation)

/-- An embedding that reflects membership and covers the members of the
rational carrier and the cut preserves and reflects the upper-cut test,
provided it also preserves and reflects the specified rational order. -/
theorem internalRealUpperCut_iff_embedding (M N : MembershipModel)
    (e : M.Carrier ↪ N.Carrier) (rationals strictLess cut : M.Carrier)
    (hMem : ∀ x y : M.Carrier, N.mem (e x) (e y) ↔ M.mem x y)
    (hRationalCover : ∀ q : N.Carrier, N.mem q (e rationals) →
      ∃ q₀ : M.Carrier, q = e q₀)
    (hCutCover : ∀ q : N.Carrier, N.mem q (e cut) →
      ∃ q₀ : M.Carrier, q = e q₀)
    (hLess : ∀ q r : M.Carrier, M.mem q rationals → M.mem r rationals →
      (InternalRelation N (e strictLess) (e q) (e r) ↔
        InternalRelation M strictLess q r)) :
    IsInternalRealUpperCut M rationals strictLess cut ↔
      IsInternalRealUpperCut N (e rationals) (e strictLess) (e cut) := by
  constructor
  · rintro ⟨hSub, ⟨q, hqRat, hqCut⟩, ⟨r, hrRat, hrCut⟩, hUpper⟩
    refine ⟨?_, ⟨e q, (hMem q rationals).mpr hqRat, (hMem q cut).mpr hqCut⟩,
      ⟨e r, (hMem r rationals).mpr hrRat, fun h => hrCut ((hMem r cut).mp h)⟩, ?_⟩
    · intro y hy
      obtain ⟨y₀, rfl⟩ := hCutCover y hy
      exact (hMem y₀ rationals).mpr (hSub y₀ ((hMem y₀ cut).mp hy))
    · intro y hy
      obtain ⟨y₀, rfl⟩ := hRationalCover y hy
      have hyRat := (hMem y₀ rationals).mp hy
      constructor
      · intro hyCut z hz hlt
        obtain ⟨z₀, rfl⟩ := hRationalCover z hz
        have hzRat := (hMem z₀ rationals).mp hz
        exact (hMem z₀ cut).mpr
          ((hUpper y₀ hyRat).mp ((hMem y₀ cut).mp hyCut) z₀ hzRat
            ((hLess y₀ z₀ hyRat hzRat).mp hlt))
      · intro hAll
        apply (hMem y₀ cut).mpr
        apply (hUpper y₀ hyRat).mpr
        intro z hz hlt
        exact (hMem z cut).mp
          (hAll (e z) ((hMem z rationals).mpr hz) ((hLess y₀ z hyRat hz).mpr hlt))
  · rintro ⟨hSub, ⟨q, hqRat, hqCut⟩, ⟨r, hrRat, hrCut⟩, hUpper⟩
    obtain ⟨q₀, rfl⟩ := hRationalCover q hqRat
    obtain ⟨r₀, rfl⟩ := hRationalCover r hrRat
    refine ⟨?_, ⟨q₀, (hMem q₀ rationals).mp hqRat, (hMem q₀ cut).mp hqCut⟩,
      ⟨r₀, (hMem r₀ rationals).mp hrRat, fun h => hrCut ((hMem r₀ cut).mpr h)⟩, ?_⟩
    · intro y hy
      exact (hMem y rationals).mp (hSub (e y) ((hMem y cut).mpr hy))
    · intro y hy
      have hyRat := (hMem y rationals).mpr hy
      constructor
      · intro hyCut z hz hlt
        exact (hMem z cut).mp
          ((hUpper (e y) hyRat).mp ((hMem y cut).mpr hyCut) (e z)
            ((hMem z rationals).mpr hz) ((hLess y z hy hz).mpr hlt))
      · intro hAll
        apply (hMem y cut).mp
        apply (hUpper (e y) hyRat).mpr
        intro z hz hlt
        obtain ⟨z₀, rfl⟩ := hRationalCover z hz
        have hzRat := (hMem z₀ rationals).mp hz
        exact (hMem z₀ cut).mpr (hAll z₀ hzRat ((hLess y z₀ hy hzRat).mp hlt))

end Papers.DixmierSpectra260926319v2.Certificate
