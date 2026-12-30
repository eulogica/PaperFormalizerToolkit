module

public import Toolkit.Foundations.Topology.ProjectionKeepingSupport
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Projection-keeping maps at an intermediate stage

Let I be a linear order, let δ be an element of I, and let p be a projection-keeping map of C^I. The
map p is the composition of a map `p.below δ`, which changes only the coordinates below δ, with a
map `p.above δ`, which changes only the coordinates from δ on. In terms of forcing, this is the
factorization of the iteration of length I at stage δ.

The file also proves that a continuous function from C^I to a countable product of discrete spaces
depends only on countably many coordinates (`exists_countable_support`), and that a continuous
function that depends only on the coordinates in A is determined by its values on a countable set,
if A is countable (`eq_of_eq_finitePoint`). -/

@[expose] public section

open Set Topology

namespace Toolkit.Foundations.Topology

universe u v

/-- Let [the closed conditions Pₘ on the points of a compact space](hyp:hP) [become stronger and
stronger](hyp:anti). If [all of them together imply](hyp:h) [an open condition Q](hyp:hQ), then [one
of them implies Q](goal). -/
theorem exists_forall_imp_of_compact {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {P : ℕ → K → Prop} {Q : K → Prop} (hP : ∀ m, IsClosed {k | P m k}) (hQ : IsOpen {k | Q k})
    (anti : ∀ m k, P (m + 1) k → P m k) (h : ∀ k, (∀ m, P m k) → Q k) :
    ∃ m, ∀ k, P m k → Q k := by
  by_contra! hcon
  have hcl (m : ℕ) : IsClosed ({k | P m k} ∩ {k | Q k}ᶜ) := (hP m).inter hQ.isClosed_compl
  obtain ⟨k, hk⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun m ↦ {k | P m k} ∩ {k | Q k}ᶜ) (fun m ↦ inter_subset_inter_left _ (anti m))
    (fun m ↦ hcon m) (hcl 0).isCompact hcl
  have hk' (m : ℕ) := mem_iInter.1 hk m
  exact (hk' 0).2 (h k fun m ↦ (hk' m).1)

section Support

variable {I : Type u}

/-- [A continuous map from C^I to a discrete space](hyp:hh) [is constant on the cells of a finite
partition](goal). -/
theorem exists_sameCell_eq {Y : Type v} [TopologicalSpace Y] [DiscreteTopology Y]
    {h : CantorPower I → Y} (hh : Continuous h) :
    ∃ (F : Finset I) (n : ℕ), ∀ u v, SameCell F n u v → h u = h v := by
  classical
  have h1 (u : CantorPower I) : ∃ (F : Finset I) (n : ℕ), ∀ v, SameCell F n u v → h u = h v := by
    obtain ⟨F, n, hF⟩ := exists_sameCell_subset ((isOpen_discrete {h u}).preimage hh) (u := u) rfl
    exact ⟨F, n, fun v hv ↦ (hF v hv).symm⟩
  choose F n hF using h1
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun u ↦ {v | SameCell (F u) (n u) u v})
    fun u _ ↦ (isOpen_sameCell (F u) (n u) u).mem_nhds (SameCell.refl _ _ u)
  refine ⟨t.biUnion F, t.sup n, fun u v huv ↦ ?_⟩
  obtain ⟨w, hw, hwu⟩ := mem_iUnion₂.1 (ht (mem_univ u))
  have h' : SameCell (F w) (n w) u v :=
    huv.mono (Finset.subset_biUnion_of_mem F hw) (Finset.le_sup hw)
  exact (hF w u hwu).symm.trans (hF w v (hwu.trans h'))

/-- [The map h depends only on the coordinates in A](goal). -/
def DependsOnly {Z : Type v} (h : CantorPower I → Z) (A : Set I) : Prop :=
  ∀ u v, (∀ i ∈ A, u i = v i) → h u = h v

theorem DependsOnly.mono {Z : Type v} {h : CantorPower I → Z} {A B : Set I} (hA : DependsOnly h A)
    (hAB : A ⊆ B) : DependsOnly h B := fun u v huv ↦ hA u v fun i hi ↦ huv i (hAB hi)

/-- [A continuous map from C^I to a countable product of discrete spaces](hyp:hh) [depends only on
countably many coordinates](goal). -/
theorem exists_countable_support {J : Type*} [Countable J] {Y : Type v} [TopologicalSpace Y]
    [DiscreteTopology Y] {h : CantorPower I → J → Y} (hh : Continuous h) :
    ∃ A : Set I, A.Countable ∧ DependsOnly h A := by
  choose F n hF using fun j ↦ exists_sameCell_eq ((continuous_apply j).comp hh)
  refine ⟨⋃ j, F j, countable_iUnion fun j ↦ (F j).countable_toSet, fun u v huv ↦ funext fun j ↦ ?_⟩
  exact hF j u v fun i hi k _ ↦ by rw [huv i (mem_iUnion.2 ⟨j, hi⟩)]

open scoped Classical in
/-- [The point of C^I with the value 1 at the pairs in a finite set](goal), and with the value 0
elsewhere. -/
noncomputable def finitePoint {A : Set I} (s : Finset (A × ℕ)) : CantorPower I :=
  fun i k ↦ decide (∃ h : i ∈ A, ((⟨i, h⟩, k) : A × ℕ) ∈ s)

/-- [Two continuous maps](hyp:hh,hh') that [depend only on the coordinates in A](hyp:hA,hA') [are
equal](goal) if [they agree at the points with finitely many nonzero values in A](hyp:heq). -/
theorem eq_of_eq_finitePoint {Z : Type v} [TopologicalSpace Z] [T2Space Z]
    {h h' : CantorPower I → Z} (hh : Continuous h) (hh' : Continuous h') {A : Set I}
    (hA : DependsOnly h A) (hA' : DependsOnly h' A)
    (heq : ∀ s : Finset (A × ℕ), h (finitePoint s) = h' (finitePoint s)) : h = h' := by
  classical
  funext u
  let w : CantorPower I := fun i k ↦ if i ∈ A then u i k else false
  have hw : ∀ i ∈ A, u i = w i := fun i hi ↦ funext fun k ↦ (if_pos hi).symm
  rw [hA u w hw, hA' u w hw]
  by_contra hne
  obtain ⟨F, n, hF⟩ := exists_sameCell_subset (isClosed_eq hh hh').isOpen_compl (u := w) hne
  let s : Finset (A × ℕ) := ((F.subtype (· ∈ A)) ×ˢ Finset.range n).filter fun x ↦ u x.1 x.2 = true
  refine hF (finitePoint s) (fun i hi k hk ↦ ?_) (heq s)
  by_cases hiA : i ∈ A
  · simp [w, finitePoint, s, hiA, hi, hk]
  · simp [w, finitePoint, hiA]

end Support

namespace ProjectionKeeping

variable {I : Type u} [LinearOrder I] {p q : ProjectionKeeping I} {δ : I}

theorem agree_below_iff (p : ProjectionKeeping I) (δ : I) (u v : CantorPower I) :
    (∀ i < δ, p u i = p v i) ↔ ∀ i < δ, u i = v i :=
  p.agree_on_iff (A := Iio δ) (isLowerSet_Iio δ) u v

open scoped Classical in
/-- [The map that agrees with p below δ, and doesn't change the coordinates from δ on](goal). -/
noncomputable def below (p : ProjectionKeeping I) (δ : I) : ProjectionKeeping I where
  toFun u i := if i < δ then p u i else u i
  continuous_toFun := continuous_pi fun i ↦ by
    by_cases h : i < δ
    · simpa only [h, if_true, Function.comp_def] using (continuous_apply i).comp p.continuous
    · simpa only [h, if_false] using continuous_apply i
  agree_iff' i u v := by
    rcases lt_or_ge i δ with hi | hi
    · refine Iff.trans (forall₂_congr fun j hj ↦ ?_) (p.agree_iff i u v)
      rw [if_pos (hj.trans_lt hi), if_pos (hj.trans_lt hi)]
    · constructor
      · intro h
        have h1 : ∀ j < δ, u j = v j := (p.agree_below_iff δ u v).1 fun j hj ↦ by
          simpa only [hj, if_true] using h j (hj.le.trans hi)
        intro j hj
        rcases lt_or_ge j δ with hj' | hj'
        · exact h1 j hj'
        · simpa only [hj'.not_gt, if_false] using h j hj
      · intro h j hj
        rcases lt_or_ge j δ with hj' | hj'
        · simpa only [hj', if_true] using
            (p.agree_below_iff δ u v).2 (fun l hl ↦ h l (hl.le.trans hi)) j hj'
        · simpa only [hj'.not_gt, if_false] using h j hj

open scoped Classical in
/-- [The map that agrees with p from δ on, and doesn't change the coordinates below δ](goal). -/
noncomputable def above (p : ProjectionKeeping I) (δ : I) : ProjectionKeeping I where
  toFun u i := if i < δ then u i else p u i
  continuous_toFun := continuous_pi fun i ↦ by
    by_cases h : i < δ
    · simpa only [h, if_true] using continuous_apply i
    · simpa only [h, if_false, Function.comp_def] using (continuous_apply i).comp p.continuous
  agree_iff' i u v := by
    rcases lt_or_ge i δ with hi | hi
    · refine forall₂_congr fun j hj ↦ ?_
      rw [if_pos (hj.trans_lt hi), if_pos (hj.trans_lt hi)]
    · have key (h : ∀ j < δ, u j = v j) :
          (∀ j ≤ i, (if j < δ then u j else p u j) = if j < δ then v j else p v j) ↔
            ∀ j ≤ i, u j = v j := by
        rw [← p.agree_iff i u v]
        refine forall₂_congr fun j hj ↦ ?_
        rcases lt_or_ge j δ with hj' | hj'
        · simp only [hj', if_true, h j hj', (p.agree_below_iff δ u v).2 h j hj']
        · simp only [hj'.not_gt, if_false]
      constructor
      · intro h
        refine (key fun j hj ↦ ?_).1 h
        simpa only [hj, if_true] using h j (hj.le.trans hi)
      · intro h
        exact (key fun j hj ↦ h j (hj.le.trans hi)).2 h

theorem below_apply_of_lt (p : ProjectionKeeping I) {i : I} (h : i < δ) (u : CantorPower I) :
    p.below δ u i = p u i := if_pos h

theorem below_apply_of_le (p : ProjectionKeeping I) {i : I} (h : δ ≤ i) (u : CantorPower I) :
    p.below δ u i = u i := if_neg h.not_gt

theorem above_apply_of_lt (p : ProjectionKeeping I) {i : I} (h : i < δ) (u : CantorPower I) :
    p.above δ u i = u i := if_pos h

theorem above_apply_of_le (p : ProjectionKeeping I) {i : I} (h : δ ≤ i) (u : CantorPower I) :
    p.above δ u i = p u i := if_neg h.not_gt

/-- [The factorization at stage δ](goal). -/
theorem below_comp_above (p : ProjectionKeeping I) (δ : I) : (p.below δ).comp (p.above δ) = p := by
  ext1 u
  funext i
  rw [comp_apply]
  rcases lt_or_ge i δ with h | h
  · rw [below_apply_of_lt p h]
    exact (p.agree_below_iff δ _ _).2 (fun j hj ↦ above_apply_of_lt p hj u) i h
  · rw [below_apply_of_le p h, above_apply_of_le p h]

/-- [The part of a composition below δ is the composition of the parts below δ](goal). -/
theorem below_comp (p q : ProjectionKeeping I) (δ : I) :
    (p.comp q).below δ = (p.below δ).comp (q.below δ) := by
  ext1 u
  funext i
  rw [comp_apply]
  rcases lt_or_ge i δ with h | h
  · rw [below_apply_of_lt _ h, below_apply_of_lt _ h, comp_apply]
    exact (p.agree_below_iff δ _ _).2 (fun j hj ↦ (below_apply_of_lt q hj u).symm) i h
  · rw [below_apply_of_le _ h, below_apply_of_le _ h, below_apply_of_le _ h]

theorem SupportedOn.below {A : Set I} (h : p.SupportedOn A) (δ : I) :
    (p.below δ).SupportedOn A where
  eq_of_notMem u i hi := by
    rcases lt_or_ge i δ with h' | h'
    · rw [below_apply_of_lt p h', h.eq_of_notMem u i hi]
    · exact below_apply_of_le p h' u
  congr u v huv i hi := by
    rcases lt_or_ge i δ with h' | h'
    · rw [below_apply_of_lt p h', below_apply_of_lt p h', h.congr u v huv i hi]
    · rw [below_apply_of_le p h', below_apply_of_le p h', huv i hi]

theorem CountablySupported.below (h : p.CountablySupported) (δ : I) :
    (p.below δ).CountablySupported := by
  obtain ⟨A, hA, h⟩ := h
  exact ⟨A, hA, h.below δ⟩

theorem SupportedOn.above {A : Set I} (h : p.SupportedOn A) (δ : I) :
    (p.above δ).SupportedOn A where
  eq_of_notMem u i hi := by
    rcases lt_or_ge i δ with h' | h'
    · exact above_apply_of_lt p h' u
    · rw [above_apply_of_le p h', h.eq_of_notMem u i hi]
  congr u v huv i hi := by
    rcases lt_or_ge i δ with h' | h'
    · rw [above_apply_of_lt p h', above_apply_of_lt p h', huv i hi]
    · rw [above_apply_of_le p h', above_apply_of_le p h', h.congr u v huv i hi]

theorem CountablySupported.above (h : p.CountablySupported) (δ : I) :
    (p.above δ).CountablySupported := by
  obtain ⟨A, hA, h⟩ := h
  exact ⟨A, hA, h.above δ⟩

/-- [A map that is supported below δ](hyp:hp) and [agrees with q below δ](hyp:h) [is the part of q
below δ](goal). -/
theorem below_eq_of_supportedOn (hp : p.SupportedOn (Iio δ)) (h : ∀ u, ∀ i < δ, q u i = p u i) :
    q.below δ = p := by
  ext1 u
  funext i
  rcases lt_or_ge i δ with h' | h'
  · rw [below_apply_of_lt q h', h u i h']
  · rw [below_apply_of_le q h', hp.eq_of_notMem u i h'.not_gt]

end ProjectionKeeping

end Toolkit.Foundations.Topology
