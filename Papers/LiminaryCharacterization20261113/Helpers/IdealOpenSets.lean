module

public import Papers.LiminaryCharacterization20261113.Helpers.HereditarySupport

/-! # Open sets and their associated ideals

Irreducibility makes the kernel-open generators a basis. A basic neighborhood
inside an open set supplies an element of its associated ideal that is nonzero
at the chosen representation.
-/

public section

universe u v

namespace Papers.LiminaryCharacterization20261113

open Set Helpers TopologicalSpace

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- If [the represented operator of the first algebra element is nonzero](hyp:ha) and
[the represented operator of the second is nonzero](hyp:hb), then [there is an algebra
element that can be placed between them so that the represented product is nonzero](goal).

The common annihilator of all left sandwiches is a closed invariant subspace. -/
-- @node: representation_exists_nonzero_sandwich
lemma representation_exists_nonzero_sandwich (π : HilbertRepresentation.{u, v} A)
    {a b : A} (ha : π.ρ a ≠ 0) (hb : π.ρ b ≠ 0) :
    ∃ c : A, π.ρ (a * c * b) ≠ 0 := by
  classical
  by_contra h
  have hz (c : A) : π.ρ (a * c * b) = 0 := not_ne_iff.mp (fun hc ↦ h ⟨c, hc⟩)
  let W : Submodule ℂ π.H := ⨅ c : A, (π.ρ (a * c)).ker
  have hclosed : IsClosed (W : Set π.H) := by
    dsimp only [W]
    rw [Submodule.coe_iInf]
    exact isClosed_iInter (fun c ↦ (π.ρ (a * c)).isClosed_ker)
  have hinv (d : A) (x : π.H) (hx : x ∈ W) : π.ρ d x ∈ W := by
    simp only [W, Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
    intro c
    change π.ρ (a * c) (π.ρ d x) = 0
    have hc := hx (c * d)
    change π.ρ (a * (c * d)) x = 0 at hc
    simpa only [map_mul, mul_apply_eq_comp] using hc
  have hrange (x : π.H) : π.ρ b x ∈ W := by
    simp only [W, Submodule.mem_iInf, LinearMap.mem_ker]
    intro c
    change π.ρ (a * c) (π.ρ b x) = 0
    have heq := congrArg (fun T : π.H →L[ℂ] π.H ↦ T x) (hz c)
    simpa only [map_mul, mul_apply_eq_comp, zero_apply] using heq
  rcases π.irreducible W hclosed hinv with hbot | htop
  · apply hb
    ext x
    have hx := hrange x
    rw [hbot] at hx
    exact hx
  · apply ha
    apply continuousLinearMap_eq_zero_of_dense_operator_ranges
      (fun c : A ↦ π.ρ c) π.nondegenerate_operatorRanges
    intro c x
    have hx : x ∈ W := htop ▸ Submodule.mem_top
    have hc := (Submodule.mem_iInf _).mp hx c
    change π.ρ (a * c) x = 0 at hc
    simpa only [map_mul, mul_apply_eq_comp] using hc

/-- If [a spectrum point belongs to the kernel-open set of the first element](hyp:ha)
and [it belongs to the kernel-open set of the second element](hyp:hb), then [some
kernel-open set contains that point and is contained in the intersection of those
two sets](goal). -/
-- @node: kernelOpen_inter_refinement
lemma kernelOpen_inter_refinement {t : Spectrum A} {a b : A}
    (ha : t ∈ kernelOpen a) (hb : t ∈ kernelOpen b) :
    ∃ c : A, t ∈ kernelOpen c ∧ kernelOpen c ⊆ kernelOpen a ∩ kernelOpen b := by
  induction t using Quotient.inductionOn with
  | h π =>
    obtain ⟨d, hd⟩ := representation_exists_nonzero_sandwich π ha hb
    refine ⟨a * d * b, hd, ?_⟩
    intro s
    induction s using Quotient.inductionOn with
    | h σ =>
      intro hs
      change σ.ρ (a * d * b) ≠ 0 at hs
      constructor
      · change σ.ρ a ≠ 0
        intro hzero
        exact hs (by simp [map_mul, hzero])
      · change σ.ρ b ≠ 0
        intro hzero
        exact hs (by simp [map_mul, hzero])

/-- If [a subset of the spectrum is open](hyp:hU) and [a spectrum point belongs to
it](hyp:ht), then [there is an algebra element whose kernel-open set contains that
point and is contained in the given open set](goal). -/
-- @node: spectrum_open_kernelOpen_refinement
lemma spectrum_open_kernelOpen_refinement {U : Set (Spectrum A)} (hU : IsOpen U)
    {t : Spectrum A} (ht : t ∈ U) :
    ∃ a : A, t ∈ kernelOpen a ∧ kernelOpen a ⊆ U := by
  have hgen : GenerateOpen (Set.range (kernelOpen (A := A))) U := by
    change (generateFrom (Set.range (kernelOpen (A := A)))).IsOpen U
    rw [← algebraDualTopology_eq_generateFrom.{u, u} A]
    exact hU
  clear hU
  induction hgen generalizing t with
  | basic V hV =>
    obtain ⟨a, rfl⟩ := hV
    exact ⟨a, ht, Subset.rfl⟩
  | univ =>
    induction t using Quotient.inductionOn with
    | h π =>
      obtain ⟨a, ha⟩ := π.exists_nonzero_action
      exact ⟨a, ha, subset_univ _⟩
  | inter V W hV hW ihV ihW =>
    obtain ⟨a, ha, haV⟩ := ihV ht.1
    obtain ⟨b, hb, hbW⟩ := ihW ht.2
    obtain ⟨c, hc, hcab⟩ := kernelOpen_inter_refinement ha hb
    exact ⟨c, hc, fun s hs ↦ ⟨haV (hcab hs).1, hbW (hcab hs).2⟩⟩
  | sUnion S hS ih =>
    obtain ⟨V, hVS, htV⟩ := ht
    obtain ⟨a, ha, haV⟩ := ih V hVS htV
    exact ⟨a, ha, fun s hs ↦ ⟨V, hVS, haV hs⟩⟩

/-- If [a subset of the spectrum is open](hyp:hU), then [every point in that subset
has a representation that is nonzero on some element of its associated ideal](goal). -/
-- @node: subset_idealOpenSet_idealOfSet
lemma subset_idealOpenSet_idealOfSet {U : Set (Spectrum A)} (hU : IsOpen U) :
    U ⊆ idealOpenSet (idealOfSet U) := by
  intro t ht
  obtain ⟨a, ha, hsub⟩ := spectrum_open_kernelOpen_refinement hU ht
  have hmem : a ∈ idealOfSet U := by
    simp only [idealOfSet, TwoSidedIdeal.mem_iInf]
    intro s
    change a ∈ (spectrumKernelIdeal s.1 : Set A)
    unfold spectrumKernelIdeal
    rw [Classical.choose_spec (algebraKernel_isTwoSidedIdeal s.1)]
    by_contra hs
    exact s.2 (hsub hs)
  intro hvanish
  exact ha (hvanish hmem)

/-- If [a subset of the spectrum is open](hyp:hU), then [the spectrum points whose
representations do not vanish on its associated ideal form exactly that subset](goal). -/
-- @node: idealOpenSet_idealOfSet_eq
lemma idealOpenSet_idealOfSet_eq {U : Set (Spectrum A)} (hU : IsOpen U) :
    idealOpenSet (idealOfSet U) = U := by
  apply Subset.antisymm
  · intro t ht
    by_contra hnot
    exact ht (idealOfSet_le_algebraKernel_of_not_mem U hnot)
  · exact subset_idealOpenSet_idealOfSet hU

end Papers.LiminaryCharacterization20261113
