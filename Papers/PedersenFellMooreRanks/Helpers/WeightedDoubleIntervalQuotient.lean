module
public import Papers.PedersenFellMooreRanks.Helpers.WeightedSpaces
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Maps.Basic

/-! # Weighted rigidity for compact doubled-endpoint quotient models

The target is a preliminary T1 space whose weights are bounded by two. Outside a finite
exceptional set in the compact first-countable T1 source, each image has weight two and
pairing leaves its image unchanged. At each exceptional point, the paired image is distinct.
These data suffice to prove the continuous surjection is a quotient map.

The proof tests closed saturated preimages. Compactness gives a convergent lifted subsequence.
An ordinary limit has weight two and hence is the only limit. At an exceptional limit, T1
separation and finiteness remove the exceptional source points eventually. Pairing preserves
saturation, so both exceptional image limits belong to the tested image. Positivity of the
weight excludes any additional limit. No quotient or extra-convergence assumption is used.
-/

@[expose] public section
universe u v
namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology
variable {X : Type u} [TopologicalSpace X]

/-- In [a preliminary weighted space](hyp:hX) whose [weights are all at most two](hyp:hw),
if [two points are distinct](hyp:hxy) and a sequence [converges to the first](hyp:hx) and
[to the second](hyp:hy), then [the sum of their weights is at most two](goal). -/
lemma twoBoundedWeight_limit_pair (w : X → ℕ) (hX : PreliminarySpace X w)
    (hw : ∀ x, w x ≤ 2) (z : ℕ → X) (x y : X) (hxy : x ≠ y)
    (hx : Tendsto z atTop (𝓝 x)) (hy : Tendsto z atTop (𝓝 y)) : w x + w y ≤ 2 := by
  classical
  obtain ⟨_, hweight, _⟩ := hX.qualification
  let a : sequenceLimits X z := ⟨x, hx⟩
  let b : sequenceLimits X z := ⟨y, hy⟩
  have hab : a ≠ b := fun h ↦ hxy (congrArg Subtype.val h)
  have hsum : (w x : ℕ∞) + (w y : ℕ∞) ≤ finiteSubsum X (fun t ↦ (w t : ℕ∞))
      (sequenceLimits X z) := by
    simpa [finiteSubsum, Finset.sum_insert, hab, a, b] using
      (le_iSup (fun E : Finset (sequenceLimits X z) ↦ ∑ p ∈ E, (w p.1 : ℕ∞)) {a,b})
  have hlim : liminf ((fun t ↦ (w t : ℕ∞)) ∘ z) atTop ≤ (2 : ℕ∞) :=
    liminf_le_of_frequently_le' (Eventually.of_forall (fun n ↦ by
      change (w (z n) : ℕ∞) ≤ (2 : ℕ∞)
      exact_mod_cast hw (z n))).frequently
  have h := hsum.trans ((hweight.inequality z).trans hlim)
  exact_mod_cast h

/-- In [a preliminary weighted space](hyp:hX) whose [weights are all at most two](hyp:hw),
suppose [the first and second points differ](hyp:hxy), [the first and third differ](hyp:hxt),
and [the second and third differ](hyp:hyt). If one sequence [converges to the first](hyp:hx),
[to the second](hyp:hy), and [to the third](hyp:ht), then [these assumptions yield a
contradiction](goal). -/
lemma twoBoundedWeight_no_three_limits (w : X → ℕ) (hX : PreliminarySpace X w)
    (hw : ∀ x, w x ≤ 2) (z : ℕ → X) (x y t : X)
    (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t)
    (hx : Tendsto z atTop (𝓝 x)) (hy : Tendsto z atTop (𝓝 y))
    (ht : Tendsto z atTop (𝓝 t)) : False := by
  classical
  obtain ⟨_, hweight, hpos⟩ := hX.qualification
  let a : sequenceLimits X z := ⟨x, hx⟩
  let b : sequenceLimits X z := ⟨y, hy⟩
  let c : sequenceLimits X z := ⟨t, ht⟩
  have hab : a ≠ b := fun h ↦ hxy (congrArg Subtype.val h)
  have hac : a ≠ c := fun h ↦ hxt (congrArg Subtype.val h)
  have hbc : b ≠ c := fun h ↦ hyt (congrArg Subtype.val h)
  have hsum : (w x : ℕ∞) + (w y : ℕ∞) + (w t : ℕ∞) ≤
      finiteSubsum X (fun p ↦ (w p : ℕ∞)) (sequenceLimits X z) := by
    simpa [finiteSubsum, Finset.sum_insert, hab, hac, hbc, a, b, c, add_assoc] using
      (le_iSup (fun E : Finset (sequenceLimits X z) ↦ ∑ p ∈ E, (w p.1 : ℕ∞)) {a,b,c})
  have hlim : liminf ((fun p ↦ (w p : ℕ∞)) ∘ z) atTop ≤ (2 : ℕ∞) :=
    liminf_le_of_frequently_le' (Eventually.of_forall (fun n ↦ by
      change (w (z n) : ℕ∞) ≤ (2 : ℕ∞)
      exact_mod_cast hw (z n))).frequently
  have hbound : w x + w y + w t ≤ 2 := by
    exact_mod_cast hsum.trans ((hweight.inequality z).trans hlim)
  have hpx := hpos x
  have hpy := hpos y
  have hpt := hpos t
  omega

/-- Let [the target be a preliminary weighted space](hyp:hX), and let a map from a compact,
first-countable space with closed singletons to a target with closed singletons be
[continuous](hyp:hφ) and [surjective](hyp:hsurj). If [the exceptional set is finite](hyp:hE),
[the pairing map is continuous](hyp:hσ), [every image has weight at most two](hyp:hweight),
[images outside the exceptional set have weight two](hyp:hinterior),
[pairing preserves images outside that set](hyp:hflip), and
[pairing changes images at every exceptional point](hyp:hpair), then
[the original map is a quotient map](goal).

Only continuity of the pairing map is required. A closed saturated preimage also contains
its paired limit, so the two existing limits exhaust the allowed positive weight. -/
lemma weightedDoubleInterval_isQuotientMap
    [T1Space X] (w : X → ℕ) (hX : PreliminarySpace X w)
    {K : Type v} [TopologicalSpace K] [CompactSpace K]
    [FirstCountableTopology K] [T1Space K]
    (φ : K → X) (hφ : Continuous φ) (hsurj : Function.Surjective φ)
    (E : Set K) (hE : E.Finite) (σ : K → K) (hσ : Continuous σ)
    (hweight : ∀ k, w (φ k) ≤ 2)
    (hinterior : ∀ k ∉ E, w (φ k) = 2)
    (hflip : ∀ k ∉ E, φ (σ k) = φ k)
    (hpair : ∀ k ∈ E, φ k ≠ φ (σ k)) : Topology.IsQuotientMap φ := by
  classical
  obtain ⟨F, _, hpos⟩ := hX.qualification
  let : SecondCountableTopology X := F.secondCountable
  have hw (x : X) : w x ≤ 2 := by
    obtain ⟨k, rfl⟩ := hsurj x
    exact hweight k
  apply Topology.isQuotientMap_iff_isClosed.mpr
  refine ⟨hsurj, fun A ↦ ⟨fun hA ↦ hA.preimage hφ, ?_⟩⟩
  intro hA
  apply isSeqClosed_iff_isClosed.mp
  intro z x hzA hzx
  by_contra hxA
  choose u hu using (fun n : ℕ ↦ hsurj (z n))
  have huA (n : ℕ) : u n ∈ φ ⁻¹' A := by
    change φ (u n) ∈ A
    rw [hu n]
    exact hzA n
  obtain ⟨k, hkA, f, hf, huk⟩ := hA.isCompact.tendsto_subseq huA
  let s : ℕ → X := z ∘ f
  have hsx : Tendsto s atTop (𝓝 x) := hzx.comp hf.tendsto_atTop
  have hsk : Tendsto s atTop (𝓝 (φ k)) := by
    have h := (hφ.tendsto k).comp huk
    exact h.congr' (Eventually.of_forall (fun n ↦ hu (f n)))
  have hneqk : x ≠ φ k := by
    intro h
    exact hxA (h.symm ▸ hkA)
  by_cases hkE : k ∈ E
  · have hxavoid : ∀ᶠ n in atTop, s n ≠ φ k :=
      hsx (isOpen_compl_singleton.mem_nhds hneqk)
    have hkavoid : ∀ᶠ n in atTop, u (f n) ∉ E \ {k} :=
      huk ((show (E \ {k}).Finite from hE.sdiff).isClosed.isOpen_compl.mem_nhds (by simp))
    have havoid : ∀ᶠ n in atTop, u (f n) ∉ E := by
      filter_upwards [hxavoid, hkavoid] with n hxn hkn hnE
      apply hkn
      refine ⟨hnE, ?_⟩
      intro heq
      apply hxn
      change z (f n) = φ k
      rw [← hu (f n)]
      exact congrArg φ (mem_singleton_iff.mp heq)
    have hfliplim : Tendsto (fun n ↦ σ (u (f n))) atTop (𝓝 (σ k)) :=
      (hσ.tendsto k).comp huk
    have hflipA : ∀ᶠ n in atTop, σ (u (f n)) ∈ φ ⁻¹' A := by
      filter_upwards [havoid] with n hn
      change φ (σ (u (f n))) ∈ A
      rw [hflip _ hn, hu (f n)]
      exact hzA (f n)
    have hσkA : φ (σ k) ∈ A := hA.mem_of_tendsto hfliplim hflipA
    have hsflip : Tendsto s atTop (𝓝 (φ (σ k))) := by
      have h := (hφ.tendsto (σ k)).comp hfliplim
      exact h.congr' (havoid.mono (fun n hn ↦ (hflip _ hn).trans (hu (f n))))
    have hneqflip : x ≠ φ (σ k) := by intro h; exact hxA (h.symm ▸ hσkA)
    exact twoBoundedWeight_no_three_limits w hX hw s x (φ k) (φ (σ k))
      hneqk hneqflip (hpair k hkE) hsx hsk hsflip
  · have hbound := twoBoundedWeight_limit_pair w hX hw s (φ k) x hneqk.symm hsk hsx
    have hwk := hinterior k hkE
    have hpx := hpos x
    omega

end Papers.PedersenFellMooreRanks
