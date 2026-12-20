module

public import Papers.DixmierSpectra260926319v2.Certificate.SmoothHullJoin
public import Papers.DixmierSpectra260926319v2.Certificate.OrbitClosureFusion

/-!
# Orbit closures at countable joins

For an increasing sequence of topologies the closure of a set in their join is the
intersection of its closures at the stages. Fusion realizes every compatible sequence
of good closures by a single orbit. This proves the inverse-limit lemma on its underlying
sets.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace
open scoped Pointwise

/-- Refining the topology can only shrink the closure. -/
theorem closure_subset_of_refinement {X : Type*} {t s : TopologicalSpace X}
    (h : t ≤ s) (A : Set X) : @closure X t A ⊆ @closure X s A := by
  have hClosed : @IsClosed X s (@closure X s A) := isClosed_closure
  have hSub : A ⊆ @closure X s A := subset_closure
  exact @closure_minimal X t A (@closure X s A) hSub (hClosed.mono h)

/-- Taking closure again in a coarser topology discards the first closure operation. -/
theorem coarsen_closure_eq {X : Type*} {t s : TopologicalSpace X}
    (h : t ≤ s) (A : Set X) :
    @closure X s (@closure X t A) = @closure X s A := by
  have hClosed : @IsClosed X s (@closure X s A) := isClosed_closure
  have hSub : A ⊆ @closure X t A := @subset_closure X t A
  exact Set.Subset.antisymm
    (@closure_minimal X s (@closure X t A) (@closure X s A)
      (closure_subset_of_refinement h A) hClosed)
    (@closure_mono X s A (@closure X t A) hSub)

/-- The topological reconstruction in the inverse-limit argument, TeX 3779–3784,
holds for the closure of any set. -/
theorem closure_join_eq_iInter {X : Type*} (t : ℕ → TopologicalSpace X)
    (hIncreasing : Antitone t) (A : Set X) :
    @closure X (iInf t) A = ⋂ n, @closure X (t n) A := by
  apply Set.Subset.antisymm
  · intro x hx
    exact Set.mem_iInter.2 fun n ↦ closure_subset_of_refinement (iInf_le t n) A hx
  · intro x hx
    apply (@mem_closure_iff X (iInf t) x A).2
    intro U hU hxU
    obtain ⟨n, V, hV, hxV, hVU⟩ := exists_open_stage_subset t hIncreasing hU hxU
    have hxVClosure : x ∈ @closure X (t n) A := Set.mem_iInter.1 hx n
    obtain ⟨z, hzV, hzA⟩ := ((@mem_closure_iff X (t n) x A).1 hxVClosure) V hV hxV
    exact ⟨z, hVU hzV, hzA⟩

section OrbitClosures

variable {G X : Type*} [Group G] [MulAction G X]

/-- The good closure parameter space as a carrier set. Its Borel presentation is a
separate part of the uniform orbit-closure theorem. -/
def GoodOrbitClosure (G : Type*) {X : Type*} [Group G] [MulAction G X]
    (s : TopologicalSpace X) :=
  {C : Set X // ∃ x : X, x ∉ @locallyClosedOrbitLocus G X _ _ s ∧
    C = @closure X s (MulAction.orbit G x)}

variable [tG : TopologicalSpace G]

/-- A fixed closed cover lets an open orbit witness survive a refinement. -/
theorem locallyClosedOrbitLocus_subset_refinement {t s : TopologicalSpace X} (h : t ≤ s)
    (hs : @PolishSpace X s) (ht : @PolishSpace X t)
    (hsAction : @ContinuousSMul G X _ tG s) (htAction : @ContinuousSMul G X _ tG t)
    (K : @ClosedOrbitCover G X _ _ s) :
    @locallyClosedOrbitLocus G X _ _ s ⊆ @locallyClosedOrbitLocus G X _ _ t := by
  intro x hx
  obtain ⟨U, n, hU, hWitness⟩ :=
    (@isLocallyClosed_orbit_iff_exists_orbitWindow G X _ _ tG s hsAction hs K x).1 hx
  exact (@isLocallyClosed_orbit_iff_exists_orbitWindow G X _ _ tG t htAction ht (K.refine h) x).2
    ⟨U, n, hU.mono h, hWitness⟩

/-- Coarse closure gives the bonding map on the good closure carriers. -/
def GoodOrbitClosure.coarsen {t s : TopologicalSpace X} (h : t ≤ s)
    (hs : @PolishSpace X s) (ht : @PolishSpace X t)
    (hsAction : @ContinuousSMul G X _ tG s) (htAction : @ContinuousSMul G X _ tG t)
    (K : @ClosedOrbitCover G X _ _ s) (C : GoodOrbitClosure G t) : GoodOrbitClosure G s := by
  refine ⟨@closure X s C.val, ?_⟩
  obtain ⟨x, hx, hC⟩ := C.property
  refine ⟨x, fun hxS ↦ hx (locallyClosedOrbitLocus_subset_refinement h hs ht hsAction htAction K hxS),
    ?_⟩
  rw [hC, coarsen_closure_eq h]

/-- The carrier of the inverse limit. The compatibility equations are the defining
equations of the bonding maps, written on their underlying sets. -/
def CompatibleOrbitClosures (G : Type*) {X : Type*} [Group G] [MulAction G X]
    (t : ℕ → TopologicalSpace X) :=
  {C : (n : ℕ) → GoodOrbitClosure G (t n) //
    ∀ n, @closure X (t n) (C (n + 1)).val = (C n).val}

/-- The forward map to compatible coarse closures. -/
def orbitClosureCoordinates (t : ℕ → TopologicalSpace X)
    (hIncreasing : Antitone t) (hPolish : ∀ n, @PolishSpace X (t n))
    (hAction : ∀ n, @ContinuousSMul G X _ tG (t n))
    (hJoinPolish : @PolishSpace X (iInf t)) (hJoinAction : @ContinuousSMul G X _ tG (iInf t))
    (K : @ClosedOrbitCover G X _ _ (t 0)) (C : GoodOrbitClosure G (iInf t)) :
    CompatibleOrbitClosures G t := by
  let seq (n : ℕ) : GoodOrbitClosure G (t n) :=
    GoodOrbitClosure.coarsen (iInf_le t n) (hPolish n) hJoinPolish (hAction n) hJoinAction
      (K.refine (hIncreasing (Nat.zero_le n))) C
  refine ⟨seq, fun n ↦ ?_⟩
  change @closure X (t n) (@closure X (t (n + 1)) C.val) = @closure X (t n) C.val
  exact coarsen_closure_eq (hIncreasing (Nat.le_succ n)) C.val

/-- Intersecting the forward map's coordinates recovers the original good closure. -/
theorem orbitClosureCoordinates_recover (t : ℕ → TopologicalSpace X)
    (hIncreasing : Antitone t) (hPolish : ∀ n, @PolishSpace X (t n))
    (hAction : ∀ n, @ContinuousSMul G X _ tG (t n))
    (hJoinPolish : @PolishSpace X (iInf t)) (hJoinAction : @ContinuousSMul G X _ tG (iInf t))
    (K : @ClosedOrbitCover G X _ _ (t 0)) (C : GoodOrbitClosure G (iInf t)) :
    (⋂ n, ((orbitClosureCoordinates t hIncreasing hPolish hAction hJoinPolish hJoinAction K C).val n).val)
      = C.val := by
  change (⋂ n, @closure X (t n) C.val) = C.val
  obtain ⟨x, _, hC⟩ := C.property
  have hClosed : @IsClosed X (iInf t) C.val := by
    rw [hC]
    exact @isClosed_closure X (iInf t) (MulAction.orbit G x)
  exact (closure_join_eq_iInter t hIncreasing C.val).symm.trans
    (@IsClosed.closure_eq X (iInf t) C.val hClosed)

theorem orbitClosureCoordinates_injective (t : ℕ → TopologicalSpace X)
    (hIncreasing : Antitone t) (hPolish : ∀ n, @PolishSpace X (t n))
    (hAction : ∀ n, @ContinuousSMul G X _ tG (t n))
    (hJoinPolish : @PolishSpace X (iInf t)) (hJoinAction : @ContinuousSMul G X _ tG (iInf t))
    (K : @ClosedOrbitCover G X _ _ (t 0)) :
    Function.Injective (orbitClosureCoordinates t hIncreasing hPolish hAction hJoinPolish hJoinAction K) := by
  intro C D h
  apply Subtype.ext
  rw [← orbitClosureCoordinates_recover t hIncreasing hPolish hAction hJoinPolish hJoinAction K C,
    ← orbitClosureCoordinates_recover t hIncreasing hPolish hAction hJoinPolish hJoinAction K D, h]

/-- Choose bases indexed by the naturals, with redundant open sets allowed. -/
theorem exists_nat_open_basis {X : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] :
    ∃ U : ℕ → Set X, (∀ k, IsOpen (U k)) ∧
      ∀ O : Set X, IsOpen O → ∀ z ∈ O, ∃ k, z ∈ U k ∧ U k ⊆ O := by
  obtain ⟨U, hU⟩ := ((countable_countableBasis X).insert (univ : Set X)).exists_eq_range
    ⟨univ, Set.mem_insert _ _⟩
  refine ⟨U, ?_, ?_⟩
  · intro k
    have hk : U k ∈ insert (univ : Set X) (countableBasis X) :=
      hU.symm ▸ mem_range_self k
    rcases Set.mem_insert_iff.1 hk with h | h
    · rw [h]
      exact isOpen_univ
    · exact (isBasis_countableBasis X).isOpen h
  · intro O hO z hz
    obtain ⟨V, hV, hzV, hVO⟩ := (isBasis_countableBasis X).isOpen_iff.1 hO z hz
    have hVRange : V ∈ range U := hU ▸ Set.mem_insert_of_mem _ hV
    obtain ⟨k, rfl⟩ := hVRange
    exact ⟨k, hzV, hVO⟩

/-- The set of points whose orbit meets an open set is open. -/
theorem orbit_hit_isOpen [TopologicalSpace X] [ContinuousSMul G X]
    {U : Set X} (hU : IsOpen U) : IsOpen {x : X | ∃ g : G, g • x ∈ U} := by
  have hEq : {x : X | ∃ g : G, g • x ∈ U} = ⋃ g : G, (fun x : X ↦ g • x) ⁻¹' U := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage]
  rw [hEq]
  exact isOpen_iUnion fun g ↦ hU.preimage (continuous_const_smul g)

/-- Fusion realizes all the stage closures of a compatible tuple by the same orbit,
and that orbit is outside the locally closed locus at every stage. -/
theorem exists_orbit_of_compatibleOrbitClosures (t : ℕ → TopologicalSpace X)
    (hIncreasing : Antitone t) (hPolish : ∀ n, @PolishSpace X (t n))
    (hAction : ∀ n, @ContinuousSMul G X _ tG (t n))
    (C : CompatibleOrbitClosures G t) :
    ∃ x : X, ∀ n, @closure X (t n) (MulAction.orbit G x) = (C.val n).val ∧
      x ∉ @locallyClosedOrbitLocus G X _ _ (t n) := by
  classical
  let B (n : ℕ) : Set X := (C.val n).val
  have hGood (n : ℕ) :
      ∃ y : X, y ∉ @locallyClosedOrbitLocus G X _ _ (t n) ∧
        B n = @closure X (t n) (MulAction.orbit G y) := (C.val n).property
  choose r hr hB using hGood
  have hClosed (n : ℕ) : @IsClosed X (t n) (B n) := by
    rw [hB n]
    exact @isClosed_closure X (t n) (MulAction.orbit G (r n))
  have hNonempty : (B 0).Nonempty := by
    letI : TopologicalSpace X := t 0
    exact ⟨r 0, (hB 0).symm ▸ subset_closure (MulAction.mem_orbit_self (r 0))⟩
  have hCompat (n : ℕ) : @closure X (t n) (B (n + 1)) = B n := C.property n
  have hCoarsen (i n : ℕ) (hi : i ≤ n) : @closure X (t i) (B n) = B i := by
    induction n, hi using Nat.le_induction with
    | base => exact @IsClosed.closure_eq X (t i) (B i) (hClosed i)
    | succ n hi ih =>
      calc
        @closure X (t i) (B (n + 1)) =
            @closure X (t i) (@closure X (t n) (B (n + 1))) :=
          (coarsen_closure_eq (hIncreasing hi) _).symm
        _ = @closure X (t i) (B n) := congrArg (@closure X (t i)) (hCompat n)
        _ = B i := ih
  have hBases (i : ℕ) :
      ∃ U : ℕ → Set X, (∀ k, @IsOpen X (t i) (U k)) ∧
        ∀ O : Set X, @IsOpen X (t i) O → ∀ z ∈ O, ∃ k, z ∈ U k ∧ U k ⊆ O := by
    letI := t i
    letI := hPolish i
    exact exists_nat_open_basis
  choose U hU hBasis using hBases
  let W (i k : ℕ) : Set X :=
    if (U i k ∩ B i).Nonempty then {x | ∃ g : G, g • x ∈ U i k} else univ
  have hW (i k : ℕ) : @IsOpen X (t i) (W i k) := by
    letI := t i
    letI := hAction i
    by_cases h : (U i k ∩ B i).Nonempty
    · simpa only [W, if_pos h] using (orbit_hit_isOpen (G := G) (hU i k))
    · simpa only [W, if_neg h] using (isOpen_univ : @IsOpen X (t i) univ)
  have hWDense (n i k : ℕ) (hi : i ≤ n) :
      @Dense (B n) ((t n).induced Subtype.val) (Subtype.val ⁻¹' W i k) := by
    letI := t n
    by_cases h : (U i k ∩ B i).Nonempty
    · have hHit := h
      obtain ⟨z, hzU, hzB⟩ := hHit
      have hOrbitCl : @closure X (t i) (MulAction.orbit G (r n)) = B i :=
        (coarsen_closure_eq (hIncreasing hi) _).symm.trans
          ((congrArg (@closure X (t i)) (hB n).symm).trans (hCoarsen i n hi))
      have hzCl : z ∈ @closure X (t i) (MulAction.orbit G (r n)) := hOrbitCl.symm ▸ hzB
      obtain ⟨w, hwU, hwOrbit⟩ :=
        ((@mem_closure_iff X (t i) z (MulAction.orbit G (r n))).1 hzCl) _ (hU i k) hzU
      have hImage : MulAction.orbit G (r n) ⊆
          (Subtype.val : B n → X) '' (Subtype.val ⁻¹' W i k) := by
        intro y hy
        have hyB : y ∈ B n := (hB n).symm ▸ subset_closure hy
        have hOrbit : MulAction.orbit G y = MulAction.orbit G (r n) :=
          MulAction.orbit_eq_iff.2 hy
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (hOrbit.symm ▸ hwOrbit)
        have hyW : y ∈ W i k := by
          rw [show W i k = {x | ∃ g : G, g • x ∈ U i k} from if_pos h]
          exact ⟨g, hg.symm ▸ hwU⟩
        exact ⟨⟨y, hyB⟩, hyW, rfl⟩
      exact Subtype.dense_iff.2 fun y hy ↦ closure_mono hImage (hB n ▸ hy)
    · simpa only [W, if_neg h, preimage_univ] using (dense_univ : Dense (univ : Set (B n)))
  obtain ⟨x, hxB, hxW⟩ :=
    exists_point_of_compatible_closures t hIncreasing hPolish B hClosed hNonempty hCompat W hW hWDense
  have hClosure (i : ℕ) : @closure X (t i) (MulAction.orbit G x) = B i := by
    letI := t i
    letI := hAction i
    apply Set.Subset.antisymm
    · apply closure_minimal ?_ (hClosed i)
      intro z hz
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 hz
      have hxCl : x ∈ closure (MulAction.orbit G (r i)) := hB i ▸ hxB i
      have hgCl : g • x ∈ closure (MulAction.orbit G (r i)) :=
        smul_closure_orbit_subset g (r i) ⟨x, hxCl, rfl⟩
      exact (hB i).symm ▸ hgCl
    · intro z hz
      apply mem_closure_iff.2
      intro O hO hzO
      obtain ⟨k, hzU, hUO⟩ := hBasis i O hO z hzO
      have hHit : (U i k ∩ B i).Nonempty := ⟨z, hzU, hz⟩
      have hxHit : ∃ g : G, g • x ∈ U i k := by
        simpa only [W, if_pos hHit, Set.mem_ofPred_eq] using hxW i k
      obtain ⟨g, hg⟩ := hxHit
      exact ⟨g • x, hUO hg, MulAction.mem_orbit_iff.2 ⟨g, rfl⟩⟩
  refine ⟨x, fun i ↦ ⟨hClosure i, ?_⟩⟩
  letI := t i
  intro hxLocal
  have hxOrbitLocal : IsLocallyClosed (MulAction.orbit G x) := hxLocal
  have hOrbit := orbit_eq_of_closure_eq_of_isLocallyClosed hxOrbitLocal
    ((hClosure i).trans (hB i))
  apply hr i
  change IsLocallyClosed (MulAction.orbit G (r i))
  exact hOrbit ▸ hxOrbitLocal

/-- The underlying map of the inverse-limit lemma is surjective. -/
theorem orbitClosureCoordinates_surjective (t : ℕ → TopologicalSpace X)
    (hIncreasing : Antitone t) (hPolish : ∀ n, @PolishSpace X (t n))
    (hAction : ∀ n, @ContinuousSMul G X _ tG (t n))
    (hJoinPolish : @PolishSpace X (iInf t)) (hJoinAction : @ContinuousSMul G X _ tG (iInf t))
    (K : @ClosedOrbitCover G X _ _ (t 0)) :
    Function.Surjective (orbitClosureCoordinates t hIncreasing hPolish hAction hJoinPolish hJoinAction K) := by
  intro C
  obtain ⟨x, hx⟩ := exists_orbit_of_compatibleOrbitClosures t hIncreasing hPolish hAction C
  obtain ⟨_, _, _, _, hLocus⟩ := smoothHull_countable_join (t 0) t (hPolish 0)
    hPolish (fun n ↦ hIncreasing (Nat.zero_le n)) hIncreasing hAction K
  have hxJoin : x ∉ @locallyClosedOrbitLocus G X _ _ (iInf t) := by
    rw [hLocus]
    intro h
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
    exact (hx n).2 hn
  let D : GoodOrbitClosure G (iInf t) :=
    ⟨@closure X (iInf t) (MulAction.orbit G x), x, hxJoin, rfl⟩
  refine ⟨D, Subtype.ext ?_⟩
  funext n
  apply Subtype.ext
  change @closure X (t n) (@closure X (iInf t) (MulAction.orbit G x)) = (C.val n).val
  exact (coarsen_closure_eq (iInf_le t n) _).trans (hx n).1

end OrbitClosures

end Papers.DixmierSpectra260926319v2.Certificate

end
