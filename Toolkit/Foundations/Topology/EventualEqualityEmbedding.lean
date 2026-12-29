module

public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Eventual equality embeds into meagre orbit relations with a dense orbit

Let a group act by homeomorphisms on a Polish space. If there is a dense orbit and the orbit
relation is meagre, then there is a continuous injection of the Cantor space which reduces eventual
equality of binary sequences to the orbit relation (H. Becker and A. S. Kechris, *The descriptive
set theory of Polish group actions*, Theorem 3.4.5).

The proof builds open sets V₀ ⊇ V₁ ⊇ … and elements γ₀, γ₁, … of the group. The value at a sequence
x is the common point of the sets γ₀^{x₀} ⋯ γₙ₋₁^{xₙ₋₁} Vₙ. At each step one avoids one more closed
nowhere dense set in the square, for all the finitely many products of the earlier elements.
-/

@[expose] public section

namespace Toolkit.Foundations.Topology

open Set _root_.Topology Pointwise

variable {G X : Type*} [Group G] [MulAction G X]

/-- [A meagre set lies in the union of an increasing sequence of closed sets with dense
complement](goal). -/
theorem exists_monotone_closed_of_isMeagre {Y : Type*} [TopologicalSpace Y] {M : Set Y}
    (hM : IsMeagre M) :
    ∃ F : ℕ → Set Y, Monotone F ∧ (∀ n, IsClosed (F n) ∧ Dense (F n)ᶜ) ∧ M ⊆ ⋃ n, F n := by
  obtain ⟨S, hS, hSc, hMS⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hM
  obtain ⟨s, hs⟩ := (hSc.insert ∅).exists_eq_range (insert_nonempty _ _)
  have hsn (n : ℕ) : IsNowhereDense (s n) := by
    have h : s n ∈ insert ∅ S := hs ▸ mem_range_self n
    obtain h | h := h
    · rw [h]
      exact isNowhereDense_empty
    · exact hS _ h
  have hd (n : ℕ) : Dense (closure (s n))ᶜ := by
    rw [← interior_eq_empty_iff_dense_compl]
    exact hsn n
  refine ⟨fun n ↦ ⋃ k ∈ Finset.range (n + 1), closure (s k), fun m n h ↦ ?_, fun n ↦ ⟨?_, ?_⟩,
    fun x hx ↦ ?_⟩
  · exact biUnion_subset_biUnion_left fun k hk ↦
      Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (Nat.succ_le_succ h))
  · exact isClosed_biUnion_finset fun k _ ↦ isClosed_closure
  · rw [compl_iUnion₂]
    induction n + 1 with
    | zero => simp
    | succ m ih =>
      have h : (⋂ k ∈ Finset.range (m + 1), (closure (s k))ᶜ) =
          (⋂ k ∈ Finset.range m, (closure (s k))ᶜ) ∩ (closure (s m))ᶜ := by
        ext x
        simp only [mem_iInter, Finset.mem_range, mem_inter_iff]
        exact ⟨fun h ↦ ⟨fun i hi ↦ h i (hi.trans (Nat.lt_succ_self m)), h m (Nat.lt_succ_self m)⟩,
          fun h i hi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (h.1 i) fun e ↦ e ▸ h.2⟩
      rw [h]
      exact ih.inter_of_isOpen_right (hd m) isClosed_closure.isOpen_compl
  · obtain ⟨t, ht, hxt⟩ := hMS hx
    obtain ⟨n, rfl⟩ : t ∈ range s := hs ▸ mem_insert_of_mem _ ht
    exact mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr
      ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), subset_closure hxt⟩⟩

section Step

variable [MetricSpace X] [ContinuousConstSMul G X]

/-- One step of the construction: [a new group element γ and a smaller open set V'](goal). For all
products p and q of the earlier elements, the sets p V' and q γ V' are small, and their product
avoids the closed set F. -/
theorem exists_smul_step (hdense : ∃ x : X, Dense {y : X | ∃ g : G, g • x = y})
    {F : Set (X × X)} (hF : IsClosed F) (hFd : Dense Fᶜ) {P : Set G} (hP : P.Finite) {V : Set X}
    (hV : IsOpen V) (hVn : V.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ (γ : G) (V' : Set X), IsOpen V' ∧ V'.Nonempty ∧ closure V' ⊆ V ∧ closure (γ • V') ⊆ V ∧
      (∀ p ∈ P, ∀ x ∈ V', ∀ y ∈ V', dist (p • x) (p • y) ≤ ε ∧
        dist ((p * γ) • x) ((p * γ) • y) ≤ ε) ∧
      ∀ p ∈ P, ∀ q ∈ P, ∀ x ∈ V', ∀ y ∈ V', (p • x, (q * γ) • y) ∉ F ∧
        ((q * γ) • y, p • x) ∉ F := by
  -- The pairs in V × V whose translates avoid F form a set which is open and meets each open set.
  let W (r : G × G) : Set (X × X) := {z | (r.1 • z.1, r.2 • z.2) ∉ F ∧ (r.2 • z.2, r.1 • z.1) ∉ F}
  have hWo (r : G × G) : IsOpen (W r) := by
    have h1 : Continuous fun z : X × X ↦ (r.1 • z.1, r.2 • z.2) := by fun_prop
    have h2 : Continuous fun z : X × X ↦ (r.2 • z.2, r.1 • z.1) := by fun_prop
    exact (hF.isOpen_compl.preimage h1).inter (hF.isOpen_compl.preimage h2)
  have hWd (r : G × G) : Dense (W r) := by
    let h : X × X ≃ₜ X × X := (Homeomorph.smul r.1).prodCongr (Homeomorph.smul r.2)
    exact (hFd.preimage h.isOpenMap).inter_of_isOpen_left
      (hFd.preimage (h.trans (Homeomorph.prodComm X X)).isOpenMap)
      (hF.isOpen_compl.preimage h.continuous)
  have hWP : IsOpen (⋂ r ∈ P ×ˢ P, W r) ∧ Dense (⋂ r ∈ P ×ˢ P, W r) := by
    refine Set.Finite.induction_on _ (hP.prod hP) ?_ fun {r T} _ _ ih ↦ ?_
    · simp
    · rw [biInter_insert]
      exact ⟨(hWo r).inter ih.1, (hWd r).inter_of_isOpen_left ih.2 (hWo r)⟩
  obtain ⟨x₀, hx₀⟩ := hdense
  have hd2 : Dense ({y : X | ∃ g : G, g • x₀ = y} ×ˢ {y : X | ∃ g : G, g • x₀ = y}) := hx₀.prod hx₀
  obtain ⟨⟨_, _⟩, ⟨⟨hhV, hkV⟩, hW⟩, ⟨h, rfl⟩, ⟨k, rfl⟩⟩ := hd2.inter_open_nonempty _
    ((hV.prod hV).inter hWP.1) (hWP.2.inter_open_nonempty _ (hV.prod hV) (hVn.prod hVn))
  have hk : k • x₀ = (k * h⁻¹) • h • x₀ := by rw [mul_smul, inv_smul_smul]
  rw [hk] at hkV hW
  generalize k * h⁻¹ = γ at hkV hW
  generalize h • x₀ = x at hhV hkV hW
  -- All conditions hold near x.
  have h1 : ∀ᶠ y in 𝓝 x, y ∈ V ∧ γ • y ∈ V :=
    Filter.Eventually.and (hV.mem_nhds hhV)
      ((continuous_const_smul γ).continuousAt.eventually (hV.mem_nhds hkV))
  have h2 : ∀ᶠ y in 𝓝 x, ∀ p ∈ P, dist (p • y) (p • x) < ε / 2 ∧
      dist ((p * γ) • y) ((p * γ) • x) < ε / 2 := by
    refine hP.eventually_all.mpr fun p _ ↦ ?_
    have hc (g : G) : ∀ᶠ y in 𝓝 x, dist (g • y) (g • x) < ε / 2 :=
      (continuous_const_smul g).continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hε))
    exact (hc p).and (hc (p * γ))
  have h3 : ∀ᶠ z in 𝓝 (x, x), ∀ r ∈ P ×ˢ P, (z.1, γ • z.2) ∈ W r := by
    refine (hP.prod hP).eventually_all.mpr fun r hr ↦ ?_
    have hc : Continuous fun z : X × X ↦ (z.1, γ • z.2) := by fun_prop
    exact hc.continuousAt.eventually ((hWo r).mem_nhds (mem_iInter₂.mp hW r hr))
  rw [nhds_prod_eq] at h3
  obtain ⟨U, hU, hU'⟩ := Filter.mem_prod_same_iff.mp h3
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (h1.and h2) hU)
  have hsub : closure (Metric.ball x (δ / 2)) ⊆ Metric.ball x δ :=
    Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (half_lt_self hδ))
  have hin {y : X} (hy : y ∈ Metric.ball x (δ / 2)) := hball (hsub (subset_closure hy))
  refine ⟨γ, Metric.ball x (δ / 2), Metric.isOpen_ball, ⟨x, Metric.mem_ball_self (half_pos hδ)⟩,
    fun y hy ↦ (hball (hsub hy)).1.1.1, ?_, fun p hp y hy z hz ↦ ?_, fun p hp q hq y hy z hz ↦ ?_⟩
  · rw [closure_smul]
    rintro _ ⟨y, hy, rfl⟩
    exact (hball (hsub hy)).1.1.2
  · have h4 := (hin hy).1.2 p hp
    have h5 := (hin hz).1.2 p hp
    constructor
    · linarith [dist_triangle_right (p • y) (p • z) (p • x)]
    · linarith [dist_triangle_right ((p * γ) • y) ((p * γ) • z) ((p * γ) • x)]
  · have h6 := hU' (mk_mem_prod (hin hy).2 (hin hz).2) (p, q) ⟨hp, hq⟩
    simpa only [W, mem_ofPred_eq, mul_smul] using h6

end Step

/-- **Eventual equality embeds into a meagre orbit relation with a dense orbit**: let a group act on
a Polish space [by homeomorphisms](hyp:hcont), [with a dense orbit](hyp:hdense) and [with a meagre
orbit relation](hyp:hmeagre). Then [there is a continuous injective map f on the Cantor space such
that two sequences agree from some point on if and only if their images lie in the same
orbit](goal). -/
theorem exists_continuous_embedding_eventuallyEq_orbit [TopologicalSpace X] [PolishSpace X]
    (hcont : ∀ g : G, Continuous fun x : X ↦ g • x)
    (hdense : ∃ x : X, Dense {y : X | ∃ g : G, g • x = y})
    (hmeagre : IsMeagre {p : X × X | ∃ g : G, g • p.1 = p.2}) :
    ∃ f : (ℕ → Bool) → X, Continuous f ∧ Function.Injective f ∧
      ∀ a b, (∃ N, ∀ n, N ≤ n → a n = b n) ↔ ∃ g : G, g • f a = f b := by
  classical
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable X
  have _ : ContinuousConstSMul G X := ⟨hcont⟩
  obtain ⟨F₀, hF₀m, hF₀, hF₀E⟩ := exists_monotone_closed_of_isMeagre hmeagre
  -- Each closed set may be enlarged by the diagonal.
  have hdiag : Dense (diagonal X)ᶜ := by
    have h : diagonal X ⊆ {p : X × X | ∃ g : G, g • p.1 = p.2} :=
      fun p (hp : p.1 = p.2) ↦ ⟨1, by rw [one_smul, hp]⟩
    exact dense_of_mem_residual (hmeagre.mono h)
  let F (n : ℕ) : Set (X × X) := F₀ n ∪ diagonal X
  have hFm : Monotone F := fun m n h ↦ union_subset_union_left _ (hF₀m h)
  have hF (n : ℕ) : IsClosed (F n) ∧ Dense (F n)ᶜ := by
    refine ⟨(hF₀ n).1.union isClosed_diagonal, ?_⟩
    rw [compl_union]
    exact (hF₀ n).2.inter_of_isOpen_left hdiag (hF₀ n).1.isOpen_compl
  have hFE : {p : X × X | ∃ g : G, g • p.1 = p.2} ⊆ ⋃ n, F n :=
    hF₀E.trans (iUnion_mono fun n ↦ subset_union_left)
  obtain ⟨x₀, hx₀⟩ := hdense
  -- The recursion on pairs of a finite set of products and an open set.
  let State := {s : Set G × Set X // s.1.Finite ∧ IsOpen s.2 ∧ s.2.Nonempty}
  have hstep (n : ℕ) (s : State) := exists_smul_step ⟨x₀, hx₀⟩ (hF n).1 (hF n).2 s.2.1 s.2.2.1
    s.2.2.2 (ε := (1 / 2) ^ n) (by positivity)
  choose γ V hVo hVn hV1 hV2 hV3 hV4 using hstep
  let σ : ℕ → State := fun n ↦ Nat.rec ⟨({1}, univ), finite_singleton 1, isOpen_univ, ⟨x₀, trivial⟩⟩
    (fun n s ↦ ⟨(s.1.1 ∪ (· * γ n s) '' s.1.1, V n s), s.2.1.union (s.2.1.image _), hVo n s,
      hVn n s⟩) n
  let c (n : ℕ) : G := γ n (σ n)
  let U (n : ℕ) : Set X := (σ n).1.2
  -- The products of the chosen elements.
  let w : List Bool → G := fun l ↦ List.rec 1 (fun b l r ↦ r * if b then c l.length else 1) l
  have hw_cons (b : Bool) (l : List Bool) : w (b :: l) = w l * if b then c l.length else 1 := rfl
  have hwP (l : List Bool) : w l ∈ (σ l.length).1.1 := by
    induction l with
    | nil => exact mem_singleton _
    | cons b l ih =>
      cases b with
      | false =>
        exact Or.inl (by simpa only [hw_cons, Bool.false_eq_true, if_false, mul_one] using ih)
      | true => exact Or.inr ⟨w l, ih, rfl⟩
  let A (l : List Bool) : Set X := w l • U l.length
  have hU1 (n : ℕ) : closure (U (n + 1)) ⊆ U n := hV1 n (σ n)
  have hU2 (n : ℕ) : closure (c n • U (n + 1)) ⊆ U n := hV2 n (σ n)
  have hanti : CantorScheme.ClosureAntitone A := by
    intro l b
    have h : A (b :: l) = w l • (if b then c l.length else (1 : G)) • U (l.length + 1) := by
      change w (b :: l) • U (l.length + 1) = _
      rw [hw_cons, mul_smul]
    rw [h, closure_smul]
    refine smul_set_mono ?_
    cases b with
    | false =>
      simp only [Bool.false_eq_true, if_false, one_smul]
      exact hU1 _
    | true => exact hU2 _
  have hdist (n : ℕ) (x : ℕ → Bool) : ∀ y ∈ A (PiNat.res x (n + 1)), ∀ z ∈ A (PiNat.res x (n + 1)),
      dist y z ≤ (1 / 2) ^ n := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    have hP := hwP (PiNat.res x n)
    have hl := PiNat.res_length x n
    simp only [PiNat.res_succ, List.length_cons, hl] at hy hz hP
    have h := hV3 n (σ n) _ hP y hy z hz
    simp only [PiNat.res_succ, hw_cons, hl]
    cases x n with
    | false => simpa only [Bool.false_eq_true, if_false, mul_one] using h.1
    | true => exact h.2
  have hdiam : CantorScheme.VanishingDiam A := by
    intro x
    refine (Filter.tendsto_add_atTop_iff_nat 1).mp ?_
    have h1 : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) Filter.atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ bot_le)
      fun n ↦ Metric.ediam_le_of_forall_dist_le (hdist n x)
  have hne (l : List Bool) : (A l).Nonempty := (σ l.length).2.2.2.smul_set
  have hmap := hanti.map_of_vanishingDiam hdiam hne
  let f (x : ℕ → Bool) : X := (CantorScheme.inducedMap A).2 ⟨x, hmap ▸ mem_univ x⟩
  have hf (x : ℕ → Bool) (n : ℕ) : f x ∈ A (PiNat.res x n) := CantorScheme.map_mem _ n
  have hfu (x : ℕ → Bool) (y : X) (hy : ∀ n, y ∈ A (PiNat.res x n)) : y = f x := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    exact (hdist n x _ (hy (n + 1)) _ (hf x (n + 1))).trans hn.le
  -- At a place where the sequences differ, the pair of the values avoids F.
  have havoid (a b : ℕ → Bool) (n : ℕ) (hab : a n ≠ b n) : (f a, f b) ∉ F n := by
    obtain ⟨y, hy, hya⟩ := hf a (n + 1)
    obtain ⟨z, hz, hzb⟩ := hf b (n + 1)
    have hPa := hwP (PiNat.res a n)
    have hPb := hwP (PiNat.res b n)
    simp only [PiNat.res_succ, List.length_cons, PiNat.res_length, hw_cons] at hy hz hPa hPb hya hzb
    rw [← hya, ← hzb]
    cases ha : a n with
    | false =>
      have hb : b n = true := by
        cases hb : b n with
        | false => exact (hab (ha.trans hb.symm)).elim
        | true => rfl
      simp only [hb, Bool.false_eq_true, if_false, if_true, mul_one]
      exact (hV4 n (σ n) _ hPa _ hPb y hy z hz).1
    | true =>
      have hb : b n = false := by
        cases hb : b n with
        | false => rfl
        | true => exact (hab (ha.trans hb.symm)).elim
      simp only [hb, Bool.false_eq_true, if_false, if_true, mul_one]
      exact (hV4 n (σ n) _ hPb _ hPa z hz y hy).2
  have hinf (a b : ℕ → Bool) (hab : ∀ N, ∃ n, N ≤ n ∧ a n ≠ b n) : ¬ ∃ g : G, g • f a = f b := by
    intro h
    obtain ⟨N, hN⟩ := mem_iUnion.mp (hFE (show (f a, f b) ∈ _ from h))
    obtain ⟨n, hn, hne⟩ := hab N
    exact havoid a b n hne (hFm hn hN)
  -- Sequences which agree from some point on have values in the same orbit.
  have hsame (a b : ℕ → Bool) (N : ℕ) (hN : ∀ n, N ≤ n → a n = b n) :
      (w (PiNat.res b N) * (w (PiNat.res a N))⁻¹) • f a = f b := by
    have hw (n : ℕ) : w (PiNat.res b (N + n)) =
        w (PiNat.res b N) * (w (PiNat.res a N))⁻¹ * w (PiNat.res a (N + n)) := by
      induction n with
      | zero => simp only [add_zero, inv_mul_cancel_right]
      | succ n ih =>
        rw [← add_assoc, PiNat.res_succ, PiNat.res_succ, hw_cons, hw_cons, ih, PiNat.res_length,
          PiNat.res_length, hN (N + n) (Nat.le_add_right N n),
          mul_assoc _ (w (PiNat.res a (N + n)))]
    refine hfu b _ fun n ↦ ?_
    have h1 : (w (PiNat.res b N) * (w (PiNat.res a N))⁻¹) • f a ∈ A (PiNat.res b (N + n)) := by
      obtain ⟨y, hy, hya⟩ := hf a (N + n)
      refine ⟨y, by simpa only [PiNat.res_length] using hy, ?_⟩
      rw [← hya, hw n]
      exact mul_smul _ _ y
    have h2 (m : ℕ) : A (PiNat.res b (n + m)) ⊆ A (PiNat.res b n) := by
      induction m with
      | zero => exact subset_rfl
      | succ m ih =>
        rw [← add_assoc, PiNat.res_succ]
        exact (subset_closure.trans (hanti _ _)).trans ih
    exact h2 N (add_comm N n ▸ h1)
  refine ⟨f, ?_, fun a b hab ↦ ?_, fun a b ↦ ⟨fun ⟨N, hN⟩ ↦ ⟨_, hsame a b N hN⟩, fun h ↦ ?_⟩⟩
  · exact hdiam.map_continuous.comp (Continuous.subtype_mk continuous_id _)
  · by_contra hne
    obtain ⟨n, hn⟩ := Function.ne_iff.mp hne
    exact havoid a b n hn (Or.inr hab)
  · by_contra hcon
    push Not at hcon
    exact hinf a b hcon h

end Toolkit.Foundations.Topology
