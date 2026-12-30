module

public import Toolkit.Foundations.Topology.ProjectionKeeping
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Analytic sets and projection-keeping maps

Let I be a countable partially ordered set. The iterated perfect sets in C^I have the following
Ramsey property: for each analytic set N and each projection-keeping map p there is a
projection-keeping map q such that the range of p ∘ q is contained in N or disjoint from N
(`ProjectionKeeping.exists_forall_notMem_or_forall_mem`). In the first case, if N is the projection
of an analytic set B in a product with a Polish space, then B has a continuous uniformization on the
range (`ProjectionKeeping.exists_forall_notMem_or_uniformization`).

This is the analogue for iterated perfect sets of the theorem that Sacks forcing has the continuous
reading of names. The proof is a fusion that also constructs the uniformization, so it doesn't use
absoluteness or the determinacy of games. -/

@[expose] public section

open Set Topology Filter MeasureTheory

namespace Toolkit.Foundations.Topology

namespace ProjectionKeeping

universe u v

variable {I : Type u} [Preorder I] [Countable I]

omit [Preorder I] in
/-- A sequence with [aₖ in the cell of b of the stage k](hyp:h) [converges to b](goal). -/
theorem tendsto_of_sameCell_stageSet {a : ℕ → CantorPower I} {b : CantorPower I}
    (h : ∀ k, SameCell (stageSet I k) k (a k) b) : Tendsto a atTop (𝓝 b) := by
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun k ↦ ?_
  obtain ⟨m, hm⟩ := exists_mem_stageSet i
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (max m (k + 1))] with l hl
  exact (h l i (stageSet_mono ((le_max_left _ _).trans hl) hm) k
    ((Nat.lt_succ_self k).trans_le ((le_max_right _ _).trans hl))).symm

/-- If [for each k and each p there is q such that the range of p ∘ q is disjoint from
Nₖ](hyp:h), then [for each p there is q such that the range of p ∘ q is disjoint from all sets
Nₖ](goal). -/
theorem exists_forall_notMem_of_forall {N : ℕ → Set (CantorPower I)}
    (h : ∀ k (p : ProjectionKeeping I), ∃ q : ProjectionKeeping I, ∀ u, p (q u) ∉ N k)
    (p₀ : ProjectionKeeping I) : ∃ q : ProjectionKeeping I, ∀ k u, p₀ (q u) ∉ N k := by
  obtain ⟨p, q, F, n, x, P, r, h0, hp, -, hT, -, -, -, -, -, -, hP⟩ := exists_fusion
    (S := Unit) (fun _ _ _ _ _ ↦ True) (fun k p _ _ _ q _ ↦ ∀ u, p (q u) ∉ N k)
    (fun k p F n _ _ ↦ by
      obtain ⟨q, hq, hq'⟩ := exists_keeps_forall (ι := Cells F n) (F := F) (n := n)
        (fun s q ↦ ∀ u, SameCell F n s.1 u → p (q u) ∉ N k)
        (fun s q q' _ hq' h u hu ↦ h _ (hu.trans (hq' u))) (fun s q _ ↦ by
          obtain ⟨m, hm⟩ := h k ((p.comp q).comp (insert F n s.1))
          obtain ⟨q', hq', h'⟩ := exists_keeps_cell F n s.1 m
          refine ⟨q', hq', fun u hu ↦ ?_⟩
          have h2 := DFunLike.congr_fun h' (shift F n u)
          rw [comp_apply, insert_shift hu] at h2
          rw [comp_apply, h2]
          exact hm _)
      exact ⟨q, (), hq, fun u ↦ hq' (cell F n u) u (sameCell_cell F n u), fun _ _ _ _ ↦ trivial⟩)
    p₀ () fun _ _ ↦ trivial
  refine ⟨r 0, fun k u hu ↦ hT k (r (k + 1) u) ?_⟩
  have h1 : p₀ (r 0 u) = P u := by rw [(hP 0).1, h0]; rfl
  have h2 : p k (q k (r (k + 1) u)) = P u := by rw [(hP (k + 1)).1, hp]; rfl
  rwa [h2, ← h1]

section Accept

variable (β : (ℕ → ℕ) → CantorPower I)

/-- [The range of each refinement of p meets the image under β of the sequences that start with the
first k values of σ](goal). -/
def Accept (p : ProjectionKeeping I) (k : ℕ) (σ : ℕ → ℕ) : Prop :=
  ∀ q : ProjectionKeeping I, ∃ (u : CantorPower I) (w : ℕ → ℕ), (∀ i < k, w i = σ i) ∧ β w = p (q u)

variable {β}

omit [Countable I] in
theorem Accept.comp {p : ProjectionKeeping I} {k : ℕ} {σ : ℕ → ℕ} (h : Accept β p k σ)
    (m : ProjectionKeeping I) : Accept β (p.comp m) k σ := fun q ↦ h (m.comp q)

theorem Accept.succ {p : ProjectionKeeping I} {k : ℕ} {σ : ℕ → ℕ} (h : Accept β p k σ) :
    ∃ (q : ProjectionKeeping I) (d : ℕ), Accept β (p.comp q) (k + 1) (Function.update σ k d) := by
  by_contra hcon
  simp only [not_exists, Accept, not_forall] at hcon
  obtain ⟨q, hq⟩ := exists_forall_notMem_of_forall
    (N := fun d ↦ {x | ∃ w : ℕ → ℕ, (∀ i < k, w i = σ i) ∧ w k = d ∧ β w = p x})
    (fun d p' ↦ by
      obtain ⟨q', hq'⟩ := hcon p' d
      refine ⟨q', fun u ⟨w, hw, hwk, hβ⟩ ↦ hq' u w ⟨fun i hi ↦ ?_, hβ⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [Function.update_of_ne hi.ne, hw i hi]
      · rw [Function.update_self, hwk]) (.id I)
  obtain ⟨u, w, hw, hβ⟩ := h q
  exact hq (w k) u ⟨w, hw, rfl, hβ⟩

/-- For [a continuous map β of the Baire space to C^I](hyp:hβ) and a projection-keeping map p
[there is a projection-keeping map q such that the range of p ∘ q is disjoint from the range of β or
β has a continuous section on it](goal). -/
theorem exists_forall_ne_or_section (hβ : Continuous β) (p₀ : ProjectionKeeping I) :
    ∃ q : ProjectionKeeping I, (∀ u w, β w ≠ p₀ (q u)) ∨
      ∃ z : CantorPower I → ℕ → ℕ, Continuous z ∧ ∀ u, β (z u) = p₀ (q u) := by
  by_cases h0 : ∃ q : ProjectionKeeping I, ∀ u w, β w ≠ p₀ (q u)
  · obtain ⟨q, hq⟩ := h0
    exact ⟨q, .inl hq⟩
  have hacc : Accept β p₀ 0 0 := by
    intro q
    by_contra hcon
    exact h0 ⟨q, fun u w h ↦ hcon ⟨u, w, by simp, h⟩⟩
  obtain ⟨p, q, F, n, x, P, r, hp0, -, -, hT, hInv, -, -, -, -, hosc, hP⟩ := exists_fusion
    (S := CantorPower I → ℕ → ℕ)
    (fun k p F n z ↦ (∀ u v, SameCell F n u v → z u = z v) ∧
      ∀ u, Accept β (p.comp (insert F n u)) k (z u))
    (fun k _ _ _ z _ z' ↦ ∀ u, ∀ i < k, z' u i = z u i)
    (fun k p F n z hz ↦ by
      obtain ⟨q, hq, hq'⟩ := exists_keeps_forall (ι := Cells F n) (F := F) (n := n)
        (fun s q ↦ ∃ d, Accept β ((p.comp q).comp (insert F n s.1)) (k + 1)
          (Function.update (z s.1) k d))
        (fun s q q' _ hq' ⟨d, hd⟩ ↦ by
          obtain ⟨m, hm⟩ := hq'.exists_comp_insert s.1
          refine ⟨d, ?_⟩
          have h1 : (p.comp (q.comp q')).comp (insert F n s.1) =
              ((p.comp q).comp (insert F n s.1)).comp m := by
            rw [comp_assoc, comp_assoc q, hm]; rfl
          rw [h1]
          exact hd.comp m)
        (fun s q hq ↦ by
          obtain ⟨m, hm⟩ := hq.exists_comp_insert s.1
          have h1 : (p.comp q).comp (insert F n s.1) = (p.comp (insert F n s.1)).comp m := by
            rw [comp_assoc, hm]; rfl
          obtain ⟨m', d, hd⟩ := (h1 ▸ (hz.2 s.1).comp m : Accept β _ k (z s.1)).succ
          obtain ⟨q', hq', h'⟩ := exists_keeps_cell F n s.1 m'
          refine ⟨q', hq', d, ?_⟩
          have h2 : (p.comp (q.comp q')).comp (insert F n s.1) =
              ((p.comp q).comp (insert F n s.1)).comp m' := by
            rw [comp_assoc, comp_assoc q, h']; rfl
          rwa [h2])
      choose d hd using hq'
      refine ⟨q, fun u ↦ Function.update (z u) k (d (cell F n u)), hq,
        fun u i hi ↦ Function.update_of_ne hi.ne _ _, fun F' n' hF hn ↦ ⟨fun u v huv ↦ ?_,
          fun u ↦ ?_⟩⟩
      · have h := huv.mono hF hn
        simp only [hz.1 u v h, cell_eq h]
      · have hs := sameCell_cell F n u
        obtain ⟨m, hm⟩ := exists_eq_insert_comp (F := F) (n := n) (s := (cell F n u).1)
          (g := insert F' n' u) fun v ↦ hs.trans ((sameCell_insert F' n' u v).mono hF hn)
        change Accept β ((p.comp q).comp (insert F' n' u)) (k + 1)
          (Function.update (z u) k (d (cell F n u)))
        rw [hm, ← hz.1 _ _ hs]
        exact (hd (cell F n u)).comp m)
    p₀ (fun _ ↦ 0) fun F n ↦ ⟨fun _ _ _ ↦ rfl, fun u ↦ hacc.comp _⟩
  -- the values of the labels are constant from some stage on
  have hstab (u : CantorPower I) (i : ℕ) : ∀ k, i < k → x k u i = x (i + 1) u i := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [hT k u i hk, ih]
  let z (u : CantorPower I) (i : ℕ) : ℕ := x (i + 1) u i
  refine ⟨r 0, .inr ⟨z, continuous_pi fun i ↦ ?_, fun u ↦ ?_⟩⟩
  · refine IsLocallyConstant.continuous (IsLocallyConstant.iff_exists_open _ |>.2 fun u ↦
      ⟨{v | SameCell (F (i + 1)) (n (i + 1)) u v}, isOpen_sameCell _ _ _, SameCell.refl _ _ _,
        fun v hv ↦ ?_⟩)
    exact (congrFun ((hInv (i + 1)).1 u v hv) i).symm
  · have h1 : p₀ (r 0 u) = P u := by rw [(hP 0).1, hp0]; rfl
    rw [h1]
    choose y w hw hβw using fun k ↦ (hInv k).2 u (.id I)
    have hw' : Tendsto w atTop (𝓝 (z u)) := by
      refine tendsto_pi_nhds.2 fun i ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop i] with k hk
      exact ((hw k i hk).trans (hstab u i k hk)).symm
    refine tendsto_nhds_unique ((hβ.tendsto _).comp hw') (tendsto_of_sameCell_stageSet fun k ↦ ?_)
    rw [Function.comp_apply, hβw k, (hP k).1]
    exact hosc k _ _ ((sameCell_insert (F k) (n k) u _).symm.trans ((hP k).2 u))

end Accept

/-- **Continuous uniformization**: let B be [an analytic set](hyp:hB) in the product of C^I and
[a topological space](hyp:_hZ) Z. For each projection-keeping map p [there is a projection-keeping
map q such that the range of p ∘ q is disjoint from the projection of B or B has a continuous
uniformization on it](goal). -/
theorem exists_forall_notMem_or_uniformization {Z : Type v} [_hZ : TopologicalSpace Z]
    {B : Set (CantorPower I × Z)} (hB : AnalyticSet B) (p : ProjectionKeeping I) :
    ∃ q : ProjectionKeeping I, (∀ u z, (p (q u), z) ∉ B) ∨
      ∃ z : CantorPower I → Z, Continuous z ∧ ∀ u, (p (q u), z u) ∈ B := by
  rw [AnalyticSet] at hB
  rcases hB with rfl | ⟨γ, hγ, rfl⟩
  · exact ⟨.id I, .inl fun _ _ ↦ notMem_empty _⟩
  obtain ⟨q, h | ⟨z, hz, h⟩⟩ := exists_forall_ne_or_section (continuous_fst.comp hγ) p
  · refine ⟨q, .inl ?_⟩
    rintro u z ⟨w, hw⟩
    exact h u w (congrArg Prod.fst hw)
  · refine ⟨q, .inr ⟨fun u ↦ (γ (z u)).2, continuous_snd.comp (hγ.comp hz), fun u ↦ ⟨z u, ?_⟩⟩⟩
    exact Prod.ext (h u) rfl

/-- **The Ramsey property**: for [an analytic set N in C^I](hyp:hN) and a projection-keeping map p
[there is a projection-keeping map q such that the range of p ∘ q is disjoint from N or contained in
N](goal). -/
theorem exists_forall_notMem_or_forall_mem {N : Set (CantorPower I)} (hN : AnalyticSet N)
    (p : ProjectionKeeping I) :
    ∃ q : ProjectionKeeping I, (∀ u, p (q u) ∉ N) ∨ ∀ u, p (q u) ∈ N := by
  rw [AnalyticSet] at hN
  rcases hN with rfl | ⟨β, hβ, rfl⟩
  · exact ⟨.id I, .inl fun _ ↦ notMem_empty _⟩
  obtain ⟨q, h | ⟨z, -, h⟩⟩ := exists_forall_ne_or_section hβ p
  · exact ⟨q, .inl fun u ⟨w, hw⟩ ↦ h u w hw⟩
  · exact ⟨q, .inr fun u ↦ ⟨z u, h u⟩⟩

/-- If [the range of each refinement of p meets the analytic set N](hyp:h), then [the range of some
refinement is contained in N](goal). -/
theorem exists_forall_mem_of_forall_exists {N : Set (CantorPower I)} (hN : AnalyticSet N)
    (p : ProjectionKeeping I) (h : ∀ q : ProjectionKeeping I, ∃ u, p (q u) ∈ N) :
    ∃ q : ProjectionKeeping I, ∀ u, p (q u) ∈ N := by
  obtain ⟨q, hq | hq⟩ := exists_forall_notMem_or_forall_mem hN p
  · obtain ⟨u, hu⟩ := h q
    exact absurd hu (hq u)
  · exact ⟨q, hq⟩

/-- If [the range of each refinement of p leaves the analytic set N](hyp:h), then [the range of some
refinement is disjoint from N](goal). -/
theorem exists_forall_notMem_of_forall_exists {N : Set (CantorPower I)} (hN : AnalyticSet N)
    (p : ProjectionKeeping I) (h : ∀ q : ProjectionKeeping I, ∃ u, p (q u) ∉ N) :
    ∃ q : ProjectionKeeping I, ∀ u, p (q u) ∉ N := by
  obtain ⟨q, hq | hq⟩ := exists_forall_notMem_or_forall_mem hN p
  · exact ⟨q, hq⟩
  · obtain ⟨u, hu⟩ := h q
    exact absurd (hq u) hu

end ProjectionKeeping

end Toolkit.Foundations.Topology
