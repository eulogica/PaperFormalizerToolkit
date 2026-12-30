module

public import Toolkit.Foundations.Topology.ProjectionKeeping

/-!
# Projection-keeping maps with countable support

Let I be a partially ordered set, possibly uncountable. A projection-keeping map p of the power C^I
of the Cantor space is supported on a subset A of I if p doesn't change the coordinates outside of
A, and the coordinates of p(u) in A depend only on the coordinates of u in A. The maps with a
countable support form a monoid. If I is a well-order, then this monoid with the order p ∘ q ≤ p
gives the countable-support iteration of Sacks forcing of length I.

The main result is the continuous reading of names (`ProjectionKeeping.exists_reading`): if
infinitely many decisions can each be made by passing from p to p ∘ q, then there is one map q such
that p ∘ q makes the n-th decision on each of finitely many cells, for all n. -/

@[expose] public section

open Set Topology

namespace Toolkit.Foundations.Topology

universe u v

namespace ProjectionKeeping

variable {I : Type u} [Preorder I] {p q : ProjectionKeeping I} {A : Set I}

/-- [The map p doesn't change the coordinates outside of A, and the coordinates of p(u) in A depend
only on those of u](goal). -/
structure SupportedOn (p : ProjectionKeeping I) (A : Set I) : Prop where
  eq_of_notMem : ∀ u, ∀ i ∉ A, p u i = u i
  congr : ∀ u v, (∀ i ∈ A, u i = v i) → ∀ i ∈ A, p u i = p v i

theorem SupportedOn.mono {B : Set I} (h : p.SupportedOn A) (hAB : A ⊆ B) : p.SupportedOn B where
  eq_of_notMem u i hi := h.eq_of_notMem u i fun h' ↦ hi (hAB h')
  congr u v huv i hi := by
    by_cases hiA : i ∈ A
    · exact h.congr u v (fun j hj ↦ huv j (hAB hj)) i hiA
    · rw [h.eq_of_notMem u i hiA, h.eq_of_notMem v i hiA, huv i hi]

theorem SupportedOn.id (A : Set I) : (ProjectionKeeping.id I).SupportedOn A :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ h ↦ h⟩

theorem SupportedOn.comp (hp : p.SupportedOn A) (hq : q.SupportedOn A) :
    (p.comp q).SupportedOn A where
  eq_of_notMem u i hi := (hp.eq_of_notMem _ i hi).trans (hq.eq_of_notMem u i hi)
  congr u v h := hp.congr _ _ (hq.congr u v h)

open scoped Classical in
/-- If [p](hyp:hp) and [p ∘ q](hyp:hpq) are supported on A, then [so is q](goal). -/
theorem SupportedOn.of_comp (hp : p.SupportedOn A) (hpq : (p.comp q).SupportedOn A) :
    q.SupportedOn A where
  eq_of_notMem u i hi := (hp.eq_of_notMem (q u) i hi).symm.trans (hpq.eq_of_notMem u i hi)
  congr u v h i hi := by
    let w : CantorPower I := fun i ↦ if i ∈ A then q u i else q v i
    have hw (i : I) (hi : i ∈ A) : w i = q u i := if_pos hi
    have hw' (i : I) (hi : i ∉ A) : w i = q v i := if_neg hi
    have h1 : p w = p (q v) := by
      funext j
      by_cases hj : j ∈ A
      · exact (hp.congr w (q u) hw j hj).trans (hpq.congr u v h j hj)
      · rw [hp.eq_of_notMem w j hj, hp.eq_of_notMem (q v) j hj, hw' j hj]
    rw [← hw i hi, p.injective h1]

theorem supportedOn_insert (F : Finset I) (n : ℕ) (s : CantorPower I) :
    (insert F n s).SupportedOn F where
  eq_of_notMem u i hi := funext fun k ↦ by simp [insert_apply, Finset.mem_coe.not.1 hi]
  congr u v h i hi := funext fun k ↦ by simp [insert_apply, h i hi]

theorem supportedOn_paste {F : Finset I} {n : ℕ} {s : CantorPower I} {g : ProjectionKeeping I}
    (hg : ∀ u, SameCell F n s (g u)) (h : g.SupportedOn A) (hF : (F : Set I) ⊆ A) :
    (paste F n s g hg).SupportedOn A where
  eq_of_notMem u i hi := by
    rw [paste_apply]
    by_cases ht : Test F n s i u
    · have h1 : i ∉ F := fun h' ↦ hi (hF h')
      rw [pasteFun_of_test ht, h.eq_of_notMem _ i hi]
      funext k
      simp [shift, h1]
    · exact pasteFun_of_not_test ht
  congr u v huv i hi := by
    rw [paste_apply, paste_apply]
    have ht : Test F n s i u ↔ Test F n s i v := test_congr fun j hj _ k _ ↦ by rw [huv j (hF hj)]
    by_cases htu : Test F n s i u
    · rw [pasteFun_of_test htu, pasteFun_of_test (ht.1 htu)]
      refine h.congr _ _ (fun j hj ↦ funext fun k ↦ ?_) i hi
      simp [shift, huv j hj]
    · rw [pasteFun_of_not_test htu, pasteFun_of_not_test fun h' ↦ htu (ht.2 h'), huv i hi]

theorem insert_congr {F : Finset I} {n : ℕ} {s t : CantorPower I} (h : SameCell F n s t) :
    insert F n s = insert F n t := by
  ext1 u
  funext i k
  by_cases hi : i ∈ F
  · by_cases hk : k < n
    · simp [insert_apply, hi, hk, h i hi k hk]
    · simp [insert_apply, hi, hk]
  · simp [insert_apply, hi]

/-- [The map p has a countable support](goal). -/
def CountablySupported (p : ProjectionKeeping I) : Prop :=
  ∃ A : Set I, A.Countable ∧ p.SupportedOn A

theorem CountablySupported.id : (ProjectionKeeping.id I).CountablySupported :=
  ⟨∅, countable_empty, .id _⟩

theorem CountablySupported.comp (hp : p.CountablySupported) (hq : q.CountablySupported) :
    (p.comp q).CountablySupported := by
  obtain ⟨A, hA, hpA⟩ := hp
  obtain ⟨B, hB, hqB⟩ := hq
  exact ⟨A ∪ B, hA.union hB, (hpA.mono subset_union_left).comp (hqB.mono subset_union_right)⟩

/-- If [p](hyp:hp) and [p ∘ q](hyp:hpq) have countable supports, then [so does q](goal). -/
theorem CountablySupported.of_comp (hp : p.CountablySupported)
    (hpq : (p.comp q).CountablySupported) : q.CountablySupported := by
  obtain ⟨A, hA, hpA⟩ := hp
  obtain ⟨B, hB, hqB⟩ := hpq
  exact ⟨A ∪ B, hA.union hB, (hpA.mono subset_union_left).of_comp (hqB.mono subset_union_right)⟩

theorem countablySupported_insert (F : Finset I) (n : ℕ) (s : CantorPower I) :
    (insert F n s).CountablySupported := ⟨F, F.countable_toSet, supportedOn_insert F n s⟩

/-- For each map m with countable support [there is a map with countable support that keeps the
cells and is given by m on the cell of s](goal). -/
theorem exists_keeps_cell_of_support (F : Finset I) (n : ℕ) (s : CantorPower I)
    {m : ProjectionKeeping I} (hm : m.CountablySupported) :
    ∃ q, Keeps F n q ∧ q.CountablySupported ∧ q.comp (insert F n s) = (insert F n s).comp m := by
  have hg (u : CantorPower I) : SameCell F n s ((insert F n s).comp m u) := sameCell_insert F n s _
  obtain ⟨A, hA, hmA⟩ := hm
  refine ⟨paste F n s ((insert F n s).comp m) hg, keeps_paste hg, ⟨F ∪ A,
    F.countable_toSet.union hA, supportedOn_paste hg (((supportedOn_insert F n s).mono
      subset_union_left).comp (hmA.mono subset_union_right)) subset_union_left⟩, ?_⟩
  ext1 u
  rw [comp_apply, paste_of_sameCell hg (sameCell_insert F n s u), shift_insert]

/-- [A map with countable support that keeps the cells](hyp:hq,hq') [restricts to a map with
countable support on each cell](goal). -/
theorem Keeps.exists_comp_insert_of_support {F : Finset I} {n : ℕ} (hq : Keeps F n q)
    (hq' : q.CountablySupported) (s : CantorPower I) :
    ∃ m, m.CountablySupported ∧ q.comp (insert F n s) = (insert F n s).comp m := by
  obtain ⟨m, hm⟩ := hq.exists_comp_insert s
  exact ⟨m, (countablySupported_insert F n s).of_comp
    (hm ▸ hq'.comp (countablySupported_insert F n s)), hm⟩

/-- For [a continuous map](hyp:hf) into a space with [a clopen set K that contains f(u)](hyp:hK,hu)
[there is a map q with countable support such that f ∘ q has its values in K](goal). -/
theorem exists_forall_mem_of_isOpen {Z : Type*} [TopologicalSpace Z] {f : CantorPower I → Z}
    (hf : Continuous f) {K : Set Z} (hK : IsOpen K) {u : CantorPower I} (hu : f u ∈ K) :
    ∃ q : ProjectionKeeping I, q.CountablySupported ∧ ∀ v, f (q v) ∈ K := by
  obtain ⟨F, n, h⟩ := exists_sameCell_subset (hK.preimage hf) hu
  exact ⟨insert F n u, countablySupported_insert F n u, fun v ↦ h _ (sameCell_insert F n u v)⟩

/-- **Continuous reading of names**: let D(n, p, y) be the statement that the condition p decides
that the n-th value is y. Suppose that [the decisions pass to stronger conditions](hyp:hered), and
that [each condition has a stronger one that decides the n-th value](hyp:dense). Then [each
condition](hyp:h₀) [has a stronger one that decides the n-th value on each of finitely many cells,
for every n](goal). -/
theorem exists_reading {Y : Type v} {D : ℕ → ProjectionKeeping I → Y → Prop}
    (hered : ∀ n (p q : ProjectionKeeping I) y, p.CountablySupported → q.CountablySupported →
      D n p y → D n (p.comp q) y)
    (dense : ∀ n (p : ProjectionKeeping I), p.CountablySupported →
      ∃ q y, q.CountablySupported ∧ D n (p.comp q) y)
    {p₀ : ProjectionKeeping I} (h₀ : p₀.CountablySupported) :
    ∃ q : ProjectionKeeping I, q.CountablySupported ∧ ∀ n, ∃ (F : Finset I) (m : ℕ), ∀ s, ∃ y,
      D n ((p₀.comp q).comp (insert F m s)) y := by
  classical
  have henum (A : Set I) (hA : A.Countable) :
      ∃ e : ℕ → Finset I, Monotone e ∧ ∀ i ∈ A, ∃ k, i ∈ e k := by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ ↦ ∅, monotone_const, by simp⟩
    · obtain ⟨f, rfl⟩ := hA.exists_eq_range hne
      refine ⟨fun k ↦ (Finset.range (k + 1)).image f, fun k l hkl ↦
        Finset.image_subset_image (Finset.range_mono (by omega)), ?_⟩
      rintro _ ⟨k, rfl⟩
      exact ⟨k, Finset.mem_image_of_mem f (Finset.mem_range.2 (Nat.lt_succ_self k))⟩
  -- the states: a map, an increasing enumeration of its support, and a partition into cells
  let St (k : ℕ) : Type _ := {y : (ProjectionKeeping I × (ℕ → Finset I)) × Finset I × ℕ //
    (Monotone y.1.2 ∧ y.1.1.SupportedOn (⋃ m, (y.1.2 m : Set I))) ∧ y.1.2 k ⊆ y.2.1 ∧ k ≤ y.2.2 ∧
    ∀ u v, SameCell y.2.1 y.2.2 u v → SameCell (y.1.2 k) k (y.1.1 u) (y.1.1 v)}
  have hinit : ∃ y : St 0, y.1.1.1 = p₀ := by
    obtain ⟨A, hA, hpA⟩ := h₀
    obtain ⟨e, he, heA⟩ := henum A hA
    obtain ⟨F, n, h⟩ := exists_sameCell_of_continuous p₀.continuous (e 0) 0
    refine ⟨⟨((p₀, e), F ∪ e 0, n), ⟨he, hpA.mono fun i hi ↦ ?_⟩, Finset.subset_union_right,
      Nat.zero_le _, fun u v huv ↦ h u v (huv.mono Finset.subset_union_left le_rfl)⟩, rfl⟩
    exact mem_iUnion.2 (heA i hi)
  have hCS {k : ℕ} (y : St k) : y.1.1.1.CountablySupported :=
    ⟨_, countable_iUnion fun m ↦ (y.1.1.2 m).countable_toSet, y.2.1.2⟩
  have hnext (k : ℕ) (y : St k) : ∃ (y' : St (k + 1)) (q : ProjectionKeeping I),
      Keeps y.1.2.1 y.1.2.2 q ∧ y'.1.1.1 = y.1.1.1.comp q ∧
      (∀ s, ∃ z, D k ((y.1.1.1.comp q).comp (insert y.1.2.1 y.1.2.2 s)) z) ∧
      (∀ m, y.1.1.2 m ⊆ y'.1.1.2 m) ∧ y.1.2.1 ⊆ y'.1.2.1 ∧ y.1.2.2 ≤ y'.1.2.2 := by
    obtain ⟨⟨⟨p, g⟩, F, n⟩, ⟨hg, hp⟩, -⟩ := y
    dsimp only at hg hp ⊢
    have hyC : p.CountablySupported := ⟨_, countable_iUnion fun m ↦ (g m).countable_toSet, hp⟩
    obtain ⟨q, ⟨hq, hqC⟩, hqD⟩ := exists_keeps_forall_of_closed (ι := Cells F n)
      (K := fun q ↦ Keeps F n q ∧ q.CountablySupported) ⟨Keeps.id F n, .id⟩
      (fun q q' h h' ↦ ⟨h.1.comp h'.1, h.2.comp h'.2⟩)
      (fun s q ↦ ∃ z, D k ((p.comp q).comp (insert F n s.1)) z)
      (fun s q q' hq hq' ⟨z, hz⟩ ↦ by
        obtain ⟨m, hm, h⟩ := hq'.1.exists_comp_insert_of_support hq'.2 s.1
        refine ⟨z, ?_⟩
        rw [← comp_assoc p q q', comp_assoc (p.comp q), h]
        exact hered k _ m z ((hyC.comp hq.2).comp (countablySupported_insert F n s.1)) hm hz)
      (fun s q hq ↦ by
        obtain ⟨m, z, hm, hz⟩ := dense k ((p.comp q).comp (insert F n s.1))
          ((hyC.comp hq.2).comp (countablySupported_insert F n s.1))
        obtain ⟨q', hq', hq'C, h⟩ := exists_keeps_cell_of_support F n s.1 hm
        refine ⟨q', ⟨hq', hq'C⟩, z, ?_⟩
        rwa [← comp_assoc p q q', comp_assoc (p.comp q), h])
    obtain ⟨B, hB, hqB⟩ := hqC
    obtain ⟨e, he, heB⟩ := henum B hB
    let g' : ℕ → Finset I := fun m ↦ g m ∪ e m
    obtain ⟨F', n', h⟩ := exists_sameCell_of_continuous (p.comp q).continuous (g' (k + 1)) (k + 1)
    refine ⟨⟨((p.comp q, g'), F ∪ (F' ∪ g' (k + 1)), max n (max n' (k + 1))), ⟨?_, ?_⟩,
      Finset.subset_union_right.trans Finset.subset_union_right,
      (le_max_right _ _).trans (le_max_right _ _), fun u v huv ↦ h u v (huv.mono
        (Finset.subset_union_left.trans Finset.subset_union_right)
        ((le_max_left _ _).trans (le_max_right _ _)))⟩, q, hq, rfl, fun s ↦ ?_,
      fun m ↦ Finset.subset_union_left, Finset.subset_union_left, le_max_left _ _⟩
    · exact fun a b hab ↦ Finset.union_subset_union (hg hab) (he hab)
    · refine (hp.mono (iUnion_mono fun m ↦ ?_)).comp (hqB.mono fun i hi ↦ ?_)
      · exact Finset.coe_subset.2 Finset.subset_union_left
      · obtain ⟨m, hm⟩ := heB i hi
        exact mem_iUnion.2 ⟨m, Finset.mem_coe.2 (Finset.mem_union_right _ hm)⟩
    · rw [← insert_congr (sameCell_cell F n s)]
      exact hqD (cell F n s)
  choose nxt nq hnq hnp hnD hng hnF hnn using hnext
  let y (k : ℕ) : St k := Nat.rec hinit.choose (fun k y ↦ nxt k y) k
  have hF : Monotone fun k ↦ (y k).1.2.1 := monotone_nat_of_le_succ fun k ↦ hnF k (y k)
  have hn : Monotone fun k ↦ (y k).1.2.2 := monotone_nat_of_le_succ fun k ↦ hnn k (y k)
  have hg (m : ℕ) : Monotone fun k ↦ (y k).1.1.2 m :=
    monotone_nat_of_le_succ fun k ↦ hng k (y k) m
  let A : Set I := ⋃ k, ⋃ m, ((y k).1.1.2 m : Set I)
  have hA : A.Countable :=
    countable_iUnion fun k ↦ countable_iUnion fun m ↦ ((y k).1.1.2 m).countable_toSet
  have hsupp (k : ℕ) : (y k).1.1.1.SupportedOn A :=
    (y k).2.1.2.mono (subset_iUnion (fun k ↦ ⋃ m, ((y k).1.1.2 m : Set I)) k)
  obtain ⟨P, r, hP, hPid, hPA⟩ := exists_limit_of_support (A := A) (E := fun k ↦ (y k).1.1.2 k)
    (p := fun k ↦ (y k).1.1.1) (q := fun k ↦ nq k (y k)) (F := fun k ↦ (y k).1.2.1)
    (n := fun k ↦ (y k).1.2.2) (fun k ↦ hnp k (y k)) (fun k ↦ hnq k (y k)) hF hn
    (fun k l hkl ↦ (hg k hkl).trans ((y l).2.1.1 hkl)) (fun i hi ↦ by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hi
      obtain ⟨m, hm⟩ := mem_iUnion.1 hk
      exact ⟨max k m, hg _ (le_max_left k m) ((y k).2.1.1 (le_max_right k m) hm)⟩)
    (fun k ↦ (y k).2.2.1) (fun k ↦ (y k).2.2.2.1) (fun k ↦ (y k).2.2.2.2)
    fun k ↦ (hsupp k).eq_of_notMem
  have hPsupp : P.SupportedOn A :=
    ⟨hPid, fun u v h i hi ↦ hPA u v i hi fun k ↦ (hsupp k).congr u v h i hi⟩
  have hr (k : ℕ) : (r k).CountablySupported :=
    ⟨A, hA, (hsupp k).of_comp ((hP k).1 ▸ hPsupp)⟩
  have h0 : (y 0).1.1.1 = p₀ := hinit.choose_spec
  refine ⟨r 0, hr 0, fun n ↦ ⟨(y n).1.2.1, (y n).1.2.2, fun s ↦ ?_⟩⟩
  obtain ⟨z, hz⟩ := hnD n (y n) s
  obtain ⟨m, hm, h⟩ := ((hP (n + 1)).2.mono (hF (Nat.le_succ n))
    (hn (Nat.le_succ n))).exists_comp_insert_of_support (hr (n + 1)) s
  refine ⟨z, ?_⟩
  rw [← h0, ← (hP 0).1, (hP (n + 1)).1, comp_assoc, h, ← comp_assoc]
  change D n (((y (n + 1)).1.1.1.comp _).comp m) z
  rw [show (y (n + 1)).1.1.1 = (y n).1.1.1.comp (nq n (y n)) from hnp n (y n)]
  refine hered n _ m z (CountablySupported.comp ?_ (countablySupported_insert _ _ s)) hm hz
  rw [← show (y (n + 1)).1.1.1 = (y n).1.1.1.comp (nq n (y n)) from hnp n (y n)]
  exact hCS (y (n + 1))

end ProjectionKeeping

end Toolkit.Foundations.Topology
