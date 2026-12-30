module

public import Mathlib.Topology.MetricSpace.PiNat

/-!
# Projection-keeping maps and iterated perfect sets

Let I be a partially ordered set. A continuous map q from the power C^I of the Cantor space C to
itself is projection-keeping if for all points u and v and every i in I, the points q(u) and q(v)
agree on the set of j ≤ i if and only if u and v do. The ranges of these maps are the iterated
perfect sets in C^I. If I is a countable ordinal, then they describe the conditions of the
countable-support iteration of Sacks forcing of length I (V. Kanovei, *Non-Glimm–Effros equivalence
relations at second projective level*, Fund. Math. 154 (1997), 1–35; K. Ciesielski and
J. Pawlikowski, *The Covering Property Axiom, CPA*, Cambridge Tracts in Mathematics 164, 2004).

A cell of C^I is the set of the points with prescribed first n bits at the coordinates in a finite
set F. This file proves the two basic facts on these maps.

* Pasting: a projection-keeping map with range in a cell extends to one that maps every cell to
  itself (`ProjectionKeeping.paste`).
* Fusion: a sequence of maps p₀, p₀ ∘ q₀, p₀ ∘ q₀ ∘ q₁, … in which qₖ maps each cell of a partition
  into itself, for partitions that become finer and finer, converges to a projection-keeping map
  (`ProjectionKeeping.exists_fusion`).

No assumption on the order of I is needed for these facts, but I must be countable for fusion. -/

@[expose] public section

open Set Topology

namespace Toolkit.Foundations.Topology

universe u v

/-- The power C^I of the Cantor space C. -/
abbrev CantorPower (I : Type u) : Type u := I → ℕ → Bool

section Cells

variable {I : Type u} {J : Type v}

/-- [The points u and v have the same first n bits at the coordinates in F](goal). -/
def SameCell (F : Finset I) (n : ℕ) (u v : CantorPower I) : Prop :=
  ∀ i ∈ F, ∀ k < n, u i k = v i k

theorem SameCell.refl (F : Finset I) (n : ℕ) (u : CantorPower I) : SameCell F n u u :=
  fun _ _ _ _ ↦ rfl

theorem SameCell.symm {F : Finset I} {n : ℕ} {u v : CantorPower I} (h : SameCell F n u v) :
    SameCell F n v u := fun i hi k hk ↦ (h i hi k hk).symm

theorem SameCell.trans {F : Finset I} {n : ℕ} {u v w : CantorPower I} (h : SameCell F n u v)
    (h' : SameCell F n v w) : SameCell F n u w :=
  fun i hi k hk ↦ (h i hi k hk).trans (h' i hi k hk)

theorem SameCell.mono {F G : Finset I} {n m : ℕ} {u v : CantorPower I} (h : SameCell G m u v)
    (hF : F ⊆ G) (hn : n ≤ m) : SameCell F n u v :=
  fun i hi k hk ↦ h i (hF hi) k (hk.trans_le hn)

theorem isOpen_sameCell (F : Finset I) (n : ℕ) (u : CantorPower I) :
    IsOpen {v | SameCell F n u v} := by
  have h : {v | SameCell F n u v} =
      ⋂ i ∈ F, ⋂ k ∈ Finset.range n, (fun v : CantorPower I ↦ v i k) ⁻¹' {u i k} := by
    ext v
    simp [SameCell, eq_comm]
  rw [h]
  refine isOpen_biInter_finset fun i _ ↦ isOpen_biInter_finset fun k _ ↦ ?_
  exact (isOpen_discrete {u i k}).preimage ((continuous_apply k).comp (continuous_apply i))

theorem isClosed_sameCell (F : Finset I) (n : ℕ) (u : CantorPower I) :
    IsClosed {v | SameCell F n u v} := by
  simp only [SameCell, ofPred_forall]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun k ↦
    isClosed_iInter fun _ ↦ isClosed_eq continuous_const ?_
  exact (continuous_apply k).comp (continuous_apply i)

/-- [Every neighbourhood of a point](hyp:hU) [contains a cell of the point](goal). -/
theorem exists_sameCell_subset {U : Set (CantorPower I)} (hU : IsOpen U) {u : CantorPower I}
    (hu : u ∈ U) : ∃ (F : Finset I) (n : ℕ), ∀ v, SameCell F n u v → v ∈ U := by
  obtain ⟨F, V, hV, hVU⟩ := isOpen_pi_iff.1 hU u hu
  have h (i : I) : ∃ n : ℕ, i ∈ F → ∀ y : ℕ → Bool, (∀ k < n, u i k = y k) → y ∈ V i := by
    by_cases hi : i ∈ F
    · obtain ⟨G, W, hW, hWV⟩ := isOpen_pi_iff.1 (hV i hi).1 (u i) (hV i hi).2
      refine ⟨G.sup id + 1, fun _ y hy ↦ hWV fun k hk ↦ ?_⟩
      rw [← hy k (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))]
      exact (hW k hk).2
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose n hn using h
  refine ⟨F, F.sup n, fun v hv ↦ hVU fun i hi ↦ hn i hi _ fun k hk ↦ hv i hi k ?_⟩
  exact hk.trans_le (Finset.le_sup hi)

/-- [A continuous map between powers of the Cantor space](hyp:hp) [is uniformly
continuous](goal). -/
theorem exists_sameCell_of_continuous {p : CantorPower I → CantorPower J} (hp : Continuous p)
    (G : Finset J) (m : ℕ) :
    ∃ (F : Finset I) (n : ℕ), ∀ u v, SameCell F n u v → SameCell G m (p u) (p v) := by
  classical
  have h (u : CantorPower I) := exists_sameCell_subset
    ((isOpen_sameCell G m (p u)).preimage hp) (SameCell.refl G m (p u))
  choose F n hF using h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun u ↦ {v | SameCell (F u) (n u) u v})
    fun u _ ↦ (isOpen_sameCell (F u) (n u) u).mem_nhds (SameCell.refl _ _ u)
  refine ⟨t.biUnion F, t.sup n, fun u v h ↦ ?_⟩
  obtain ⟨w, hw, hwu⟩ := mem_iUnion₂.1 (ht (mem_univ u))
  have h' : SameCell (F w) (n w) u v :=
    h.mono (Finset.subset_biUnion_of_mem F hw) (Finset.le_sup hw)
  exact (hF w u hwu).symm.trans (hF w v (hwu.trans h'))

end Cells

/-- [A projection-keeping map of C^I](goal). -/
structure ProjectionKeeping (I : Type u) [Preorder I] where
  /-- The map. -/
  toFun : CantorPower I → CantorPower I
  /-- The map is continuous. -/
  continuous_toFun : Continuous toFun
  /-- The map keeps the projections to the sets of the elements ≤ i, in both directions. -/
  agree_iff' : ∀ i u v, (∀ j ≤ i, toFun u j = toFun v j) ↔ ∀ j ≤ i, u j = v j

namespace ProjectionKeeping

variable {I : Type u} [Preorder I]

instance : FunLike (ProjectionKeeping I) (CantorPower I) (CantorPower I) where
  coe := toFun
  coe_injective p q h := by
    cases p
    cases q
    congr

@[ext] theorem ext {p q : ProjectionKeeping I} (h : ∀ u, p u = q u) : p = q := DFunLike.ext _ _ h

@[simp] theorem coe_mk (f : CantorPower I → CantorPower I) (h h') (u : CantorPower I) :
    (⟨f, h, h'⟩ : ProjectionKeeping I) u = f u := rfl

protected theorem continuous (p : ProjectionKeeping I) : Continuous p := p.continuous_toFun

theorem agree_iff (p : ProjectionKeeping I) (i : I) (u v : CantorPower I) :
    (∀ j ≤ i, p u j = p v j) ↔ ∀ j ≤ i, u j = v j := p.agree_iff' i u v

protected theorem injective (p : ProjectionKeeping I) : Function.Injective p := fun u v h ↦
  funext fun i ↦ (p.agree_iff i u v).1 (fun j _ ↦ congrFun h j) i le_rfl

/-- The points p(u) and p(v) agree on [a lower set](hyp:hA) [if and only if u and v do](goal). -/
theorem agree_on_iff (p : ProjectionKeeping I) {A : Set I} (hA : IsLowerSet A)
    (u v : CantorPower I) : (∀ i ∈ A, p u i = p v i) ↔ ∀ i ∈ A, u i = v i :=
  ⟨fun h i hi ↦ (p.agree_iff i u v).1 (fun j hj ↦ h j (hA hj hi)) i le_rfl,
    fun h i hi ↦ (p.agree_iff i u v).2 (fun j hj ↦ h j (hA hj hi)) i le_rfl⟩

/-- [The identity](goal). -/
protected def id (I : Type u) [Preorder I] : ProjectionKeeping I :=
  ⟨id, continuous_id, fun _ _ _ ↦ Iff.rfl⟩

@[simp] theorem id_apply (u : CantorPower I) : ProjectionKeeping.id I u = u := rfl

/-- [The composition](goal). -/
def comp (p q : ProjectionKeeping I) : ProjectionKeeping I :=
  ⟨p ∘ q, p.continuous.comp q.continuous, fun i u v ↦
    (p.agree_iff i (q u) (q v)).trans (q.agree_iff i u v)⟩

@[simp] theorem comp_apply (p q : ProjectionKeeping I) (u : CantorPower I) :
    p.comp q u = p (q u) := rfl

theorem comp_assoc (p q r : ProjectionKeeping I) : (p.comp q).comp r = p.comp (q.comp r) := rfl

@[simp] theorem comp_id (p : ProjectionKeeping I) : p.comp (.id I) = p := rfl

@[simp] theorem id_comp (p : ProjectionKeeping I) : (ProjectionKeeping.id I).comp p = p := rfl

/-- [The product of continuous injective maps of the Cantor space](goal). -/
def ofPointwise (φ : I → (ℕ → Bool) → ℕ → Bool) (hφ : ∀ i, Continuous (φ i))
    (hφ' : ∀ i, Function.Injective (φ i)) : ProjectionKeeping I where
  toFun u i := φ i (u i)
  continuous_toFun := continuous_pi fun i ↦ (hφ i).comp (continuous_apply i)
  agree_iff' _ _ _ := forall₂_congr fun j _ ↦ (hφ' j).eq_iff

@[simp] theorem ofPointwise_apply (φ : I → (ℕ → Bool) → ℕ → Bool) (hφ hφ') (u : CantorPower I)
    (i : I) : ofPointwise φ hφ hφ' u i = φ i (u i) := rfl

/-! ### Cells -/

section Insert

open scoped Classical in
/-- The insertion of the first n bits of s in front of the bits of x, if b holds. -/
noncomputable def insertBits (b : Prop) (n : ℕ) (s x : ℕ → Bool) : ℕ → Bool :=
  fun k ↦ if b then if k < n then s k else x (k - n) else x k

theorem continuous_insertBits (b : Prop) (n : ℕ) (s : ℕ → Bool) :
    Continuous (insertBits b n s) := by
  refine continuous_pi fun k ↦ ?_
  by_cases hb : b
  · by_cases hk : k < n
    · simpa only [insertBits, hb, hk, if_true] using continuous_const
    · simpa only [insertBits, hb, hk, if_true, if_false] using continuous_apply (k - n)
  · simpa only [insertBits, hb, if_false] using continuous_apply k

theorem injective_insertBits (b : Prop) (n : ℕ) (s : ℕ → Bool) :
    Function.Injective (insertBits b n s) := by
  intro x y h
  funext k
  by_cases hb : b
  · simpa [insertBits, hb] using congrFun h (k + n)
  · simpa [insertBits, hb] using congrFun h k

/-- [The map that inserts the first n bits of s at the coordinates in F](goal). Its range is a
cell. -/
noncomputable def insert (F : Finset I) (n : ℕ) (s : CantorPower I) : ProjectionKeeping I :=
  ofPointwise (fun i ↦ insertBits (i ∈ F) n (s i)) (fun _ ↦ continuous_insertBits _ _ _)
    fun _ ↦ injective_insertBits _ _ _

open scoped Classical in
theorem insert_apply (F : Finset I) (n : ℕ) (s u : CantorPower I) (i : I) (k : ℕ) :
    insert F n s u i k = if i ∈ F then if k < n then s i k else u i (k - n) else u i k := by
  simp only [insert, ofPointwise_apply, insertBits]
  split_ifs <;> rfl

open scoped Classical in
/-- [The map that deletes the first n bits at the coordinates in F](goal). -/
noncomputable def shift (F : Finset I) (n : ℕ) (u : CantorPower I) : CantorPower I :=
  fun i k ↦ if i ∈ F then u i (n + k) else u i k

omit [Preorder I] in
theorem continuous_shift (F : Finset I) (n : ℕ) : Continuous (shift F n) := by
  refine continuous_pi fun i ↦ continuous_pi fun k ↦ ?_
  by_cases hi : i ∈ F
  · simp only [shift, hi, if_true]
    exact (continuous_apply (n + k)).comp (continuous_apply i)
  · simp only [shift, hi, if_false]
    exact (continuous_apply k).comp (continuous_apply i)

theorem sameCell_insert (F : Finset I) (n : ℕ) (s u : CantorPower I) :
    SameCell F n s (insert F n s u) := by
  intro i hi k hk
  simp [insert_apply, hi, hk]

theorem insert_shift {F : Finset I} {n : ℕ} {s u : CantorPower I} (h : SameCell F n s u) :
    insert F n s (shift F n u) = u := by
  funext i k
  by_cases hi : i ∈ F
  · by_cases hk : k < n
    · simp [insert_apply, hi, hk, h i hi k hk]
    · simp [insert_apply, shift, hi, hk, Nat.add_sub_cancel' (not_lt.1 hk)]
  · simp [insert_apply, shift, hi]

theorem shift_insert (F : Finset I) (n : ℕ) (s u : CantorPower I) :
    shift F n (insert F n s u) = u := by
  funext i k
  by_cases hi : i ∈ F <;> simp [insert_apply, shift, hi]

omit [Preorder I] in
/-- If [u and v have the same first n bits at i if i is in F](hyp:h), then [they agree at i if and
only if the shifted points do](goal). -/
theorem shift_eq_iff {F : Finset I} {n : ℕ} {u v : CantorPower I} {i : I}
    (h : i ∈ F → ∀ k < n, u i k = v i k) : shift F n u i = shift F n v i ↔ u i = v i := by
  constructor
  · intro h'
    funext k
    by_cases hi : i ∈ F
    · by_cases hk : k < n
      · exact h hi k hk
      · simpa [shift, hi, Nat.add_sub_cancel' (not_lt.1 hk)] using congrFun h' (k - n)
    · simpa [shift, hi] using congrFun h' k
  · intro h'
    funext k
    simp [shift, h']

/-- [A projection-keeping map with range in a cell](hyp:hg) [factors through the insertion of the
bits of the cell](goal). -/
theorem exists_eq_insert_comp {F : Finset I} {n : ℕ} {s : CantorPower I} {g : ProjectionKeeping I}
    (hg : ∀ u, SameCell F n s (g u)) : ∃ m, g = (insert F n s).comp m := by
  refine ⟨⟨fun u ↦ shift F n (g u), (continuous_shift F n).comp g.continuous, fun i u v ↦ ?_⟩, ?_⟩
  · exact (forall₂_congr fun j _ ↦ shift_eq_iff fun hj ↦
      ((hg u).symm.trans (hg v)) j hj).trans (g.agree_iff i u v)
  · ext1 u
    exact (insert_shift (hg u)).symm

end Insert

/-- [The map q maps every cell to itself](goal). -/
def Keeps (F : Finset I) (n : ℕ) (q : ProjectionKeeping I) : Prop := ∀ u, SameCell F n u (q u)

theorem Keeps.id (F : Finset I) (n : ℕ) : Keeps F n (.id I) := SameCell.refl F n

theorem Keeps.comp {F : Finset I} {n : ℕ} {p q : ProjectionKeeping I} (hp : Keeps F n p)
    (hq : Keeps F n q) : Keeps F n (p.comp q) := fun u ↦ (hq u).trans (hp (q u))

theorem Keeps.mono {F G : Finset I} {n m : ℕ} {q : ProjectionKeeping I} (hq : Keeps G m q)
    (hF : F ⊆ G) (hn : n ≤ m) : Keeps F n q := fun u ↦ (hq u).mono hF hn

/-- [A map that keeps the cells](hyp:hq) [restricts to a map of each cell](goal). -/
theorem Keeps.exists_comp_insert {F : Finset I} {n : ℕ} {q : ProjectionKeeping I}
    (hq : Keeps F n q) (s : CantorPower I) :
    ∃ m, q.comp (insert F n s) = (insert F n s).comp m :=
  exists_eq_insert_comp fun u ↦ (sameCell_insert F n s u).trans (hq _)

/-! ### Pasting -/

section Paste

variable (F : Finset I) (n : ℕ) (s : CantorPower I)

/-- [The point u has the bits of s at the coordinates in F that are ≤ i](goal). -/
def Test (i : I) (u : CantorPower I) : Prop := ∀ j ∈ F, j ≤ i → ∀ k < n, s j k = u j k

variable {F n s}

theorem Test.of_le {i j : I} {u : CantorPower I} (h : Test F n s i u) (hj : j ≤ i) :
    Test F n s j u := fun l hl hlj ↦ h l hl (hlj.trans hj)

theorem test_congr {i : I} {u v : CantorPower I} (h : ∀ j ∈ F, j ≤ i → ∀ k < n, u j k = v j k) :
    Test F n s i u ↔ Test F n s i v :=
  ⟨fun hu j hj hji k hk ↦ (hu j hj hji k hk).trans (h j hj hji k hk),
    fun hv j hj hji k hk ↦ (hv j hj hji k hk).trans (h j hj hji k hk).symm⟩

theorem isClopen_test (F : Finset I) (n : ℕ) (s : CantorPower I) (i : I) :
    IsClopen {u | Test F n s i u} := by
  classical
  have h : {u | Test F n s i u} = {u | SameCell (F.filter (· ≤ i)) n s u} := by
    ext u
    simp [Test, SameCell]
  rw [h]
  exact ⟨isClosed_sameCell _ _ _, isOpen_sameCell _ _ _⟩

open scoped Classical in
/-- The map underlying the pasting of g into the cell of s. -/
noncomputable def pasteFun (F : Finset I) (n : ℕ) (s : CantorPower I) (g : ProjectionKeeping I)
    (u : CantorPower I) : CantorPower I :=
  fun i ↦ if Test F n s i u then g (shift F n u) i else u i

theorem pasteFun_of_test {g : ProjectionKeeping I} {i : I} {u : CantorPower I}
    (h : Test F n s i u) : pasteFun F n s g u i = g (shift F n u) i := if_pos h

theorem pasteFun_of_not_test {g : ProjectionKeeping I} {i : I} {u : CantorPower I}
    (h : ¬ Test F n s i u) : pasteFun F n s g u i = u i := if_neg h

theorem sameCell_pasteFun {g : ProjectionKeeping I} (hg : ∀ u, SameCell F n s (g u))
    (u : CantorPower I) : SameCell F n u (pasteFun F n s g u) := by
  intro i hi k hk
  by_cases h : Test F n s i u
  · rw [pasteFun_of_test h, ← hg _ i hi k hk, h i hi le_rfl k hk]
  · rw [pasteFun_of_not_test h]

/-- [The pasting of a projection-keeping map g with range in the cell of s](goal). It is given by g
on the cell of s, and it maps every cell to itself. -/
noncomputable def paste (F : Finset I) (n : ℕ) (s : CantorPower I) (g : ProjectionKeeping I)
    (hg : ∀ u, SameCell F n s (g u)) : ProjectionKeeping I where
  toFun := pasteFun F n s g
  continuous_toFun := by
    classical
    refine continuous_pi fun i ↦ ?_
    refine Continuous.if (p := fun u ↦ Test F n s i u) (fun u hu ↦ ?_)
      ((continuous_apply i).comp (g.continuous.comp (continuous_shift F n))) (continuous_apply i)
    rw [(isClopen_test F n s i).frontier_eq] at hu
    exact hu.elim
  agree_iff' i u v := by
    constructor
    · intro h
      have hF : ∀ j ∈ F, j ≤ i → ∀ k < n, u j k = v j k := by
        intro j hj hji k hk
        rw [sameCell_pasteFun hg u j hj k hk, sameCell_pasteFun hg v j hj k hk, h j hji]
      intro j hji
      by_cases ht : Test F n s j u
      · have hv (l : I) (hl : l ≤ j) : Test F n s l v :=
          (test_congr fun m hm hml ↦ hF m hm (hml.trans (hl.trans hji))).1 (ht.of_le hl)
        have h1 : ∀ l ≤ j, g (shift F n u) l = g (shift F n v) l := by
          intro l hl
          rw [← pasteFun_of_test (g := g) (ht.of_le hl), ← pasteFun_of_test (g := g) (hv l hl)]
          exact h l (hl.trans hji)
        exact (shift_eq_iff fun hj ↦ hF j hj hji).1 ((g.agree_iff j _ _).1 h1 j le_rfl)
      · have ht' : ¬ Test F n s j v :=
          fun h' ↦ ht ((test_congr fun m hm hml ↦ hF m hm (hml.trans hji)).2 h')
        have h1 := h j hji
        rwa [pasteFun_of_not_test ht, pasteFun_of_not_test ht'] at h1
    · intro h j hji
      have hF : Test F n s j u ↔ Test F n s j v :=
        test_congr fun m _ hmj k _ ↦ congrFun (h m (hmj.trans hji)) k
      by_cases ht : Test F n s j u
      · rw [pasteFun_of_test ht, pasteFun_of_test (hF.1 ht)]
        refine (g.agree_iff j _ _).2 (fun l hl ↦ ?_) j le_rfl
        funext k
        simp [shift, h l (hl.trans hji)]
      · rw [pasteFun_of_not_test ht, pasteFun_of_not_test fun h' ↦ ht (hF.2 h'), h j hji]

variable {g : ProjectionKeeping I} (hg : ∀ u, SameCell F n s (g u))

theorem paste_apply (u : CantorPower I) : paste F n s g hg u = pasteFun F n s g u := rfl

theorem keeps_paste : Keeps F n (paste F n s g hg) := sameCell_pasteFun hg

theorem paste_of_sameCell {u : CantorPower I} (hu : SameCell F n s u) :
    paste F n s g hg u = g (shift F n u) :=
  funext fun _ ↦ pasteFun_of_test fun j hj _ ↦ hu j hj

end Paste

/-- Let K be [a set of maps that contains the identity](hyp:hK) and [is closed under
composition](hyp:hK'). If [finitely many](hyp:_hι) properties of these maps [pass to
compositions](hyp:hered), and [each of them can be achieved by a composition](hyp:ach), then [they
can be achieved at the same time](goal). -/
theorem exists_keeps_forall_of_closed {ι : Type*} [_hι : Finite ι]
    {K : ProjectionKeeping I → Prop} (hK : K (.id I)) (hK' : ∀ q q', K q → K q' → K (q.comp q'))
    (Q : ι → ProjectionKeeping I → Prop)
    (hered : ∀ a q q', K q → K q' → Q a q → Q a (q.comp q'))
    (ach : ∀ a q, K q → ∃ q', K q' ∧ Q a (q.comp q')) : ∃ q, K q ∧ ∀ a, Q a q := by
  classical
  have := Fintype.ofFinite ι
  have h (t : Finset ι) : ∃ q, K q ∧ ∀ a ∈ t, Q a q := by
    induction t using Finset.induction_on with
    | empty => exact ⟨.id I, hK, by simp⟩
    | insert a t _ ih =>
      obtain ⟨q, hq, h⟩ := ih
      obtain ⟨q', hq', h'⟩ := ach a q hq
      refine ⟨q.comp q', hK' _ _ hq hq', fun b hb ↦ ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact h'
      · exact hered b _ q' hq hq' (h b hb)
  obtain ⟨q, hq, h⟩ := h Finset.univ
  exact ⟨q, hq, fun a ↦ h a (Finset.mem_univ a)⟩

/-- The set of maps that keep the cells is closed under composition. If [finitely many](hyp:_hι)
properties of such maps [pass to compositions](hyp:hered), and [each of them can be achieved by a
composition](hyp:ach), then [they can be achieved at the same time](goal). -/
theorem exists_keeps_forall {ι : Type*} [_hι : Finite ι] {F : Finset I} {n : ℕ}
    (Q : ι → ProjectionKeeping I → Prop)
    (hered : ∀ a q q', Keeps F n q → Keeps F n q' → Q a q → Q a (q.comp q'))
    (ach : ∀ a q, Keeps F n q → ∃ q', Keeps F n q' ∧ Q a (q.comp q')) :
    ∃ q, Keeps F n q ∧ ∀ a, Q a q :=
  exists_keeps_forall_of_closed (Keeps.id F n) (fun _ _ ↦ Keeps.comp) Q hered ach

/-- The points that vanish outside of the first n bits at the coordinates in F. [They represent the
cells](goal). -/
abbrev Cells (F : Finset I) (n : ℕ) : Type u :=
  {s : CantorPower I // ∀ i k, (i ∉ F ∨ n ≤ k) → s i k = false}

omit [Preorder I] in
/-- [There are finitely many cells](goal). -/
instance finite_cells (F : Finset I) (n : ℕ) : Finite (Cells F n) := by
  classical
  refine Finite.of_injective (β := F → Fin n → Bool) (fun s i k ↦ s.1 i k) fun s t h ↦ ?_
  refine Subtype.ext (funext fun i ↦ funext fun k ↦ ?_)
  by_cases hi : i ∈ F
  · by_cases hk : k < n
    · exact congrFun (congrFun h ⟨i, hi⟩) ⟨k, hk⟩
    · rw [s.2 i k (.inr (not_lt.1 hk)), t.2 i k (.inr (not_lt.1 hk))]
  · rw [s.2 i k (.inl hi), t.2 i k (.inl hi)]

open scoped Classical in
/-- [The representative of the cell of a point](goal). -/
noncomputable def cell (F : Finset I) (n : ℕ) (u : CantorPower I) : Cells F n :=
  ⟨fun i k ↦ if i ∈ F ∧ k < n then u i k else false, fun i k h ↦ if_neg (by
    rintro ⟨h1, h2⟩
    rcases h with h | h
    exacts [h h1, not_lt.2 h h2])⟩

omit [Preorder I] in
theorem sameCell_cell (F : Finset I) (n : ℕ) (u : CantorPower I) :
    SameCell F n (cell F n u).1 u := fun i hi k hk ↦ by simp [cell, hi, hk]

omit [Preorder I] in
theorem cell_eq {F : Finset I} {n : ℕ} {u v : CantorPower I} (h : SameCell F n u v) :
    cell F n u = cell F n v := by
  refine Subtype.ext (funext fun i ↦ funext fun k ↦ ?_)
  by_cases hik : i ∈ F ∧ k < n
  · simp [cell, hik, h i hik.1 k hik.2]
  · simp [cell, hik]

/-- For each projection-keeping map m [there is a map that keeps the cells and is given by m on the
cell of s](goal). -/
theorem exists_keeps_cell (F : Finset I) (n : ℕ) (s : CantorPower I) (m : ProjectionKeeping I) :
    ∃ q, Keeps F n q ∧ q.comp (insert F n s) = (insert F n s).comp m := by
  have hg (u : CantorPower I) : SameCell F n s ((insert F n s).comp m u) := sameCell_insert F n s _
  refine ⟨paste F n s ((insert F n s).comp m) hg, keeps_paste hg, ?_⟩
  ext1 u
  rw [comp_apply, paste_of_sameCell hg (sameCell_insert F n s u), shift_insert]

/-! ### Fusion -/

section Fusion

/-- **Limits**: let p be a sequence of projection-keeping maps with [pₖ₊₁ = pₖ ∘ qₖ](hyp:hp), where
[qₖ keeps the cells given by F(k) and n(k)](hyp:hq). Let [finite sets E(k) exhaust the subset A of
I](hyp:hE,hEA). Suppose that [the partitions into cells become finer](hyp:hF,hn,hEF,hnk), that [pₖ
varies little on the cells](hyp:hosc), and that [pₖ keeps the coordinates outside of A](hyp:hid).
Then [the sequence has a limit P, and P = pₖ ∘ rₖ where rₖ keeps the cells given by F(k) and n(k).
The map P keeps the coordinates outside of A](goal). -/
theorem exists_limit_of_support {A : Set I} {E : ℕ → Finset I} {p q : ℕ → ProjectionKeeping I}
    {F : ℕ → Finset I} {n : ℕ → ℕ} (hp : ∀ k, p (k + 1) = (p k).comp (q k))
    (hq : ∀ k, Keeps (F k) (n k) (q k)) (hF : Monotone F) (hn : Monotone n) (hE : Monotone E)
    (hEA : ∀ i ∈ A, ∃ k, i ∈ E k) (hEF : ∀ k, E k ⊆ F k) (hnk : ∀ k, k ≤ n k)
    (hosc : ∀ k u v, SameCell (F k) (n k) u v → SameCell (E k) k (p k u) (p k v))
    (hid : ∀ k u, ∀ i ∉ A, p k u i = u i) :
    ∃ (P : ProjectionKeeping I) (r : ℕ → ProjectionKeeping I),
      (∀ k, P = (p k).comp (r k) ∧ Keeps (F k) (n k) (r k)) ∧ (∀ u, ∀ i ∉ A, P u i = u i) ∧
        ∀ u v, ∀ i ∈ A, (∀ k, p k u i = p k v i) → P u i = P v i := by
  classical
  -- the later maps factor through the earlier ones
  have hchain (k m : ℕ) : ∃ t, Keeps (F k) (n k) t ∧ p (k + m) = (p k).comp t := by
    induction m with
    | zero => exact ⟨.id I, Keeps.id _ _, rfl⟩
    | succ m ih =>
      obtain ⟨t, ht, h⟩ := ih
      refine ⟨t.comp (q (k + m)), ht.comp ((hq (k + m)).mono (hF (Nat.le_add_right k m))
        (hn (Nat.le_add_right k m))), ?_⟩
      rw [← add_assoc, hp, h, comp_assoc]
  have hstab (k m : ℕ) (hkm : k ≤ m) (u : CantorPower I) : SameCell (E k) k (p k u) (p m u) := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hkm
    obtain ⟨t, ht, h⟩ := hchain k l
    rw [h]
    exact hosc k _ _ (ht u)
  -- the limit
  have hst0 (i : I) (k : ℕ) : ∃ m, k < m ∧ (i ∈ A → i ∈ E m) := by
    by_cases hi : i ∈ A
    · obtain ⟨m, hm⟩ := hEA i hi
      exact ⟨max m (k + 1), (Nat.lt_succ_self k).trans_le (le_max_right _ _),
        fun _ ↦ hE (le_max_left _ _) hm⟩
    · exact ⟨k + 1, Nat.lt_succ_self k, fun h ↦ absurd h hi⟩
  choose st hst' hst using hst0
  let P : CantorPower I → CantorPower I := fun u i k ↦ p (st i k) u i k
  have hPid (u : CantorPower I) (i : I) (hi : i ∉ A) : P u i = u i :=
    funext fun k ↦ congrFun (hid _ u i hi) k
  have hPval (m : ℕ) (u : CantorPower I) : SameCell (E m) m (p m u) (P u) := by
    intro i hi k hk
    by_cases hiA : i ∈ A
    · rcases le_total m (st i k) with h | h
      · exact hstab m _ h u i hi k hk
      · exact (hstab _ m h u i (hst i k hiA) k (hst' i k)).symm
    · rw [hid m u i hiA, hPid u i hiA]
  have hPcont : Continuous P := continuous_pi fun i ↦ continuous_pi fun k ↦
    (continuous_apply k).comp ((continuous_apply i).comp (p (st i k)).continuous)
  have hPmem (m : ℕ) (u : CantorPower I) : ∃ w, SameCell (F m) (n m) u w ∧ p m w = P u := by
    have hK : IsClosed (p m '' {w | SameCell (F m) (n m) u w}) :=
      ((isClosed_sameCell (F m) (n m) u).isCompact.image (p m).continuous).isClosed
    by_contra hcon
    have hu : P u ∈ (p m '' {w | SameCell (F m) (n m) u w})ᶜ := by
      rintro ⟨w, hw, h⟩
      exact hcon ⟨w, hw, h⟩
    obtain ⟨G, l, hG⟩ := exists_sameCell_subset hK.isOpen_compl hu
    have hGk : ∃ k, ∀ i ∈ G, i ∈ A → i ∈ E k :=
      ⟨G.sup fun i ↦ st i 0, fun i hi hiA ↦
        hE (Finset.le_sup (f := fun i ↦ st i 0) hi) (hst i 0 hiA)⟩
    obtain ⟨k, hk⟩ := hGk
    obtain ⟨t, ht, h⟩ := hchain m (k + l)
    refine hG (p (m + (k + l)) u) (fun i hi j hj ↦ ?_) ⟨t u, ht u, by rw [h]; rfl⟩
    by_cases hiA : i ∈ A
    · exact (hPval (m + (k + l)) u i (hE (by omega) (hk i hi hiA)) j (by omega)).symm
    · rw [hid _ u i hiA, hPid u i hiA]
  have hPagree (i : I) (u v : CantorPower I) :
      (∀ j ≤ i, P u j = P v j) ↔ ∀ j ≤ i, u j = v j := by
    constructor
    · intro h j hj
      by_cases hjA : j ∈ A
      · funext k
        obtain ⟨a, ha, ha'⟩ := hPmem (st j k) u
        obtain ⟨b, hb, hb'⟩ := hPmem (st j k) v
        have hab := ((p (st j k)).agree_iff i a b).1 (fun l hl ↦ by rw [ha', hb', h l hl]) j hj
        have h1 := hEF _ (hst j k hjA)
        have h2 := (hst' j k).trans_le (hnk _)
        rw [ha j h1 k h2, hb j h1 k h2, hab]
      · rw [← hPid u j hjA, ← hPid v j hjA, h j hj]
    · intro h j hj
      funext k
      exact congrFun (((p (st j k)).agree_iff i u v).2 h j hj) k
  choose r hr hr' using hPmem
  have hrcont (m : ℕ) : Continuous (r m) := by
    have he : IsClosedEmbedding (p m) := (p m).continuous.isClosedEmbedding (p m).injective
    rw [he.isInducing.continuous_iff]
    exact hPcont.congr fun u ↦ (hr' m u).symm
  refine ⟨⟨P, hPcont, hPagree⟩, fun m ↦ ⟨r m, hrcont m, fun i u v ↦ ?_⟩, fun m ↦ ⟨?_, hr m⟩, hPid,
    fun u v i _ h ↦ funext fun k ↦ congrFun (h _) k⟩
  · have h := (p m).agree_iff i (r m u) (r m v)
    simp only [hr'] at h
    exact h.symm.trans (hPagree i u v)
  · ext1 u
    exact (hr' m u).symm

variable [Countable I]

/-- [Finite subsets of I that increase and exhaust I](goal). -/
noncomputable def stageSet (I : Type u) [Countable I] (k : ℕ) : Finset I :=
  (((Set.finite_lt_nat k).preimage
    (Countable.exists_injective_nat I).choose_spec.injOn).toFinset)

omit [Preorder I] in
theorem mem_stageSet {k : ℕ} {i : I} :
    i ∈ stageSet I k ↔ (Countable.exists_injective_nat I).choose i < k := by
  simp [stageSet]

omit [Preorder I] in
theorem stageSet_mono {k m : ℕ} (h : k ≤ m) : stageSet I k ⊆ stageSet I m := fun _ hi ↦
  mem_stageSet.2 ((mem_stageSet.1 hi).trans_le h)

omit [Preorder I] in
theorem exists_mem_stageSet (i : I) : ∃ k, i ∈ stageSet I k :=
  ⟨_, mem_stageSet.2 (Nat.lt_succ_self _)⟩

/-- **Fusion**: suppose that [from each state x at the stage k, with the map p and the cells given
by F and n, one can pass to a state at the next stage by a map q that keeps the cells and has the
property T](hyp:step). Then, starting from [a state at the stage 0](hyp:h₀), [there is a sequence of
such steps, in which the partitions into cells become finer and exhaust C^I, and a limit P = pₖ ∘ rₖ
where rₖ keeps the cells of the stage k](goal). -/
theorem exists_fusion {S : Type*}
    (Inv : ℕ → ProjectionKeeping I → Finset I → ℕ → S → Prop)
    (T : ℕ → ProjectionKeeping I → Finset I → ℕ → S → ProjectionKeeping I → S → Prop)
    (step : ∀ k p F n x, Inv k p F n x → ∃ q x', Keeps F n q ∧ T k p F n x q x' ∧
      ∀ F' n', F ⊆ F' → n ≤ n' → Inv (k + 1) (p.comp q) F' n' x')
    (p₀ : ProjectionKeeping I) (x₀ : S) (h₀ : ∀ F n, Inv 0 p₀ F n x₀) :
    ∃ (p q : ℕ → ProjectionKeeping I) (F : ℕ → Finset I) (n : ℕ → ℕ) (x : ℕ → S)
      (P : ProjectionKeeping I) (r : ℕ → ProjectionKeeping I), p 0 = p₀ ∧
      (∀ k, p (k + 1) = (p k).comp (q k)) ∧ (∀ k, Keeps (F k) (n k) (q k)) ∧
      (∀ k, T k (p k) (F k) (n k) (x k) (q k) (x (k + 1))) ∧
      (∀ k, Inv k (p k) (F k) (n k) (x k)) ∧ Monotone F ∧ Monotone n ∧
      (∀ k, stageSet I k ⊆ F k) ∧ (∀ k, k ≤ n k) ∧
      (∀ k u v, SameCell (F k) (n k) u v → SameCell (stageSet I k) k (p k u) (p k v)) ∧
      ∀ k, P = (p k).comp (r k) ∧ Keeps (F k) (n k) (r k) := by
  classical
  -- the states with the choice of the cells
  let St (k : ℕ) : Type _ := {y : (ProjectionKeeping I × S) × Finset I × ℕ //
    Inv k y.1.1 y.2.1 y.2.2 y.1.2 ∧ stageSet I k ⊆ y.2.1 ∧ k ≤ y.2.2 ∧
    ∀ u v, SameCell y.2.1 y.2.2 u v → SameCell (stageSet I k) k (y.1.1 u) (y.1.1 v)}
  have hinit : ∃ y : St 0, y.1.1.1 = p₀ := by
    obtain ⟨F, n, h⟩ := exists_sameCell_of_continuous p₀.continuous (stageSet I 0) 0
    exact ⟨⟨((p₀, x₀), F ∪ stageSet I 0, n), h₀ _ _, Finset.subset_union_right, Nat.zero_le _,
      fun u v huv ↦ h u v (huv.mono Finset.subset_union_left le_rfl)⟩, rfl⟩
  have hnext (k : ℕ) (y : St k) : ∃ (y' : St (k + 1)) (q : ProjectionKeeping I),
      Keeps y.1.2.1 y.1.2.2 q ∧ y'.1.1.1 = y.1.1.1.comp q ∧
      T k y.1.1.1 y.1.2.1 y.1.2.2 y.1.1.2 q y'.1.1.2 ∧ y.1.2.1 ⊆ y'.1.2.1 ∧
      y.1.2.2 ≤ y'.1.2.2 := by
    obtain ⟨q, x', hq, hT, hInv⟩ := step k _ _ _ _ y.2.1
    obtain ⟨F, n, h⟩ := exists_sameCell_of_continuous (y.1.1.1.comp q).continuous
      (stageSet I (k + 1)) (k + 1)
    refine ⟨⟨((y.1.1.1.comp q, x'), y.1.2.1 ∪ (F ∪ stageSet I (k + 1)),
      max y.1.2.2 (max n (k + 1))), hInv _ _ Finset.subset_union_left (le_max_left _ _),
      Finset.subset_union_right.trans Finset.subset_union_right,
      (le_max_right _ _).trans (le_max_right _ _), fun u v huv ↦ h u v (huv.mono
        (Finset.subset_union_left.trans Finset.subset_union_right)
        ((le_max_left _ _).trans (le_max_right _ _)))⟩, q, hq, rfl, hT,
      Finset.subset_union_left, le_max_left _ _⟩
  choose nxt nq hnq hnp hnT hnF hnn using hnext
  let y (k : ℕ) : St k := Nat.rec hinit.choose (fun k y ↦ nxt k y) k
  have hF : Monotone fun k ↦ (y k).1.2.1 := monotone_nat_of_le_succ fun k ↦ hnF k (y k)
  have hn : Monotone fun k ↦ (y k).1.2.2 := monotone_nat_of_le_succ fun k ↦ hnn k (y k)
  obtain ⟨P, r, hP, -⟩ := exists_limit_of_support (A := univ) (E := stageSet I)
    (p := fun k ↦ (y k).1.1.1) (q := fun k ↦ nq k (y k)) (F := fun k ↦ (y k).1.2.1)
    (n := fun k ↦ (y k).1.2.2) (fun k ↦ hnp k (y k)) (fun k ↦ hnq k (y k)) hF hn
    (fun _ _ ↦ stageSet_mono) (fun i _ ↦ exists_mem_stageSet i) (fun k ↦ (y k).2.2.1)
    (fun k ↦ (y k).2.2.2.1) (fun k ↦ (y k).2.2.2.2) fun _ _ i hi ↦ absurd (mem_univ i) hi
  exact ⟨fun k ↦ (y k).1.1.1, fun k ↦ nq k (y k), fun k ↦ (y k).1.2.1, fun k ↦ (y k).1.2.2,
    fun k ↦ (y k).1.1.2, P, r, hinit.choose_spec, fun k ↦ hnp k (y k), fun k ↦ hnq k (y k),
    fun k ↦ hnT k (y k), fun k ↦ (y k).2.1, hF, hn, fun k ↦ (y k).2.2.1, fun k ↦ (y k).2.2.2.1,
    fun k ↦ (y k).2.2.2.2, hP⟩

end Fusion

end ProjectionKeeping

end Toolkit.Foundations.Topology
