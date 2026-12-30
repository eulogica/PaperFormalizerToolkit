module

public import Toolkit.Foundations.SetTheory.BooleanNameReals
public import Toolkit.Foundations.SetTheory.ForcingAlgebra
public import Toolkit.Foundations.Topology.ProjectionKeepingStages

/-!
# Names of reals for the iterated Sacks forcing

The conditions are the projection-keeping maps of C^κ with countable support, where p ∘ ψ ≤ p. A
continuous function h from C^κ to the Cantor space C and a condition p give a name `realName p h` of
a real. It is the name for the value of h at the preimage under p of the generic point.

* Continuous reading: if p forces that a is a subset of ω, then there is a stronger condition
  p ∘ ψ that forces a to be equal to `realName (p ∘ ψ) k` for some continuous k (`exists_read`).
* The generic point: for each ultrafilter U that contains the value of p there is a point g of C^κ
  such that the value of `realName p h` at U is h(g), for all continuous h (`exists_genericPoint`).
-/

@[expose] public section

open Set Topology Toolkit.Foundations.Topology

namespace Toolkit.Foundations.SetTheory

open BooleanValuedTruth (BooleanUltrafilter)
open BooleanName ForcingAlgebra

/-- [The conditions of the iterated Sacks forcing of length κ](goal): the projection-keeping maps
with countable support. -/
def SacksCondition (κ : Type) [Preorder κ] : Type :=
  {p : ProjectionKeeping κ // p.CountablySupported}

namespace SacksCondition

variable {κ : Type} [Preorder κ]

/-- [A map with countable support](hyp:hp) [is a condition](goal). -/
def of (p : ProjectionKeeping κ) (hp : p.CountablySupported) : SacksCondition κ := ⟨p, hp⟩

/-- [The composition of two conditions](goal). -/
def comp (p ψ : SacksCondition κ) : SacksCondition κ := ⟨p.1.comp ψ.1, p.2.comp ψ.2⟩

theorem comp_assoc (p ψ χ : SacksCondition κ) : (p.comp ψ).comp χ = p.comp (ψ.comp χ) := rfl

/-- [The condition q is stronger than p if q is p ∘ ψ for some ψ](goal). -/
instance : Preorder (SacksCondition κ) where
  le q p := ∃ ψ, q = p.comp ψ
  le_refl p := ⟨⟨.id κ, .id⟩, rfl⟩
  le_trans := by
    rintro _ _ c ⟨ψ, rfl⟩ ⟨χ, rfl⟩
    exact ⟨χ.comp ψ, rfl⟩

theorem comp_le (p ψ : SacksCondition κ) : p.comp ψ ≤ p := ⟨ψ, rfl⟩

theorem comp_le_comp (p : SacksCondition κ) {ψ χ : SacksCondition κ} (h : ψ ≤ χ) :
    p.comp ψ ≤ p.comp χ := by
  obtain ⟨χ', rfl⟩ := h
  exact ⟨χ', rfl⟩

theorem comp_injective (p : SacksCondition κ) : Function.Injective p.comp := fun _ _ h ↦
  Subtype.ext (ProjectionKeeping.ext fun u ↦ p.1.injective
    (DFunLike.congr_fun (congrArg Subtype.val h) u))

/-- [The condition given by a cell](goal). -/
noncomputable def ofCell (F : Finset κ) (n : ℕ) (s : CantorPower κ) : SacksCondition κ :=
  ⟨.insert F n s, ProjectionKeeping.countablySupported_insert F n s⟩

/-- [If ψ maps u into a cell](hyp:h), then [some stronger condition is below the cell](goal). -/
theorem exists_comp_eq_ofCell_comp (ψ : SacksCondition κ) {F : Finset κ} {n : ℕ}
    {s u : CantorPower κ} (h : SameCell F n s (ψ.1 u)) :
    ∃ χ m, ψ.comp χ = (ofCell F n s).comp m := by
  obtain ⟨χ, hχ, hK⟩ := ProjectionKeeping.exists_forall_mem_of_isOpen ψ.1.continuous
    (isOpen_sameCell F n s) h
  obtain ⟨m, hm⟩ := ProjectionKeeping.exists_eq_insert_comp (g := ψ.1.comp χ) hK
  have hmC : m.CountablySupported :=
    (ProjectionKeeping.countablySupported_insert F n s).of_comp (hm ▸ ψ.2.comp hχ)
  exact ⟨⟨χ, hχ⟩, ⟨m, hmC⟩, Subtype.ext hm⟩

end SacksCondition

open SacksCondition

variable {κ : Type} [Preorder κ]

/-- [The complete Boolean algebra of the iterated Sacks forcing](goal). -/
abbrev SacksAlgebra (κ : Type) [Preorder κ] : Type := ForcingAlgebra (SacksCondition κ)

/-- [The Boolean value that the preimage under p of the generic point is in K](goal). -/
noncomputable def rangeValue (p : SacksCondition κ) (K : Set (CantorPower κ)) : SacksAlgebra κ :=
  ⨆ ψ : {ψ : SacksCondition κ // ∀ x, ψ.1 x ∈ K}, value (p.comp ψ.1)

/-- For [a closed set K](hyp:hK), [the condition p ∘ ψ forces that the preimage under p of the
generic point is in K if and only if the range of ψ is contained in K](goal). -/
theorem forces_rangeValue_iff {p ψ : SacksCondition κ} {K : Set (CantorPower κ)}
    (hK : IsClosed K) : Forces (p.comp ψ) (rangeValue p K) ↔ ∀ x, ψ.1 x ∈ K := by
  constructor
  · intro h x
    by_contra hx
    obtain ⟨χ, hχ, hχK⟩ := ProjectionKeeping.exists_forall_mem_of_isOpen ψ.1.continuous
      hK.isOpen_compl (u := x) hx
    let χ' : SacksCondition κ := of χ hχ
    obtain ⟨r, hr, ⟨η, hη⟩, h'⟩ := forces_iSup_iff.1 h _ (comp_le (p.comp ψ) χ')
    obtain ⟨s, hs, ⟨m, hm⟩⟩ := forces_value_iff.1 h' r le_rfl
    obtain ⟨m', hm'⟩ := hs.trans hr
    have h1 : (ψ.comp χ').comp m' = η.comp m := p.comp_injective (hm'.symm.trans hm)
    have h2 : ψ.1 (χ (m'.1 x)) = η.1 (m.1 x) := DFunLike.congr_fun (congrArg Subtype.val h1) x
    exact hχK (m'.1 x) (h2 ▸ hη _)
  · intro h
    exact (forces_value _).of_le (le_iSup (fun ψ : {ψ : SacksCondition κ // ∀ x, ψ.1 x ∈ K} ↦
      value (p.comp ψ.1)) ⟨ψ, h⟩)

/-- [The name of the value of h at the preimage under p of the generic point](goal). -/
noncomputable def realName (p : SacksCondition κ) (h : CantorPower κ → ℕ → Bool) :
    BooleanName (SacksAlgebra κ) := realN fun n ↦ rangeValue p {x | h x n = true}

@[simp] theorem subV_realName (p : SacksCondition κ) (h : CantorPower κ → ℕ → Bool) :
    subV (realName p h) = ⊤ := subV_realN _

omit [Preorder κ] in
theorem isClopen_bit {h : CantorPower κ → ℕ → Bool} (hh : Continuous h) (n : ℕ) :
    IsClopen {x | h x n = true} :=
  (isClopen_discrete {true}).preimage ((continuous_apply n).comp hh)

/-- For [a continuous function h](hyp:hh), [the condition p ∘ ψ forces that n is a member of the
name of h if and only if h(ψ(x)) contains n for all x](goal). -/
theorem forces_memV_realName_iff {p ψ : SacksCondition κ} {h : CantorPower κ → ℕ → Bool}
    (hh : Continuous h) {n : ℕ} :
    Forces (p.comp ψ) (memV (natN n) (realName p h)) ↔ ∀ x, h (ψ.1 x) n = true := by
  rw [realName, memV_natN_realN]
  exact forces_rangeValue_iff (isClopen_bit hh n).isClosed

/-- [Two names of subsets of ω](hyp:ha,hb) are [forced to be equal](goal) by p if [every stronger
condition forces the same natural numbers to be members of them](hyp:h). -/
theorem forces_eqV_of_forall {p : SacksCondition κ} {a b : BooleanName (SacksAlgebra κ)}
    (ha : Forces p (subV a)) (hb : Forces p (subV b)) (h : ∀ (ψ : SacksCondition κ) (n : ℕ),
      Forces (p.comp ψ) (memV (natN n) a) ↔ Forces (p.comp ψ) (memV (natN n) b)) :
    Forces p (eqV a b) := by
  have key {a b : BooleanName (SacksAlgebra κ)} (h : ∀ (ψ : SacksCondition κ) (n : ℕ),
      Forces (p.comp ψ) (memV (natN n) a) → Forces (p.comp ψ) (memV (natN n) b)) (n : ℕ) :
      value p ⊓ memV (natN n) a ≤ memV (natN n) b := by
    refine le_iff.2 fun q hq ↦ ?_
    obtain ⟨hq, hq'⟩ := forces_inf_iff.1 hq
    refine forces_iff_dense.2 fun r hr ↦ ?_
    obtain ⟨s, hs, ψ, rfl⟩ := forces_value_iff.1 hq r hr
    exact ⟨_, hs, h ψ n (hq'.mono (hs.trans hr))⟩
  exact value_le_iff.1 (le_eqV_of_forall_natN (value_le_iff.2 ha) (value_le_iff.2 hb)
    (key fun ψ n ↦ (h ψ n).1) (key fun ψ n ↦ (h ψ n).2))

/-- [The name of h at p is equal to the name of h ∘ ψ at p ∘ ψ](goal). -/
theorem forces_eqV_realName_comp (p ψ : SacksCondition κ) {h : CantorPower κ → ℕ → Bool}
    (hh : Continuous h) : Forces (p.comp ψ) (eqV (realName p h) (realName (p.comp ψ) (h ∘ ψ.1))) :=
  forces_eqV_of_forall (by simp) (by simp) fun χ n ↦ by
    rw [comp_assoc, forces_memV_realName_iff hh, ← comp_assoc,
      forces_memV_realName_iff (hh.comp ψ.1.continuous)]
    rfl

/-- [The names of a real and of its i-th part](goal). -/
theorem forces_eqV_partN_realName (p : SacksCondition κ) (i : ℕ) {h : CantorPower κ → ℕ → Bool}
    (hh : Continuous h) :
    Forces p (eqV (partN i (realName p h)) (realName p fun x n ↦ h x (Nat.pair i n))) :=
  forces_eqV_of_forall (by simp [partN]) (by simp) fun ψ n ↦ by
    have h1 : Continuous fun (x : CantorPower κ) (n : ℕ) ↦ h x (Nat.pair i n) :=
      continuous_pi fun n ↦ (continuous_apply _).comp hh
    rw [partN, memV_natN_realN, forces_memV_realName_iff hh, forces_memV_realName_iff h1]

/-- **Continuous reading of names**: if [p forces that a is a subset of ω](hyp:ha), then [there are
a stronger condition p ∘ ψ and a continuous function k such that p ∘ ψ forces that a is equal to the
name of k](goal). -/
theorem exists_read {p : SacksCondition κ} {a : BooleanName (SacksAlgebra κ)}
    (ha : Forces p (subV a)) : ∃ (ψ : SacksCondition κ) (k : CantorPower κ → ℕ → Bool),
      Continuous k ∧ Forces (p.comp ψ) (eqV a (realName (p.comp ψ) k)) := by
  classical
  let D (n : ℕ) (q : ProjectionKeeping κ) (y : Bool) : Prop := ∃ hq : q.CountablySupported,
    Forces (of q hq) (bif y then memV (natN n) a else (memV (natN n) a)ᶜ)
  obtain ⟨ψ, hψ, hD⟩ := ProjectionKeeping.exists_reading (D := D)
    (fun n q q' y hq hq' ⟨_, h⟩ ↦ ⟨hq.comp hq', h.mono ⟨⟨q', hq'⟩, rfl⟩⟩) (fun n q hq ↦ by
      by_cases h : ∃ r ≤ of q hq, Forces r (memV (natN n) a)
      · obtain ⟨_, ⟨ψ, rfl⟩, h⟩ := h
        exact ⟨ψ.1, true, ψ.2, hq.comp ψ.2, h⟩
      · push Not at h
        exact ⟨.id κ, false, .id, hq.comp .id, forces_compl_iff.2 h⟩) p.2
  choose F m hFm using hD
  let ψ' : SacksCondition κ := ⟨ψ, hψ⟩
  let q : SacksCondition κ := p.comp ψ'
  let k (x : CantorPower κ) (n : ℕ) : Bool :=
    decide (Forces (q.comp (ofCell (F n) (m n) x)) (memV (natN n) a))
  have hcell (n : ℕ) (x y : CantorPower κ) (h : SameCell (F n) (m n) x y) : k x n = k y n := by
    have h1 : ofCell (F n) (m n) x = ofCell (F n) (m n) y :=
      Subtype.ext (ProjectionKeeping.insert_congr h)
    simp only [k, h1]
  have hk : Continuous k := by
    refine continuous_pi fun n ↦ continuous_iff_continuousAt.2 fun x ↦ ?_
    have h1 : ∀ᶠ y in 𝓝 x, k y n = k x n := by
      filter_upwards [(isOpen_sameCell (F n) (m n) x).mem_nhds (SameCell.refl _ _ x)] with y hy
      exact (hcell n x y hy).symm
    exact (Filter.tendsto_congr' h1).2 tendsto_const_nhds
  have hk' (n : ℕ) (x : CantorPower κ) (h : k x n = false) :
      Forces (q.comp (ofCell (F n) (m n) x)) (memV (natN n) a)ᶜ := by
    obtain ⟨y, hq, hy⟩ := hFm n x
    cases y with
    | false => exact hy
    | true => exact absurd hy (of_decide_eq_false h)
  refine ⟨ψ', k, hk, forces_eqV_of_forall (ha.mono (comp_le p ψ')) (by simp) fun χ n ↦ ?_⟩
  rw [forces_memV_realName_iff hk]
  constructor
  · intro h x
    by_contra hx
    rw [Bool.not_eq_true] at hx
    obtain ⟨χ', m', h1⟩ := χ.exists_comp_eq_ofCell_comp (u := x) (SameCell.refl (F n) (m n) (χ.1 x))
    have h2 : Forces ((q.comp χ).comp χ') (memV (natN n) a) := h.mono (comp_le _ _)
    rw [comp_assoc, h1, ← comp_assoc] at h2
    exact forces_compl_iff.1 (hk' n _ hx) _ (comp_le _ _) h2
  · intro h
    refine forces_iff_dense.2 fun r hr ↦ ?_
    obtain ⟨η, rfl⟩ := hr
    let x₀ : CantorPower κ := fun _ _ ↦ false
    obtain ⟨χ', m', h1⟩ := (χ.comp η).exists_comp_eq_ofCell_comp (u := x₀)
      (SameCell.refl (F n) (m n) ((χ.comp η).1 x₀))
    refine ⟨((q.comp χ).comp η).comp χ', comp_le _ _, ?_⟩
    have h2 : ((q.comp χ).comp η).comp χ' = q.comp ((χ.comp η).comp χ') := rfl
    rw [h2, h1, ← comp_assoc]
    exact (of_decide_eq_true (h (η.1 x₀))).mono (comp_le _ _)

/-! ### The generic point -/

section GenericPoint

variable (U : BooleanUltrafilter (SacksAlgebra κ)) {p : SacksCondition κ}

/-- For [an ultrafilter that contains the value of p](hyp:hp) [there is a point g of C^κ such that
the preimage under p of the generic point is in K if and only if g is, for all clopen sets
K](goal). -/
theorem exists_genericPoint_clopen (hp : value p ∈ U.carrier) : ∃ g : CantorPower κ,
    ∀ K : Set (CantorPower κ), IsClopen K → (rangeValue p K ∈ U.carrier ↔ g ∈ K) := by
  have hforce {b : SacksAlgebra κ} (h : ∀ ψ : SacksCondition κ, Forces (p.comp ψ) b) :
      b ∈ U.carrier := by
    refine U.upward (value_le_iff.2 ?_) hp
    exact h ⟨.id κ, .id⟩
  have hinter {K L : Set (CantorPower κ)} (hK : IsClosed K) (hL : IsClosed L)
      (hKU : rangeValue p K ∈ U.carrier) (hLU : rangeValue p L ∈ U.carrier) :
      rangeValue p (K ∩ L) ∈ U.carrier := by
    refine U.upward ?_ (U.inf_mem hp (U.inf_mem hKU hLU))
    refine le_iff.2 fun q hq ↦ ?_
    obtain ⟨hq, hqK, hqL⟩ := hq
    refine forces_iff_dense.2 fun r hr ↦ ?_
    obtain ⟨s, hs, ψ, rfl⟩ := forces_value_iff.1 hq r hr
    refine ⟨_, hs, (forces_rangeValue_iff (hK.inter hL)).2 fun x ↦ ⟨?_, ?_⟩⟩
    · exact (forces_rangeValue_iff hK).1 (Forces.mono hqK (hs.trans hr)) x
    · exact (forces_rangeValue_iff hL).1 (Forces.mono hqL (hs.trans hr)) x
  have hcompl {K : Set (CantorPower κ)} (hK : IsClopen K) (h : rangeValue p K ∉ U.carrier) :
      rangeValue p Kᶜ ∈ U.carrier := by
    refine ((U.sup_mem_iff _ _).1 (hforce (b := rangeValue p K ⊔ rangeValue p Kᶜ)
      fun ψ ↦ ?_)).resolve_left h
    refine forces_sup_iff.2 fun r hr ↦ ?_
    obtain ⟨χ, rfl⟩ := hr
    let x₀ : CantorPower κ := fun _ _ ↦ false
    by_cases hx : (ψ.comp χ).1 x₀ ∈ K
    · obtain ⟨η, hη, h1⟩ := ProjectionKeeping.exists_forall_mem_of_isOpen (ψ.comp χ).1.continuous
        hK.isOpen hx
      exact ⟨((p.comp ψ).comp χ).comp (of η hη), comp_le _ _, .inl
        ((forces_rangeValue_iff (ψ := (ψ.comp χ).comp (of η hη)) hK.isClosed).2 h1)⟩
    · obtain ⟨η, hη, h1⟩ := ProjectionKeeping.exists_forall_mem_of_isOpen (ψ.comp χ).1.continuous
        hK.compl.isOpen hx
      exact ⟨((p.comp ψ).comp χ).comp (of η hη), comp_le _ _, .inr
        ((forces_rangeValue_iff (ψ := (ψ.comp χ).comp (of η hη)) hK.compl.isClosed).2 h1)⟩
  have hne {K : Set (CantorPower κ)} (h : rangeValue p K ∈ U.carrier) : K.Nonempty := by
    by_contra hK
    rw [not_nonempty_iff_eq_empty] at hK
    refine U.bot_not_mem ?_
    have h1 : rangeValue p K = ⊥ := bot_unique (iSup_le fun ψ ↦ by
      exact absurd (hK.subset (ψ.2 fun _ _ ↦ false)) (notMem_empty _))
    exact h1 ▸ h
  let ι := {K : Set (CantorPower κ) // IsClopen K ∧ rangeValue p K ∈ U.carrier}
  have hfin (t : Finset ι) : ∃ K : ι, K.1 ⊆ ⋂ i ∈ t, i.1 := by
    classical
    induction t using Finset.induction_on with
    | empty => exact ⟨⟨univ, isClopen_univ, hforce fun ψ ↦
        (forces_rangeValue_iff isClosed_univ).2 fun _ ↦ mem_univ _⟩, by simp⟩
    | insert K t _ ih =>
      obtain ⟨L, hL⟩ := ih
      refine ⟨⟨K.1 ∩ L.1, K.2.1.inter L.2.1, hinter K.2.1.isClosed L.2.1.isClosed K.2.2 L.2.2⟩, ?_⟩
      rw [Finset.set_biInter_insert]
      exact inter_subset_inter_right _ hL
  obtain ⟨g, hg⟩ := CompactSpace.iInter_nonempty (t := fun K : ι ↦ K.1) (fun K ↦ K.2.1.isClosed)
    fun t ↦ by
      obtain ⟨K, hK⟩ := hfin t
      exact (hne K.2.2).mono hK
  refine ⟨g, fun K hK ↦ ⟨fun h ↦ mem_iInter.1 hg ⟨K, hK, h⟩, fun h ↦ ?_⟩⟩
  by_contra h'
  exact mem_iInter.1 hg ⟨Kᶜ, hK.compl, hcompl hK h'⟩ h

/-- **The generic point**: for [an ultrafilter that contains the value of p](hyp:hp) [there is a
point g of C^κ such that the value of the name of h at p is h(g), for all continuous functions
h](goal). -/
theorem exists_genericPoint (hp : value p ∈ U.carrier) : ∃ g : CantorPower κ,
    ∀ h : CantorPower κ → ℕ → Bool, Continuous h → realOf U (realName p h) = h g := by
  obtain ⟨g, hg⟩ := exists_genericPoint_clopen U hp
  refine ⟨g, fun h hh ↦ funext fun n ↦ ?_⟩
  rw [Bool.eq_iff_iff, realOf_eq_true_iff, realName, memV_natN_realN]
  exact hg _ (isClopen_bit hh n)

end GenericPoint

end Toolkit.Foundations.SetTheory
