module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.PointedMembershipCodes
public import Mathlib.SetTheory.ZFC.Rank
public import Mathlib.Logic.Denumerable

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.MembershipCode

open Set

variable {c : MembershipCode} {α : CountableOrdinal}

/-- The Mostowski collapse is formed from the actual set of collapsed predecessors. -/
noncomputable def collapse (h : c.valid α) (n : ℕ) : ZFSet.{0} :=
  h.wellFounded.fix (C := fun _ ↦ ZFSet.{0})
    (fun k earlier ↦ ZFSet.range (fun m : {m // c.edge m k} ↦ earlier m.val m.property)) n

theorem collapse_eq (h : c.valid α) (n : ℕ) :
    collapse h n = ZFSet.range (fun m : {m // c.edge m n} ↦ collapse h m.val) := by
  conv_lhs => unfold collapse; rw [WellFounded.fix_eq]
  rfl

theorem mem_collapse_iff (h : c.valid α) (n : ℕ) (A : ZFSet.{0}) :
    A ∈ collapse h n ↔ ∃ m, c.edge m n ∧ collapse h m = A := by
  rw [collapse_eq, ZFSet.mem_range]
  exact ⟨fun ⟨⟨m, hm⟩, he⟩ ↦ ⟨m, hm, he⟩, fun ⟨m, hm, he⟩ ↦ ⟨⟨m, hm⟩, he⟩⟩

theorem rank_collapse (h : c.valid α) (n : ℕ) :
    (collapse h n).rank = (h.wellFounded.apply n).rank := by
  refine h.wellFounded.induction (C := fun k ↦ (collapse h k).rank = (h.wellFounded.apply k).rank) n ?_
  intro k ih
  rw [collapse_eq, ZFSet.rank_range, Acc.rank_eq]
  congr 1
  funext m
  rw [ih m.val m.property]

theorem hereditarily_countable_collapse (h : c.valid α) (n : ℕ) :
    (collapse h n).Hereditarily (fun x ↦ (x : Set ZFSet.{0}).Countable) := by
  refine h.wellFounded.induction (C := fun k ↦
    (collapse h k).Hereditarily (fun x ↦ (x : Set ZFSet.{0}).Countable)) n ?_
  intro k ih
  apply ZFSet.hereditarily_iff.mpr
  constructor
  · rw [collapse_eq, ZFSet.coe_range]
    exact Set.countable_range _
  · intro A hA
    obtain ⟨m, hmk, hm⟩ := (mem_collapse_iff h k A).mp hA
    exact hm ▸ ih m hmk

/-- Extensionality makes collapse injective on the active domain. Unused points
are excluded because all of them collapse to the empty set. -/
theorem collapse_injOn (h : c.valid α) : InjOn (collapse h) {n | c.active n} := by
  intro n hn m hm he
  revert m
  refine h.wellFounded.induction (C := fun k ↦ c.active k →
    ∀ m, c.active m → collapse h k = collapse h m → k = m) n ?_ hn
  intro k ih hk m hm he
  refine h.2.2.1 k m hk hm (fun x ↦ ?_)
  constructor
  · intro hx
    have hxMem : collapse h x ∈ collapse h m := he ▸
      (mem_collapse_iff h k _).mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hym, hyx⟩ := (mem_collapse_iff h m _).mp hxMem
    have hxy := ih x hx (h.2.1 x k hx).1 y (h.2.1 y m hym).1 hyx.symm
    rwa [hxy]
  · intro hx
    have hxMem : collapse h x ∈ collapse h k := he.symm ▸
      (mem_collapse_iff h m _).mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hyk, hyx⟩ := (mem_collapse_iff h k _).mp hxMem
    have hyx' := ih y hyk (h.2.1 y k hyk).1 x (h.2.1 x m hx).1 hyx
    rwa [← hyx']

theorem collapse_mem_collapse_iff (h : c.valid α) {n m : ℕ} (hn : c.active n) :
    collapse h n ∈ collapse h m ↔ c.edge n m := by
  constructor
  · intro hm
    obtain ⟨k, hkm, he⟩ := (mem_collapse_iff h m _).mp hm
    have hkn := collapse_injOn h (h.2.1 k m hkm).1 hn he
    rwa [hkn] at hkm
  · exact fun hm ↦ (mem_collapse_iff h m _).mpr ⟨n, hm, rfl⟩

/-- An isomorphism of the active membership domains preserving the designated root. -/
structure PointedIso (c d : MembershipCode) where
  equiv : {n // c.active n} ≃ {n // d.active n}
  mapRoot : ∀ n, n.val = c.root → (equiv n).val = d.root
  mapEdge : ∀ m n, d.edge (equiv m).val (equiv n).val ↔ c.edge m.val n.val

private theorem exists_collapse_match {d : MembershipCode} {β : CountableOrdinal}
    (hc : c.valid α) (hd : d.valid β) (hr : collapse hc c.root = collapse hd d.root)
    (n : ℕ) (hn : c.active n) : ∃ m, d.active m ∧ collapse hc n = collapse hd m := by
  have hPath := hc.2.2.2.2.1 n hn
  refine Relation.ReflTransGen.head_induction_on
    (motive := fun k _ ↦ ∃ m, d.active m ∧ collapse hc k = collapse hd m)
    hPath ⟨d.root, hd.1, hr⟩ ?_
  intro a b hab _ hb
  obtain ⟨j, _, hj⟩ := hb
  have hMem : collapse hc a ∈ collapse hd j := hj ▸
    (mem_collapse_iff hc b _).mpr ⟨a, hab, rfl⟩
  obtain ⟨k, hkj, hk⟩ := (mem_collapse_iff hd j _).mp hMem
  exact ⟨k, (hd.2.1 k j hkj).1, hk.symm⟩

private theorem collapse_eq_of_pointedIso {d : MembershipCode} {β : CountableOrdinal}
    (hc : c.valid α) (hd : d.valid β) (e : PointedIso c d) (n : ℕ) (hn : c.active n) :
    collapse hc n = collapse hd (e.equiv ⟨n, hn⟩).val := by
  refine hc.wellFounded.induction (C := fun k ↦ ∀ hk : c.active k,
    collapse hc k = collapse hd (e.equiv ⟨k, hk⟩).val) n ?_ hn
  intro k ih hk
  ext A
  rw [mem_collapse_iff, mem_collapse_iff]
  constructor
  · rintro ⟨m, hmk, hm⟩
    let u : {n // c.active n} := ⟨m, (hc.2.1 m k hmk).1⟩
    refine ⟨(e.equiv u).val, (e.mapEdge u ⟨k, hk⟩).mpr hmk, ?_⟩
    exact (ih m hmk u.property).symm.trans hm
  · rintro ⟨j, hj, hA⟩
    let v : {n // d.active n} := ⟨j, (hd.2.1 j _ hj).1⟩
    let u := e.equiv.symm v
    have hUV : e.equiv u = v := e.equiv.apply_symm_apply v
    have hm : c.edge u.val k := by
      apply (e.mapEdge u ⟨k, hk⟩).mp
      rw [hUV]
      exact hj
    refine ⟨u.val, hm, (ih u.val hm u.property).trans ?_⟩
    rwa [hUV]

/-- The collapsed roots are equal exactly when the two pointed active codes are isomorphic. -/
theorem collapse_root_eq_iff_nonempty_pointedIso {d : MembershipCode} {β : CountableOrdinal}
    (hc : c.valid α) (hd : d.valid β) :
    collapse hc c.root = collapse hd d.root ↔ Nonempty (PointedIso c d) := by
  classical
  constructor
  · intro hr
    let partner (n : {n // c.active n}) := exists_collapse_match hc hd hr n.val n.property
    let f (n : {n // c.active n}) : {n // d.active n} :=
      ⟨(partner n).choose, (partner n).choose_spec.1⟩
    have hf (n : {n // c.active n}) : collapse hc n.val = collapse hd (f n).val :=
      (partner n).choose_spec.2
    have hinj : Function.Injective f := by
      intro x y he
      apply Subtype.ext
      apply collapse_injOn hc x.property y.property
      rw [hf x, hf y, he]
    have hsurj : Function.Surjective f := by
      intro y
      obtain ⟨n, hn, hEq⟩ := exists_collapse_match hd hc hr.symm y.val y.property
      let x : {n // c.active n} := ⟨n, hn⟩
      refine ⟨x, Subtype.ext ?_⟩
      exact collapse_injOn hd (f x).property y.property ((hf x).symm.trans hEq.symm)
    let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
    refine ⟨⟨e, ?_, ?_⟩⟩
    · intro n hn
      change (f n).val = d.root
      apply collapse_injOn hd (f n).property hd.1
      rw [← hf, hn]
      exact hr
    · intro m n
      change d.edge (f m).val (f n).val ↔ c.edge m.val n.val
      rw [← collapse_mem_collapse_iff hd (f m).property, ← hf m, ← hf n,
        collapse_mem_collapse_iff hc m.property]
  · rintro ⟨e⟩
    have h := collapse_eq_of_pointedIso hc hd e c.root hc.1
    rwa [e.mapRoot ⟨c.root, hc.1⟩ rfl] at h

/-- A permutation of the underlying naturals carrying the active domain, root,
and membership relation to those of a second code. -/
def relabeledBy (c d : MembershipCode) (σ : Equiv.Perm ℕ) : Prop :=
  (∀ n, c.active n ↔ d.active (σ n)) ∧ σ c.root = d.root ∧
    ∀ m n, c.edge m n ↔ d.edge (σ m) (σ n)

theorem nonempty_pointedIso_iff_exists_relabeling {d : MembershipCode} {β : CountableOrdinal}
    (hc : c.valid α) (hd : d.valid β) :
    Nonempty (PointedIso c d) ↔ ∃ σ : Equiv.Perm ℕ, relabeledBy c d σ := by
  classical
  constructor
  · rintro ⟨e⟩
    let I := {n // ¬c.active n}
    let J := {n // ¬d.active n}
    let : Infinite I := infinite_coe_iff.mpr hc.infinite_inactive
    let : Infinite J := infinite_coe_iff.mpr hd.infinite_inactive
    let : Denumerable I := Denumerable.ofEncodableOfInfinite I
    let : Denumerable J := Denumerable.ofEncodableOfInfinite J
    let unused : I ≃ J := (Denumerable.eqv I).trans (Denumerable.eqv J).symm
    let σ : Equiv.Perm ℕ := (Equiv.sumCompl c.active).symm.trans
      ((e.equiv.sumCongr unused).trans (Equiv.sumCompl d.active))
    have hActive (n : ℕ) (hn : c.active n) : σ n = (e.equiv ⟨n, hn⟩).val := by
      simp [σ, Equiv.sumCompl_symm_apply_of_pos hn] <;> rfl
    have hInactive (n : ℕ) (hn : ¬c.active n) : σ n = (unused ⟨n, hn⟩).val := by
      simp [σ, Equiv.sumCompl_symm_apply_of_neg hn] <;> rfl
    have hDom (n : ℕ) : c.active n ↔ d.active (σ n) := by
      by_cases hn : c.active n
      · rw [hActive n hn]
        exact ⟨fun _ ↦ (e.equiv ⟨n, hn⟩).property, fun _ ↦ hn⟩
      · rw [hInactive n hn]
        exact ⟨fun h ↦ (hn h).elim, fun h ↦ ((unused ⟨n, hn⟩).property h).elim⟩
    refine ⟨σ, hDom, (hActive _ hc.1).trans (e.mapRoot ⟨c.root, hc.1⟩ rfl), ?_⟩
    intro m n
    constructor
    · intro he
      obtain ⟨hm, hn⟩ := hc.2.1 m n he
      rw [hActive _ hm, hActive _ hn]
      exact (e.mapEdge ⟨m, hm⟩ ⟨n, hn⟩).mpr he
    · intro he
      obtain ⟨hm', hn'⟩ := hd.2.1 (σ m) (σ n) he
      have hm := (hDom m).mpr hm'
      have hn := (hDom n).mpr hn'
      rw [hActive _ hm, hActive _ hn] at he
      exact (e.mapEdge ⟨m, hm⟩ ⟨n, hn⟩).mp he
  · rintro ⟨σ, hDom, hRoot, hEdge⟩
    refine ⟨⟨σ.subtypeEquiv hDom, ?_, fun m n ↦ (hEdge m.val n.val).symm⟩⟩
    intro n hn
    change σ n.val = d.root
    rwa [hn]

theorem collapse_root_eq_iff_exists_relabeling {d : MembershipCode} {β : CountableOrdinal}
    (hc : c.valid α) (hd : d.valid β) :
    collapse hc c.root = collapse hd d.root ↔ ∃ σ : Equiv.Perm ℕ, relabeledBy c d σ :=
  (collapse_root_eq_iff_nonempty_pointedIso hc hd).trans
    (nonempty_pointedIso_iff_exists_relabeling hc hd)

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.MembershipCode
