module

public import Papers.DixmierSpectra260926319v2.Certificate.RelativeConstructibility
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.ModelTheory.Encoding
public import Mathlib.SetTheory.ZFC.Ordinal
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Condensation for the relative constructible hierarchy

Let N be a countable set of sets which contains, for each ordinal o in N, the sets definable over
the stage L_o[a] from parameters in N, and with each element of L[a] its definition. The transitive
collapse of N maps the elements of N in a stage of L[a] onto a stage of L[a'], where a' is the
collapse of a. Because N is countable, the index of the stage is a countable ordinal.

The proof is semantic. The closure of N gives the Tarski–Vaught criterion for each stage, so no
absoluteness of the hierarchy is needed.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open FirstOrder FirstOrder.Language Order

universe u v

/-! ### Countable closed sets -/

/-- [If every finite list has a countable set of successors](hyp:hT), then [each countable
set](hyp:hS) [is contained in a countable set which is closed under successors](goal). -/
theorem exists_countable_closed {X : Type v} (T : List X → Set X) (hT : ∀ l, (T l).Countable)
    {S : Set X} (hS : S.Countable) :
    ∃ N : Set X, S ⊆ N ∧ N.Countable ∧ ∀ l : List X, (∀ x ∈ l, x ∈ N) → T l ⊆ N := by
  let F : Set X → Set X := fun N ↦ N ∪ ⋃ l : List N, T (l.map Subtype.val)
  let N : ℕ → Set X := fun n ↦ F^[n] S
  have hsucc (n : ℕ) : N (n + 1) = F (N n) := Function.iterate_succ_apply' F n S
  have hmono : Monotone N := monotone_nat_of_le_succ fun n ↦ by
    rw [hsucc]; exact Set.subset_union_left
  have hcount (n : ℕ) : (N n).Countable := by
    induction n with
    | zero => exact hS
    | succ n ih =>
      rw [hsucc]
      have := ih.to_subtype
      exact ih.union (Set.countable_iUnion fun l ↦ hT _)
  refine ⟨⋃ n, N n, Set.subset_iUnion N 0, Set.countable_iUnion hcount, fun l hl ↦ ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, ∀ x ∈ l, x ∈ N n := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons x l ih =>
      obtain ⟨n, hn⟩ := ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hl x List.mem_cons_self)
      refine ⟨max n m, fun y hy ↦ ?_⟩
      obtain rfl | hy := List.mem_cons.mp hy
      · exact hmono (le_max_right _ _) hm
      · exact hmono (le_max_left _ _) (hn y hy)
  refine Set.Subset.trans ?_ (Set.subset_iUnion N (n + 1))
  rw [hsucc]
  refine Set.Subset.trans ?_ Set.subset_union_right
  refine Set.Subset.trans (Eq.subset ?_)
    (Set.subset_iUnion (fun l : List (N n) ↦ T (l.map Subtype.val)) (l.attach.map fun x ↦
      ⟨x.1, hn x.1 x.2⟩))
  simp [List.map_map, Function.comp_def]

/-! ### The transitive collapse -/

/-- The transitive collapse of a set N of sets. -/
noncomputable def setCollapse (N : Set ZFSet.{u}) (x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun y : {y : x // y.1 ∈ N} ↦ setCollapse N y.1.1
termination_by x
decreasing_by exact y.1.2

theorem mem_setCollapse {N : Set ZFSet.{u}} {x z : ZFSet.{u}} :
    z ∈ setCollapse N x ↔ ∃ y ∈ x, y ∈ N ∧ setCollapse N y = z := by
  rw [setCollapse, ZFSet.mem_range]
  exact ⟨fun ⟨y, h⟩ ↦ ⟨y.1.1, y.1.2, y.2, h⟩, fun ⟨y, h1, h2, h⟩ ↦ ⟨⟨⟨y, h1⟩, h2⟩, h⟩⟩

/-- The sets which are countable, with countable elements, and so on. -/
inductive IsHereditarilyCountable : ZFSet.{u} → Prop
  | intro (x : ZFSet.{u}) (hx : {z | z ∈ x}.Countable)
      (h : ∀ y ∈ x, IsHereditarilyCountable y) : IsHereditarilyCountable x

theorem IsHereditarilyCountable.countable {x : ZFSet.{u}} (h : IsHereditarilyCountable x) :
    {z | z ∈ x}.Countable := by
  cases h; assumption

theorem IsHereditarilyCountable.of_mem {x y : ZFSet.{u}} (h : IsHereditarilyCountable x)
    (hy : y ∈ x) : IsHereditarilyCountable y := by
  cases h with | intro _ _ h => exact h y hy

/-! ### Definable subsets of a stage -/

/-- The subset of s which a formula defines from given parameters. It is empty if a parameter isn't
in s. -/
noncomputable def definedSubset (a s : ZFSet.{u}) {n : ℕ}
    (φ : relativeMembershipLanguage.Formula (Option (Fin n))) (p : Fin n → ZFSet.{u}) :
    ZFSet.{u} :=
  letI := relativeMembershipStructure a s
  ZFSet.sep (fun z ↦ ∃ (h : z ∈ s) (hp : ∀ i, p i ∈ s),
    φ.Realize (fun i : Option (Fin n) ↦ i.elim (⟨z, h⟩ : {z // z ∈ s}) fun i ↦ ⟨p i, hp i⟩)) s

theorem mem_definedSubset_iff {a s : ZFSet.{u}} {n : ℕ}
    {φ : relativeMembershipLanguage.Formula (Option (Fin n))} {p : Fin n → ZFSet.{u}}
    (hp : ∀ i, p i ∈ s) (z : {z // z ∈ s}) :
    letI := relativeMembershipStructure a s
    z.1 ∈ definedSubset a s φ p ↔
      φ.Realize (fun i : Option (Fin n) ↦ i.elim z fun i ↦ (⟨p i, hp i⟩ : {z // z ∈ s})) := by
  rw [definedSubset, ZFSet.mem_sep]
  exact ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ⟨z.2, z.2, hp, h⟩⟩

theorem mem_of_mem_definedSubset {a s : ZFSet.{u}} {n : ℕ}
    {φ : relativeMembershipLanguage.Formula (Option (Fin n))} {p : Fin n → ZFSet.{u}}
    {z : ZFSet.{u}} (hz : z ∈ definedSubset a s φ p) : z ∈ s := (ZFSet.mem_sep.mp hz).1

theorem mem_relativeDef_iff_exists {a s x : ZFSet.{u}} :
    x ∈ relativeDef a s ↔ ∃ (n : ℕ) (φ : relativeMembershipLanguage.Formula (Option (Fin n)))
      (p : Fin n → ZFSet.{u}), (∀ i, p i ∈ s) ∧ x = definedSubset a s φ p := by
  rw [mem_relativeDef_iff]
  constructor
  · rintro ⟨hxs, n, p, φ, h⟩
    refine ⟨n, φ, fun i ↦ (p i).1, fun i ↦ (p i).2, ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
    · exact (mem_definedSubset_iff (fun i ↦ (p i).2) ⟨z, hxs hz⟩).mpr ((h ⟨z, hxs hz⟩).mp hz)
    · have hzs := mem_of_mem_definedSubset hz
      exact (h ⟨z, hzs⟩).mpr ((mem_definedSubset_iff (fun i ↦ (p i).2) ⟨z, hzs⟩).mp hz)
  · rintro ⟨n, φ, p, hp, rfl⟩
    exact ⟨fun z hz ↦ mem_of_mem_definedSubset hz, n, fun i ↦ ⟨p i, hp i⟩, φ, fun z ↦
      mem_definedSubset_iff hp z⟩

instance (n : ℕ) : Countable (relativeMembershipLanguage.Functions n) :=
  inferInstanceAs (Countable Empty)

instance (n : ℕ) : Countable (relativeMembershipLanguage.Relations n) := by
  refine ⟨fun r ↦ match n, r with | 1, _ => 0 | 2, _ => 1 | _, _ => 2, ?_⟩
  intro r r' _
  cases r <;> cases r' <;> rfl

/-- The definable subsets of a countable set are countably many. -/
theorem countable_relativeDef {a s : ZFSet.{u}} (hs : {z | z ∈ s}.Countable) :
    {z | z ∈ relativeDef a s}.Countable := by
  have := hs.to_subtype
  refine (Set.countable_range fun q : Σ n : ℕ,
    relativeMembershipLanguage.Formula (Option (Fin n)) × (Fin n → {z | z ∈ s}) ↦
      definedSubset a s q.2.1 fun i ↦ (q.2.2 i).1).mono ?_
  intro x hx
  obtain ⟨n, φ, p, hp, rfl⟩ := mem_relativeDef_iff_exists.mp hx
  exact ⟨⟨n, φ, fun i ↦ ⟨p i, hp i⟩⟩, rfl⟩

/-! ### Closed sets -/

/-- The closure conditions on a set N of sets under which the collapse maps stages to stages. -/
structure IsCondensing (a : ZFSet.{u}) (N : Set ZFSet.{u}) : Prop where
  exists_mem : ∀ x ∈ N, ∀ y ∈ x, ∃ z ∈ N, z ∈ x
  ext : ∀ x ∈ N, ∀ y ∈ N, (∀ z ∈ N, z ∈ x ↔ z ∈ y) → x = y
  definable : ∀ o : Ordinal.{u}, o.toZFSet ∈ N → ∀ (n : ℕ)
    (φ : relativeMembershipLanguage.Formula (Option (Fin n))) (p : Fin n → ZFSet.{u}),
    (∀ i, p i ∈ N) → definedSubset a (relativeStage a o) φ p ∈ N
  index : ∀ x ∈ N, x ∈ relativeConstructibleClass a → ∃ o : Ordinal.{u}, o.toZFSet ∈ N ∧
    (∀ c, x ∈ relativeStage a c → o < c) ∧ ∃ (n : ℕ)
      (φ : relativeMembershipLanguage.Formula (Option (Fin n))) (p : Fin n → ZFSet.{u}),
      (∀ i, p i ∈ N) ∧ (∀ i, p i ∈ relativeStage a o) ∧
        x = definedSubset a (relativeStage a o) φ p

/-- Each element of L[a] has a least index o for which it is definable over the stage o. -/
theorem exists_least_index {a x : ZFSet.{u}} (hx : x ∈ relativeConstructibleClass a) :
    ∃ o : Ordinal.{u}, (∀ c, x ∈ relativeStage a c → o < c) ∧ ∃ (n : ℕ)
      (φ : relativeMembershipLanguage.Formula (Option (Fin n))) (p : Fin n → ZFSet.{u}),
      (∀ i, p i ∈ relativeStage a o) ∧ x = definedSubset a (relativeStage a o) φ p := by
  have hne : {o | x ∈ relativeDef a (relativeStage a o)}.Nonempty := by
    obtain ⟨c, hc⟩ := hx
    obtain ⟨o, _, ho⟩ := mem_relativeStage_iff.mp hc
    exact ⟨o, ho⟩
  refine ⟨sInf {o | x ∈ relativeDef a (relativeStage a o)}, fun c hc ↦ ?_,
    mem_relativeDef_iff_exists.mp (csInf_mem hne)⟩
  obtain ⟨o, ho, hx⟩ := mem_relativeStage_iff.mp hc
  exact (csInf_le (OrderBot.bddBelow _) (show o ∈ {o | x ∈ relativeDef a (relativeStage a o)}
    from hx)).trans_lt ho

/-- **Existence of condensing sets**: [each countable set of sets](hyp:hS) [is contained in a
countable condensing set, which contains the elements of its countable elements, and which is closed
under a given countable-valued operation](goal). -/
theorem exists_isCondensing (a : ZFSet.{u}) (R : ZFSet.{u} → Set ZFSet.{u})
    (hR : ∀ x, (R x).Countable) {S : Set ZFSet.{u}} (hS : S.Countable) :
    ∃ N : Set ZFSet.{u}, S ⊆ N ∧ N.Countable ∧ IsCondensing a N ∧
      (∀ x ∈ N, {z | z ∈ x}.Countable → ∀ z ∈ x, z ∈ N) ∧ ∀ x ∈ N, R x ⊆ N := by
  classical
  let ch : ZFSet.{u} → ZFSet.{u} := fun x ↦ if h : ∃ y, y ∈ x then h.choose else ∅
  let sd : ZFSet.{u} × ZFSet.{u} → ZFSet.{u} := fun q ↦
    if h : ∃ z, ¬ (z ∈ q.1 ↔ z ∈ q.2) then h.choose else ∅
  let ix : ZFSet.{u} → Ordinal.{u} := fun x ↦
    if h : x ∈ relativeConstructibleClass a then (exists_least_index h).choose else 0
  let W : ZFSet.{u} → Set ZFSet.{u} := fun x ↦
    if h : x ∈ relativeConstructibleClass a then
      Set.range (exists_least_index h).choose_spec.2.choose_spec.choose_spec.choose else ∅
  let D (l : List ZFSet.{u}) : (Σ n : ℕ, relativeMembershipLanguage.Formula (Option (Fin n)) ×
      {x // x ∈ l} × (Fin n → {x // x ∈ l})) → ZFSet.{u} := fun q ↦
    definedSubset a (relativeStage a q.2.2.1.1.rank) q.2.1 fun i ↦ (q.2.2.2 i).1
  let T : List ZFSet.{u} → Set ZFSet.{u} := fun l ↦
    (ch '' {x | x ∈ l}) ∪ (sd '' ({x | x ∈ l} ×ˢ {x | x ∈ l})) ∪
      ((fun x ↦ (ix x).toZFSet) '' {x | x ∈ l}) ∪ (⋃ x ∈ {x | x ∈ l}, W x) ∪
      (⋃ x ∈ {x | x ∈ l ∧ {z | z ∈ x}.Countable}, {z | z ∈ x}) ∪ (⋃ x ∈ {x | x ∈ l}, R x) ∪
      Set.range (D l)
  have hl (l : List ZFSet.{u}) : {x | x ∈ l}.Countable := l.finite_toSet.countable
  have hW (x : ZFSet.{u}) : (W x).Countable := by
    simp only [W]
    split_ifs
    · exact Set.countable_range _
    · exact Set.countable_empty
  have hT (l : List ZFSet.{u}) : (T l).Countable := by
    have : Finite {x // x ∈ l} := l.finite_toSet.to_subtype
    refine ((((((hl l).image _).union (((hl l).prod (hl l)).image _)).union
      ((hl l).image _)).union ((hl l).biUnion fun x _ ↦ hW x)).union
        (Set.Countable.biUnion ((hl l).mono fun x hx ↦ hx.1) fun x hx ↦ hx.2)).union
          ((hl l).biUnion fun x _ ↦ hR x) |>.union (Set.countable_range _)
  obtain ⟨N, hSN, hN, h⟩ := exists_countable_closed T hT hS
  have h1 {x : ZFSet.{u}} (hx : x ∈ N) : T [x] ⊆ N := h [x] (by simpa using hx)
  have hix {x : ZFSet.{u}} (hx : x ∈ N) : (ix x).toZFSet ∈ N :=
    h1 hx (.inl (.inl (.inl (.inl (.inr ⟨x, by simp, rfl⟩)))))
  have hWN {x : ZFSet.{u}} (hx : x ∈ N) : W x ⊆ N := fun z hz ↦
    h1 hx (.inl (.inl (.inl (.inr (Set.mem_biUnion (x := x) (by simp) hz)))))
  refine ⟨N, hSN, hN, ⟨fun x hx y _hy ↦ ⟨ch x, h1 hx ?_, ?_⟩, fun x hx y hy hxy ↦ ?_,
    fun o ho n φ p hp ↦ ?_, fun x hx hxa ↦ ?_⟩, fun x hx hxc z hz ↦ ?_, fun x hx z hz ↦ ?_⟩
  · exact .inl (.inl (.inl (.inl (.inl (.inl ⟨x, by simp, rfl⟩)))))
  · have h2 : ∃ y, y ∈ x := ⟨y, _hy⟩
    simp only [ch, dif_pos h2]
    exact h2.choose_spec
  · by_contra hne
    have h2 : ∃ z, ¬ (z ∈ x ↔ z ∈ y) := by
      by_contra! h3
      exact hne (ZFSet.ext h3)
    have h3 : sd (x, y) ∈ N := h [x, y] (by simp [hx, hy])
      (.inl (.inl (.inl (.inl (.inl (.inr ⟨(x, y), by simp, rfl⟩))))))
    have h4 := hxy _ h3
    simp only [sd, dif_pos h2] at h4
    exact h2.choose_spec h4
  · have h2 := h (o.toZFSet :: List.ofFn p) (by
      intro x hx
      obtain rfl | hx := List.mem_cons.mp hx
      · exact ho
      · obtain ⟨i, rfl⟩ := (List.mem_ofFn' p x).mp hx
        exact hp i)
    refine h2 (.inr ⟨⟨n, φ, ⟨o.toZFSet, List.mem_cons_self⟩, fun i ↦ ⟨p i, ?_⟩⟩, ?_⟩)
    · exact List.mem_cons_of_mem _ ((List.mem_ofFn' p _).mpr ⟨i, rfl⟩)
    · simp only [D, Ordinal.rank_toZFSet]
  · have h2 := (exists_least_index hxa).choose_spec
    have h3 := hix hx
    simp only [ix, dif_pos hxa] at h3
    refine ⟨_, h3, h2.1, _, _, _, fun i ↦ hWN hx ?_, h2.2.choose_spec.choose_spec.choose_spec⟩
    simp only [W, dif_pos hxa]
    exact Set.mem_range_self i
  · exact h1 hx (.inl (.inl (.inr (Set.mem_biUnion (x := x) ⟨by simp, hxc⟩ hz))))
  · exact h1 hx (.inl (.inr (Set.mem_biUnion (x := x) (by simp) hz)))

/-! ### The collapse of a closed set -/

variable {a : ZFSet.{u}} {N : Set ZFSet.{u}}

/-- The collapse is injective on a condensing set. -/
theorem IsCondensing.setCollapse_injOn (hN : IsCondensing a N) :
    ∀ x ∈ N, ∀ y ∈ N, setCollapse N x = setCollapse N y → x = y := by
  intro x
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro hx y hy h
    refine hN.ext x hx y hy fun z hz ↦ ⟨fun hzx ↦ ?_, fun hzy ↦ ?_⟩
    · obtain ⟨w, hw, hwN, hwz⟩ := mem_setCollapse.mp (h ▸ mem_setCollapse.mpr ⟨z, hzx, hz, rfl⟩)
      rwa [ih z hzx hz w hwN hwz.symm]
    · obtain ⟨w, hw, hwN, hwz⟩ := mem_setCollapse.mp (h ▸ mem_setCollapse.mpr ⟨z, hzy, hz, rfl⟩)
      rwa [← ih w hw hwN z hz hwz]

/-- The collapse preserves and reflects membership of the elements of N. The second set can be
arbitrary. -/
theorem IsCondensing.setCollapse_mem_iff (hN : IsCondensing a N) {x y : ZFSet.{u}} (hx : x ∈ N) :
    setCollapse N x ∈ setCollapse N y ↔ x ∈ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_setCollapse.mpr ⟨x, h, hx, rfl⟩⟩
  obtain ⟨z, hz, hzN, h⟩ := mem_setCollapse.mp h
  rwa [← hN.setCollapse_injOn z hzN x hx h]

/-- The collapse of an ordinal is an ordinal. -/
theorem isOrdinal_setCollapse {x : ZFSet.{u}} (hx : x.IsOrdinal) :
    (setCollapse N x).IsOrdinal := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    refine ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr ⟨fun y hy z hz ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨y, hyx, -, rfl⟩ := mem_setCollapse.mp hy
      obtain ⟨z, hzy, hzN, rfl⟩ := mem_setCollapse.mp hz
      exact mem_setCollapse.mpr ⟨z, hx.isTransitive.mem_trans hzy hyx, hzN, rfl⟩
    · obtain ⟨y, hyx, -, rfl⟩ := mem_setCollapse.mp hy
      exact ih y hyx (hx.mem hyx)

/-- The collapse as a map of ordinals. -/
noncomputable def ordinalCollapse (N : Set ZFSet.{u}) (o : Ordinal.{u}) : Ordinal.{u} :=
  (setCollapse N o.toZFSet).rank

theorem toZFSet_ordinalCollapse (o : Ordinal.{u}) :
    (ordinalCollapse N o).toZFSet = setCollapse N o.toZFSet :=
  (isOrdinal_setCollapse (ZFSet.isOrdinal_toZFSet o)).toZFSet_rank_eq

theorem lt_ordinalCollapse_iff {o d : Ordinal.{u}} :
    d < ordinalCollapse N o ↔ ∃ c < o, c.toZFSet ∈ N ∧ ordinalCollapse N c = d := by
  rw [← Ordinal.toZFSet_mem_toZFSet_iff, toZFSet_ordinalCollapse, mem_setCollapse]
  constructor
  · rintro ⟨y, hy, hyN, h⟩
    obtain ⟨c, hc, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
    exact ⟨c, hc, hyN, by rw [ordinalCollapse, h, Ordinal.rank_toZFSet]⟩
  · rintro ⟨c, hc, hcN, rfl⟩
    exact ⟨c.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hc, hcN,
      (toZFSet_ordinalCollapse c).symm⟩

/-- The collapse of a countable set has countable ordinals only. -/
theorem ordinalCollapse_lt_omega_one (hN : N.Countable) (o : Ordinal.{u}) :
    ordinalCollapse N o < Ordinal.omega.{u} 1 := by
  have h1 : (Set.Iio (ordinalCollapse N o)).Countable := by
    refine (hN.image fun x ↦ (setCollapse N x).rank).mono fun d hd ↦ ?_
    obtain ⟨c, -, hc, rfl⟩ := lt_ordinalCollapse_iff.mp hd
    exact ⟨_, hc, rfl⟩
  have h2 := h1.le_aleph0
  rw [Cardinal.mk_Iio_ordinal, ← Cardinal.lift_aleph0.{u + 1, u}, Cardinal.lift_le] at h2
  rw [← Cardinal.ord_aleph, Cardinal.lt_ord]
  exact h2.trans_lt Cardinal.aleph0_lt_aleph_one

/-- One step of the collapse: if the collapse maps the elements of N in the stage c onto a stage
of the collapsed hierarchy, then it maps the definable subsets with parameters in N to the subsets
with the same definition. -/
theorem IsCondensing.setCollapse_definedSubset (hN : IsCondensing a N) {c d : Ordinal.{u}}
    (hc : c.toZFSet ∈ N)
    (h : ∀ y, y ∈ relativeStage (setCollapse N a) d ↔
      ∃ x ∈ N, x ∈ relativeStage a c ∧ setCollapse N x = y)
    {n : ℕ} (φ : relativeMembershipLanguage.Formula (Option (Fin n))) {p : Fin n → ZFSet.{u}}
    (hpN : ∀ i, p i ∈ N) (hp : ∀ i, p i ∈ relativeStage a c) :
    setCollapse N (definedSubset a (relativeStage a c) φ p) =
      definedSubset (setCollapse N a) (relativeStage (setCollapse N a) d) φ
        fun i ↦ setCollapse N (p i) := by
  let s := relativeStage a c
  let t := relativeStage (setCollapse N a) d
  let _ := relativeMembershipStructure a s
  let _ := relativeMembershipStructure (setCollapse N a) t
  choose g hgN hgs hg using fun y : {y // y ∈ t} ↦ (h y.1).mp y.2
  have hgπ {x : ZFSet.{u}} (hx : x ∈ N) (hxs : x ∈ s) :
      g ⟨setCollapse N x, (h _).mpr ⟨x, hx, hxs, rfl⟩⟩ = x :=
    hN.setCollapse_injOn _ (hgN _) _ hx (hg _)
  -- The inverse of the collapse is an elementary embedding by the Tarski–Vaught criterion.
  let f : {y // y ∈ t} ↪[relativeMembershipLanguage] {x // x ∈ s} :=
    { toFun := fun y ↦ ⟨g y, hgs y⟩
      inj' := fun y z hyz ↦ Subtype.ext (by
        have h1 : g y = g z := congrArg Subtype.val hyz
        rw [← hg y, ← hg z, h1])
      map_fun' := fun {n} k ↦ nomatch k
      map_rel' := by
        intro n r v
        cases r with
        | oracle =>
          change g (v 0) ∈ a ↔ (v 0).1 ∈ setCollapse N a
          rw [← hg (v 0), hN.setCollapse_mem_iff (hgN _)]
        | membership =>
          change g (v 0) ∈ g (v 1) ↔ (v 0).1 ∈ (v 1).1
          rw [← hg (v 0), ← hg (v 1), hN.setCollapse_mem_iff (hgN _)] }
  have hTV : ∀ (n : ℕ) (φ : relativeMembershipLanguage.BoundedFormula Empty (n + 1))
      (x : Fin n → {y // y ∈ t}) (z : {x // x ∈ s}),
      φ.Realize default (Fin.snoc (f ∘ x) z : _ → {x // x ∈ s}) →
        ∃ b, φ.Realize default (Fin.snoc (f ∘ x) (f b) : _ → {x // x ∈ s}) := by
    intro n ψ x z hz
    let ψ' : relativeMembershipLanguage.Formula (Option (Fin n)) :=
      ψ.toFormula.relabel (Sum.elim Empty.elim (Fin.lastCases none some))
    have hψ (w : {x // x ∈ s}) : ψ'.Realize (fun i : Option (Fin n) ↦ i.elim w (f ∘ x)) ↔
        ψ.Realize default (Fin.snoc (f ∘ x) w : _ → {x // x ∈ s}) := by
      rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
      refine iff_of_eq (congrArg₂ (fun (v : Empty → {x // x ∈ s}) w ↦ ψ.Realize v w)
        (Subsingleton.elim _ _) (funext fun i ↦ ?_))
      refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · simp only [Function.comp_apply, Sum.elim_inr, Fin.lastCases_last, Fin.snoc_last]
        rfl
      · simp only [Function.comp_apply, Sum.elim_inr, Fin.lastCases_castSucc, Fin.snoc_castSucc]
        rfl
    have hD := hN.definable c hc n ψ' (fun i ↦ g (x i)) fun i ↦ hgN _
    have hmem (w : {x // x ∈ s}) := mem_definedSubset_iff (a := a) (φ := ψ')
      (fun i ↦ hgs (x i)) w
    obtain ⟨y, hyN, hy⟩ := hN.exists_mem _ hD z.1 ((hmem z).mpr ((hψ z).mpr hz))
    have hys : y ∈ s := mem_of_mem_definedSubset hy
    refine ⟨⟨setCollapse N y, (h _).mpr ⟨y, hyN, hys, rfl⟩⟩, ?_⟩
    rw [show f ⟨setCollapse N y, (h _).mpr ⟨y, hyN, hys, rfl⟩⟩ = ⟨y, hys⟩ from
      Subtype.ext (hgπ hyN hys)]
    exact (hψ ⟨y, hys⟩).mp ((hmem ⟨y, hys⟩).mp hy)
  let e := f.toElementaryEmbedding hTV
  have hpt (i : Fin n) : setCollapse N (p i) ∈ t := (h _).mpr ⟨p i, hpN i, hp i, rfl⟩
  have hdef := hN.definable c hc n φ p hpN
  -- Compare the two definitions at an element of the collapsed stage.
  have key {x : ZFSet.{u}} (hx : x ∈ N) (hxs : x ∈ s) :
      x ∈ definedSubset a s φ p ↔
        setCollapse N x ∈ definedSubset (setCollapse N a) t φ fun i ↦ setCollapse N (p i) := by
    have hxt : setCollapse N x ∈ t := (h _).mpr ⟨x, hx, hxs, rfl⟩
    refine (mem_definedSubset_iff hp ⟨x, hxs⟩).trans
      (Iff.trans ?_ (mem_definedSubset_iff hpt ⟨_, hxt⟩).symm)
    rw [← e.map_formula φ]
    refine iff_of_eq (congrArg φ.Realize (funext fun i ↦ ?_))
    cases i with
    | none => exact Subtype.ext (hgπ hx hxs).symm
    | some i => exact Subtype.ext (hgπ (hpN i) (hp i)).symm
  ext y
  rw [mem_setCollapse]
  constructor
  · rintro ⟨x, hx, hxN, rfl⟩
    exact (key hxN (mem_of_mem_definedSubset hx)).mp hx
  · intro hy
    obtain ⟨x, hxN, hxs, rfl⟩ := (h y).mp (mem_of_mem_definedSubset hy)
    exact ⟨x, (key hxN hxs).mpr hy, hxN, rfl⟩

/-- **Condensation**: [the collapse of a condensing set](hyp:hN) [maps the elements in a stage of
L[a] onto a stage of the hierarchy of the collapsed predicate](goal). -/
theorem IsCondensing.mem_relativeStage_iff (hN : IsCondensing a N) (o : Ordinal.{u}) :
    ∀ y, y ∈ relativeStage (setCollapse N a) (ordinalCollapse N o) ↔
      ∃ x ∈ N, x ∈ relativeStage a o ∧ setCollapse N x = y := by
  induction o using WellFoundedLT.induction with
  | _ o ih =>
    intro y
    constructor
    · intro hy
      obtain ⟨d, hd, hy⟩ := Arithmetic.mem_relativeStage_iff.mp hy
      obtain ⟨c, hco, hcN, rfl⟩ := lt_ordinalCollapse_iff.mp hd
      obtain ⟨n, φ, q, hq, rfl⟩ := mem_relativeDef_iff_exists.mp hy
      choose p hpN hp hpq using fun i ↦ (ih c hco (q i)).mp (hq i)
      refine ⟨_, hN.definable c hcN n φ p hpN, Arithmetic.mem_relativeStage_iff.mpr ⟨c, hco,
        mem_relativeDef_iff_exists.mpr ⟨n, φ, p, hp, rfl⟩⟩, ?_⟩
      rw [hN.setCollapse_definedSubset hcN (ih c hco) φ hpN hp]
      simp_rw [hpq]
    · rintro ⟨x, hxN, hx, rfl⟩
      obtain ⟨c, hcN, hc, n, φ, p, hpN, hp, rfl⟩ := hN.index x hxN ⟨o, hx⟩
      have hco := hc o hx
      rw [hN.setCollapse_definedSubset hcN (ih c hco) φ hpN hp]
      exact Arithmetic.mem_relativeStage_iff.mpr ⟨_, lt_ordinalCollapse_iff.mpr ⟨c, hco, hcN, rfl⟩,
        mem_relativeDef_iff_exists.mpr ⟨n, φ, _, fun i ↦ (ih c hco _).mpr ⟨p i, hpN i, hp i, rfl⟩,
          rfl⟩⟩

/-- The collapse is the identity on hereditarily countable sets, if N contains the elements of its
countable elements. -/
theorem setCollapse_eq_self (hN : ∀ x ∈ N, {z | z ∈ x}.Countable → ∀ z ∈ x, z ∈ N)
    {x : ZFSet.{u}} (hx : IsHereditarilyCountable x) (hxN : x ∈ N) : setCollapse N x = x := by
  induction hx with
  | intro x hx h ih =>
    ext z
    rw [mem_setCollapse]
    constructor
    · rintro ⟨y, hy, hyN, rfl⟩
      rwa [ih y hy hyN]
    · intro hz
      exact ⟨z, hz, hN x hxN hx z hz, ih z hz (hN x hxN hx z hz)⟩

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
