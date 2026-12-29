module

public import Papers.DixmierSpectra260926319v2.Certificate.ConstructibleCondensation
public import Papers.DixmierSpectra260926319v2.Certificate.RelativeConstructibleReal

/-!
# A predicate which lists the reals constructible from it

By recursion on ω₁ we construct a set a, the union of countable pieces a_β, such that a lists all
reals of L[a] without repetition and contains an injection of each countable ordinal into ω. A real
of L[a] belongs, by condensation, to a countable stage of L[a_δ] for some δ < ω₁, where a_δ is the
union of the first δ pieces. These stages contain only countably many reals, and the later pieces
of a list them.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Order
open scoped Ordinal

universe u

/-! ### Unions of countable pieces -/

/-- The union of the first δ pieces. -/
noncomputable def pieceUnion (b : Ordinal.{u} → ZFSet.{u}) (δ : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.iUnion fun β : Set.Iio δ ↦ b β.1

theorem mem_pieceUnion {b : Ordinal.{u} → ZFSet.{u}} {δ : Ordinal.{u}} {z : ZFSet.{u}} :
    z ∈ pieceUnion b δ ↔ ∃ β < δ, z ∈ b β := by
  rw [pieceUnion, ZFSet.mem_iUnion]
  exact ⟨fun ⟨β, h⟩ ↦ ⟨β.1, β.2, h⟩, fun ⟨β, hβ, h⟩ ↦ ⟨⟨β, hβ⟩, h⟩⟩

theorem countable_Iio_of_lt_omega_one {β : Ordinal.{u}} (hβ : β < ω₁) : (Set.Iio β).Countable := by
  rw [← Cardinal.ord_aleph, Cardinal.lt_ord] at hβ
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal,
    ← Cardinal.lift_aleph0.{u + 1, u}, Cardinal.lift_le, ← Order.lt_succ_iff, Cardinal.succ_aleph0]
  exact hβ

theorem lt_omega_one_of_countable_Iio {β : Ordinal.{u}} (hβ : (Set.Iio β).Countable) : β < ω₁ := by
  have h2 := hβ.le_aleph0
  rw [Cardinal.mk_Iio_ordinal, ← Cardinal.lift_aleph0.{u + 1, u}, Cardinal.lift_le] at h2
  rw [← Cardinal.ord_aleph, Cardinal.lt_ord]
  exact h2.trans_lt Cardinal.aleph0_lt_aleph_one

theorem isHereditarilyCountable_toZFSet {β : Ordinal.{u}} (hβ : β < ω₁) :
    IsHereditarilyCountable β.toZFSet := by
  induction β using WellFoundedLT.induction with
  | _ β ih =>
    refine .intro _ (((countable_Iio_of_lt_omega_one hβ).image Ordinal.toZFSet).mono ?_) ?_
    · intro z hz
      obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      exact ⟨γ, hγ, rfl⟩
    · intro z hz
      obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      exact ih γ hγ (hγ.trans hβ)

/-- **Reals in countable stages**: if [a is the union of ω₁ hereditarily countable pieces](hyp:hb),
then [each hereditarily countable element of L[a]](hyp:hx,hxa) [belongs to a countable stage of the
hierarchy of the union of the first δ pieces, for some countable ordinal δ](goal). -/
theorem exists_mem_countable_stage {b : Ordinal.{u} → ZFSet.{u}}
    (hb : ∀ β < ω₁, IsHereditarilyCountable (b β)) {x : ZFSet.{u}}
    (hx : IsHereditarilyCountable x) (hxa : x ∈ relativeConstructibleClass (pieceUnion b ω₁)) :
    ∃ δ < ω₁, ∃ ξ < ω₁, x ∈ relativeStage (pieceUnion b δ) ξ := by
  let R : ZFSet.{u} → Set ZFSet.{u} := fun z ↦
    {w | z.rank < ω₁ ∧ w ∈ b z.rank} ∪ {(sInf {β | z ∈ b β}).toZFSet}
  have hR (z : ZFSet.{u}) : (R z).Countable := by
    refine Set.Countable.union ?_ (Set.countable_singleton _)
    by_cases hz : z.rank < ω₁
    · exact (hb _ hz).countable.mono fun w hw ↦ hw.2
    · exact Set.countable_empty.mono fun w hw ↦ hz hw.1
  obtain ⟨N, hxN, hNc, hN, hsub, hRN⟩ :=
    exists_isCondensing (pieceUnion b ω₁) R hR (Set.countable_singleton x)
  let δ := ordinalCollapse N ω₁
  have hδ {β : Ordinal.{u}} : β < δ ↔ β < ω₁ ∧ β.toZFSet ∈ N := by
    refine lt_ordinalCollapse_iff.trans ⟨?_, fun ⟨h, hβ⟩ ↦ ⟨β, h, hβ, ?_⟩⟩
    · rintro ⟨γ, hγ, hγN, rfl⟩
      rw [ordinalCollapse, setCollapse_eq_self hsub (isHereditarilyCountable_toZFSet hγ) hγN,
        Ordinal.rank_toZFSet]
      exact ⟨hγ, hγN⟩
    · rw [ordinalCollapse, setCollapse_eq_self hsub (isHereditarilyCountable_toZFSet h) hβ,
        Ordinal.rank_toZFSet]
  have hcoll : setCollapse N (pieceUnion b ω₁) = pieceUnion b δ := by
    ext z
    rw [mem_setCollapse, mem_pieceUnion]
    constructor
    · rintro ⟨y, hy, hyN, rfl⟩
      obtain ⟨β, hβ, hyβ⟩ := mem_pieceUnion.mp hy
      have hm : y ∈ b (sInf {β | y ∈ b β}) := csInf_mem (s := {β | y ∈ b β}) ⟨β, hyβ⟩
      have hlt : sInf {β | y ∈ b β} < ω₁ :=
        (csInf_le (OrderBot.bddBelow _) (show β ∈ {β | y ∈ b β} from hyβ)).trans_lt hβ
      rw [setCollapse_eq_self hsub ((hb β hβ).of_mem hyβ) hyN]
      exact ⟨_, hδ.mpr ⟨hlt, hRN y hyN (.inr rfl)⟩, hm⟩
    · rintro ⟨β, hβ, hz⟩
      obtain ⟨hβ1, hβN⟩ := hδ.mp hβ
      have hzN : z ∈ N := hRN _ hβN (.inl ⟨by rwa [Ordinal.rank_toZFSet], by
        rwa [Ordinal.rank_toZFSet]⟩)
      exact ⟨z, mem_pieceUnion.mpr ⟨β, hβ1, hz⟩, hzN,
        setCollapse_eq_self hsub ((hb β hβ1).of_mem hz) hzN⟩
  obtain ⟨o, ho⟩ := hxa
  refine ⟨δ, ordinalCollapse_lt_omega_one hNc _, ordinalCollapse N o,
    ordinalCollapse_lt_omega_one hNc _, ?_⟩
  rw [← hcoll, hN.mem_relativeStage_iff]
  exact ⟨x, hxN rfl, ho, setCollapse_eq_self hsub hx (hxN rfl)⟩

/-- Countable stages are countable. -/
theorem countable_relativeStage (a : ZFSet.{u}) {ξ : Ordinal.{u}} (hξ : ξ < ω₁) :
    {z | z ∈ relativeStage a ξ}.Countable := by
  induction ξ using WellFoundedLT.induction with
  | _ ξ ih =>
    refine Set.Countable.mono (fun z hz ↦ ?_)
      ((countable_Iio_of_lt_omega_one hξ).biUnion fun β hβ ↦
        countable_relativeDef (a := a) (ih β hβ (lt_trans hβ hξ)))
    obtain ⟨β, hβ, hz⟩ := mem_relativeStage_iff.mp hz
    exact Set.mem_biUnion hβ hz

/-! ### Enumeration by recursion -/

/-- **Enumeration by recursion on ω₁**: let [C(β, r) be a countable set of reals for each countable
ordinal β](hyp:hC) [which depends only on the values of r below β](hyp:hloc). [There is an injective
sequence r of reals of length ω₁ which lists every element of each C(β, r)](goal). -/
theorem exists_injective_enumeration (C : Ordinal.{u} → (Ordinal.{u} → Set ℕ) → Set (Set ℕ))
    (hC : ∀ β < ω₁, ∀ r, (C β r).Countable)
    (hloc : ∀ β r r', (∀ γ < β, r γ = r' γ) → C β r = C β r') :
    ∃ r : Ordinal.{u} → Set ℕ, Set.InjOn r (Set.Iio ω₁) ∧ ∀ β < ω₁, C β r ⊆ r '' Set.Iio ω₁ := by
  classical
  -- A listing of each countable set, and a new element for each countable set.
  have henum (s : Set (Set ℕ)) : ∃ f : ℕ → Set ℕ, s.Countable → s ⊆ Set.range f := by
    by_cases hs : s.Countable ∧ s.Nonempty
    · obtain ⟨f, rfl⟩ := hs.1.exists_eq_range hs.2
      exact ⟨f, fun _ ↦ subset_rfl⟩
    · refine ⟨fun _ ↦ ∅, fun h ↦ ?_⟩
      rw [Set.not_nonempty_iff_eq_empty.mp fun h2 ↦ hs ⟨h, h2⟩]
      exact Set.empty_subset _
  choose en hen using henum
  have hfresh (s : Set (Set ℕ)) : ∃ x, s.Countable → x ∉ s := by
    by_cases hs : s.Countable
    · have h1 : s ≠ Set.univ := by
        rintro rfl
        have := Set.countable_univ_iff.mp hs
        obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
        exact Function.cantor_surjective f hf
      obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem s).mp h1
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨∅, fun h ↦ (hs h).elim⟩
  choose fr hfr using hfresh
  let ext (i : Ordinal.{u}) (p : ∀ j < i, Set ℕ) : Ordinal.{u} → Set ℕ := fun j ↦
    if h : j < i then p j h else ∅
  let cand (i : Ordinal.{u}) (r : Ordinal.{u} → Set ℕ) : Set ℕ :=
    en (C (i / ω) r) (i % ω).card.toNat
  let step (i : Ordinal.{u}) (p : ∀ j < i, Set ℕ) : Set ℕ :=
    if cand i (ext i p) ∈ (ext i p) '' Set.Iio i then fr ((ext i p) '' Set.Iio i)
    else cand i (ext i p)
  let r : Ordinal.{u} → Set ℕ := WellFoundedLT.fix step
  have hr (i : Ordinal.{u}) : r i = if cand i r ∈ r '' Set.Iio i then fr (r '' Set.Iio i)
      else cand i r := by
    have h1 : r i = step i fun j _ ↦ r j := WellFoundedLT.fix_eq step i
    have h2 (j) (hj : j < i) : ext i (fun j _ ↦ r j) j = r j := dif_pos hj
    have h3 : (ext i fun j _ ↦ r j) '' Set.Iio i = r '' Set.Iio i := Set.image_congr h2
    have h4 : cand i (ext i fun j _ ↦ r j) = cand i r := by
      simp only [cand]
      rw [hloc (i / ω) _ r fun γ hγ ↦ h2 γ (hγ.trans_le ?_)]
      exact Ordinal.div_le_of_le_mul (Ordinal.le_mul_right i Ordinal.omega0_pos)
    rw [h1]
    simp only [step]
    rw [h3, h4]
  have hnew {i : Ordinal.{u}} (hi : i < ω₁) : r i ∉ r '' Set.Iio i := by
    rw [hr]
    split_ifs with h
    · exact hfr _ ((countable_Iio_of_lt_omega_one hi).image r)
    · exact h
  refine ⟨r, fun i hi j hj hij ↦ ?_, fun β hβ x hx ↦ ?_⟩
  · rcases lt_trichotomy i j with h | h | h
    · exact (hnew hj ⟨i, h, hij⟩).elim
    · exact h
    · exact (hnew hi ⟨j, h, hij.symm⟩).elim
  · obtain ⟨n, hn⟩ := hen _ (hC β hβ r) hx
    let i : Ordinal.{u} := ω * β + n
    have hi : i < ω₁ := by
      have h1 : ω * β < ω₁ := by
        rw [← Cardinal.ord_aleph, Cardinal.lt_ord] at hβ ⊢
        rw [Ordinal.card_mul, Ordinal.card_omega0]
        exact Cardinal.mul_lt_of_lt (Cardinal.aleph0_le_aleph 1) Cardinal.aleph0_lt_aleph_one hβ
      rw [← Cardinal.ord_aleph, Cardinal.lt_ord] at h1 ⊢
      rw [Ordinal.card_add, Ordinal.card_nat]
      exact Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1) h1
        ((Cardinal.natCast_lt_aleph0).trans Cardinal.aleph0_lt_aleph_one)
    have hdiv : i / ω = β := by
      simp only [i]
      rw [Ordinal.mul_add_div _ Ordinal.omega0_ne_zero,
        Ordinal.div_eq_zero_of_lt (Ordinal.natCast_lt_omega0 n), add_zero]
    have hmod : (i % ω).card.toNat = n := by
      simp only [i]
      rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (Ordinal.natCast_lt_omega0 n),
        Ordinal.card_nat, Cardinal.toNat_natCast]
    have hcand : cand i r = x := by
      simp only [cand]
      rw [hdiv, hmod, hn]
    by_cases h : cand i r ∈ r '' Set.Iio i
    · rw [hcand] at h
      obtain ⟨j, hj, hjx⟩ := h
      exact ⟨j, lt_trans hj hi, hjx⟩
    · exact ⟨i, hi, by rw [hr, if_neg h, hcand]⟩

/-! ### The predicate -/

/-- A set of natural numbers as a set in the cumulative hierarchy. -/
noncomputable def natSet (s : Set ℕ) : ZFSet.{u} := ZFSet.range fun n : s ↦ setNumeral.{u} n.1

theorem setNumeral_mem_natSet {s : Set ℕ} {n : ℕ} : setNumeral.{u} n ∈ natSet s ↔ n ∈ s := by
  rw [natSet, ZFSet.mem_range]
  exact ⟨fun ⟨m, h⟩ ↦ setNumeral_injective h ▸ m.2, fun h ↦ ⟨⟨n, h⟩, rfl⟩⟩

theorem mem_natSet {s : Set ℕ} {z : ZFSet.{u}} : z ∈ natSet s ↔ ∃ n ∈ s, setNumeral n = z := by
  rw [natSet, ZFSet.mem_range]
  exact ⟨fun ⟨m, h⟩ ↦ ⟨m.1, m.2, h⟩, fun ⟨n, hn, h⟩ ↦ ⟨⟨n, hn⟩, h⟩⟩

theorem natSet_injective : Function.Injective natSet.{u} := fun s t h ↦ Set.ext fun n ↦ by
  rw [← setNumeral_mem_natSet.{u}, h, setNumeral_mem_natSet]

theorem isHereditarilyCountable_setNumeral (n : ℕ) :
    IsHereditarilyCountable (setNumeral.{u} n) := by
  induction n with
  | zero => exact .intro _ (by simp) (by simp)
  | succ n ih =>
    refine .intro _ ?_ fun y hy ↦ ?_
    · refine ((Set.countable_singleton (setNumeral n)).union ih.countable).mono fun y hy ↦ ?_
      rw [Set.mem_ofPred_eq, setNumeral_succ, ZFSet.mem_insert_iff] at hy
      exact hy
    · rw [setNumeral_succ, ZFSet.mem_insert_iff] at hy
      obtain rfl | hy := hy
      · exact ih
      · exact ih.of_mem hy

theorem isHereditarilyCountable_natSet (s : Set ℕ) : IsHereditarilyCountable (natSet.{u} s) := by
  refine .intro _ ((Set.countable_range fun n : ℕ ↦ setNumeral.{u} n).mono fun z hz ↦ ?_)
    fun z hz ↦ ?_
  · obtain ⟨n, -, h⟩ := mem_natSet.mp hz
    exact ⟨n, h⟩
  · obtain ⟨n, -, rfl⟩ := mem_natSet.mp hz
    exact isHereditarilyCountable_setNumeral n

theorem IsHereditarilyCountable.unorderedPair {x y : ZFSet.{u}} (hx : IsHereditarilyCountable x)
    (hy : IsHereditarilyCountable y) : IsHereditarilyCountable {x, y} := by
  refine .intro _ (((Set.countable_singleton y).insert x).mono fun z hz ↦ ?_) fun z hz ↦ ?_
  · exact ZFSet.mem_pair.mp hz
  · obtain rfl | rfl := ZFSet.mem_pair.mp hz
    · exact hx
    · exact hy

theorem IsHereditarilyCountable.pair {x y : ZFSet.{u}} (hx : IsHereditarilyCountable x)
    (hy : IsHereditarilyCountable y) : IsHereditarilyCountable (ZFSet.pair x y) := by
  have h1 : ({x} : ZFSet.{u}) = {x, x} := by ext z; simp
  rw [ZFSet.pair, h1]
  exact (hx.unorderedPair hx).unorderedPair (hx.unorderedPair hy)

/-- The piece β of the predicate consists of the triples (β, γ, g β γ) for γ < β and of the triples
(β, β, n) for n ∈ r β. -/
noncomputable def realPiece (g : Ordinal.{u} → Ordinal.{u} → ℕ) (r : Ordinal.{u} → Set ℕ)
    (β : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.range (fun γ : Set.Iio β ↦
    ZFSet.pair β.toZFSet (ZFSet.pair γ.1.toZFSet (setNumeral.{u} (g β γ.1)))) ∪
  ZFSet.range (fun n : r β ↦ ZFSet.pair β.toZFSet (ZFSet.pair β.toZFSet (setNumeral.{u} n.1)))

variable {g : Ordinal.{u} → Ordinal.{u} → ℕ} {r : Ordinal.{u} → Set ℕ}

theorem mem_realPiece {β : Ordinal.{u}} {z : ZFSet.{u}} : z ∈ realPiece g r β ↔
    (∃ γ < β, ZFSet.pair β.toZFSet (ZFSet.pair γ.toZFSet (setNumeral.{u} (g β γ))) = z) ∨
      ∃ n ∈ r β, ZFSet.pair β.toZFSet (ZFSet.pair β.toZFSet (setNumeral.{u} n)) = z := by
  rw [realPiece, ZFSet.mem_union, ZFSet.mem_range, ZFSet.mem_range]
  exact or_congr ⟨fun ⟨γ, h⟩ ↦ ⟨γ.1, γ.2, h⟩, fun ⟨γ, hγ, h⟩ ↦ ⟨⟨γ, hγ⟩, h⟩⟩
    ⟨fun ⟨n, h⟩ ↦ ⟨n.1, n.2, h⟩, fun ⟨n, hn, h⟩ ↦ ⟨⟨n, hn⟩, h⟩⟩

theorem isHereditarilyCountable_realPiece {β : Ordinal.{u}} (hβ : β < ω₁) :
    IsHereditarilyCountable (realPiece g r β) := by
  have h1 := countable_Iio_of_lt_omega_one hβ
  refine .intro _ (((h1.image fun γ ↦
    ZFSet.pair β.toZFSet (ZFSet.pair γ.toZFSet (setNumeral.{u} (g β γ)))).union
      (Set.countable_range fun n : ℕ ↦
        ZFSet.pair β.toZFSet (ZFSet.pair β.toZFSet (setNumeral.{u} n)))).mono fun z hz ↦ ?_)
    fun z hz ↦ ?_
  · obtain ⟨γ, hγ, h⟩ | ⟨n, -, h⟩ := mem_realPiece.mp hz
    · exact .inl ⟨γ, hγ, h⟩
    · exact .inr ⟨n, h⟩
  · have hβc := isHereditarilyCountable_toZFSet hβ
    obtain ⟨γ, hγ, rfl⟩ | ⟨n, -, rfl⟩ := mem_realPiece.mp hz
    · exact hβc.pair ((isHereditarilyCountable_toZFSet (hγ.trans hβ)).pair
        (isHereditarilyCountable_setNumeral _))
    · exact hβc.pair (hβc.pair (isHereditarilyCountable_setNumeral _))

/-- The entries of the predicate below the diagonal are the graph of g. -/
theorem triple_mem_pieceUnion_iff_of_lt {β γ : Ordinal.{u}} (hβ : β < ω₁) (hγ : γ < β)
    {z : ZFSet.{u}} :
    ZFSet.pair β.toZFSet (ZFSet.pair γ.toZFSet z) ∈ pieceUnion (realPiece g r) ω₁ ↔
      z = setNumeral (g β γ) := by
  rw [mem_pieceUnion]
  constructor
  · rintro ⟨β', -, h⟩
    obtain ⟨γ', -, h⟩ | ⟨n, -, h⟩ := mem_realPiece.mp h
    · obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp h
      obtain ⟨h2, h3⟩ := ZFSet.pair_inj.mp h2
      rw [← h3, Ordinal.toZFSet_injective h1, Ordinal.toZFSet_injective h2]
    · obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp h
      obtain ⟨h2, h3⟩ := ZFSet.pair_inj.mp h2
      have h4 := (Ordinal.toZFSet_injective h1).symm.trans (Ordinal.toZFSet_injective h2)
      exact (hγ.ne' h4).elim
  · rintro rfl
    exact ⟨β, hβ, mem_realPiece.mpr (.inl ⟨γ, hγ, rfl⟩)⟩

/-- The entries of the predicate on the diagonal are the elements of the reals. -/
theorem triple_mem_pieceUnion_iff_diagonal {β : Ordinal.{u}} (hβ : β < ω₁) {z : ZFSet.{u}} :
    ZFSet.pair β.toZFSet (ZFSet.pair β.toZFSet z) ∈ pieceUnion (realPiece g r) ω₁ ↔
      z ∈ natSet (r β) := by
  rw [mem_pieceUnion, mem_natSet]
  constructor
  · rintro ⟨β', -, h⟩
    obtain ⟨γ', hγ', h⟩ | ⟨n, hn, h⟩ := mem_realPiece.mp h
    · obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp h
      obtain ⟨h2, h3⟩ := ZFSet.pair_inj.mp h2
      have h4 := (Ordinal.toZFSet_injective h1).trans (Ordinal.toZFSet_injective h2).symm
      exact (hγ'.ne' h4).elim
    · obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp h
      obtain ⟨h2, h3⟩ := ZFSet.pair_inj.mp h2
      rw [Ordinal.toZFSet_injective h1] at hn
      exact ⟨n, hn, h3⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨β, hβ, mem_realPiece.mpr (.inr ⟨n, hn, rfl⟩)⟩

/-- **A predicate which lists its own reals**: [there are injections g(β, ·) of the countable
ordinals β into ω and an injective sequence r of reals of length ω₁, such that every real
constructible from the predicate given by g and r is a term of the sequence r](goal). -/
theorem exists_real_enumeration : ∃ (g : Ordinal.{u} → Ordinal.{u} → ℕ) (r : Ordinal.{u} → Set ℕ),
    (∀ β < ω₁, Set.InjOn (g β) (Set.Iio β)) ∧ Set.InjOn r (Set.Iio ω₁) ∧
      ∀ s, natSet s ∈ relativeConstructibleClass (pieceUnion (realPiece g r) ω₁) →
        ∃ β < ω₁, r β = s := by
  have hg (β : Ordinal.{u}) : ∃ f : Ordinal.{u} → ℕ, β < ω₁ → Set.InjOn f (Set.Iio β) := by
    by_cases hβ : β < ω₁
    · obtain ⟨f, hf⟩ := Set.countable_iff_exists_injOn.mp (countable_Iio_of_lt_omega_one hβ)
      exact ⟨f, fun _ ↦ hf⟩
    · exact ⟨fun _ ↦ 0, fun h ↦ (hβ h).elim⟩
  choose g hg using hg
  let C : Ordinal.{u} → (Ordinal.{u} → Set ℕ) → Set (Set ℕ) := fun β r ↦
    {s | ∃ δ ≤ β, ∃ ξ ≤ β, natSet s ∈ relativeStage (pieceUnion (realPiece g r) δ) ξ}
  have hC (β) (hβ : β < ω₁) (r) : (C β r).Countable := by
    have h1 : (Set.Iic β).Countable := by
      rw [← Set.Iio_union_right]
      exact (countable_Iio_of_lt_omega_one hβ).union (Set.countable_singleton β)
    refine Set.Countable.mono (s₂ := ⋃ δ ∈ Set.Iic β, ⋃ ξ ∈ Set.Iic β,
      natSet ⁻¹' {z | z ∈ relativeStage (pieceUnion (realPiece g r) δ) ξ}) ?_ ?_
    · rintro s ⟨δ, hδ, ξ, hξ, h⟩
      exact Set.mem_biUnion hδ (Set.mem_biUnion hξ h)
    · exact h1.biUnion fun δ _ ↦ h1.biUnion fun ξ hξ ↦
        (countable_relativeStage _ (lt_of_le_of_lt hξ hβ)).preimage natSet_injective
  have hloc (β) (r r' : Ordinal.{u} → Set ℕ) (h : ∀ γ < β, r γ = r' γ) : C β r = C β r' := by
    have h1 (δ) (hδ : δ ≤ β) : pieceUnion (realPiece g r) δ = pieceUnion (realPiece g r') δ := by
      ext z
      rw [mem_pieceUnion, mem_pieceUnion]
      refine exists_congr fun γ ↦ and_congr_right fun hγ ↦ ?_
      rw [mem_realPiece, mem_realPiece, h γ (hγ.trans_le hδ)]
    ext s
    refine exists_congr fun δ ↦ and_congr_right fun hδ ↦ ?_
    rw [h1 δ hδ]
  obtain ⟨r, hr, hCr⟩ := exists_injective_enumeration C hC hloc
  refine ⟨g, r, hg, hr, fun s hs ↦ ?_⟩
  obtain ⟨δ, hδ, ξ, hξ, h⟩ := exists_mem_countable_stage
    (fun β hβ ↦ isHereditarilyCountable_realPiece hβ) (isHereditarilyCountable_natSet s) hs
  exact hCr (max δ ξ) (max_lt hδ hξ) ⟨δ, le_max_left _ _, ξ, le_max_right _ _, h⟩

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
