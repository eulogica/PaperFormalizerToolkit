module

public import Papers.DixmierSpectra260926319v2.Certificate.ConstructibleRealEnumeration
public import Papers.DixmierSpectra260926319v2.Certificate.InternalCHConsistency

/-!
# A model of ZFC and the continuum hypothesis

Let a be the predicate of `ConstructibleRealEnumeration`. It contains an injection of each countable
ordinal into ω, so the ordinal ω₁ is the first uncountable ordinal of the class L[a]. The predicate
also lists the reals of L[a] without repetition in a sequence of length ω₁. So L[a] satisfies the
continuum hypothesis.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Papers.DixmierSpectra260926319v2.ModelTheory ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.MembershipDefinability
open scoped Ordinal

universe u

section Class

variable {a : ZFSet.{u}}

/-- A set of constructible sets which is definable over L[a] belongs to L[a]. -/
theorem mem_relativeConstructibleClass_of_definable {s : ZFSet.{u}}
    (hs : ∀ z ∈ s, z ∈ relativeConstructibleClass a) {p : (constructibleModel a).Carrier → Prop}
    (hp : Definable₁ (constructibleModel a) p) (h : ∀ z, p z ↔ z.1 ∈ s) :
    s ∈ relativeConstructibleClass a := by
  obtain ⟨o, ho⟩ := exists_subset_relativeStage hs
  obtain ⟨b, hb⟩ := relativeConstructible_separation hp (constructibleStage a o)
  have h1 : b.1 = s := by
    ext z
    constructor
    · intro hz
      let z' : (constructibleModel a).Carrier :=
        ⟨z, relativeConstructibleClass_isTransitive a b.2 hz⟩
      exact (h z').mp ((hb z').mp hz).2
    · intro hz
      exact (hb ⟨z, hs z hz⟩).mpr ⟨ho hz, (h ⟨z, hs z hz⟩).mpr hz⟩
  exact h1 ▸ b.2

theorem pair_mem_relativeConstructibleClass {x y : ZFSet.{u}}
    (hx : x ∈ relativeConstructibleClass a) (hy : y ∈ relativeConstructibleClass a) :
    ZFSet.pair x y ∈ relativeConstructibleClass a :=
  pair_mem_transitiveZFC (relativeConstructibleClass_isTransitive a)
    (jech_theorem_13_22_i_relative_inner_model a).1 hx hy

theorem setNumeral_mem_relativeConstructibleClass (n : ℕ) :
    setNumeral.{u} n ∈ relativeConstructibleClass a :=
  relativeConstructibleClass_isTransitive a (omega_mem_relativeConstructibleClass a)
    ((mem_setOmega_iff _).mpr ⟨n, rfl⟩)

theorem constructible_isKuratowskiPair_iff (x y z : (constructibleModel a).Carrier) :
    (constructibleModel a).IsKuratowskiPair x y z ↔ z.1 = ZFSet.pair x.1 y.1 :=
  model_kuratowskiPair_iff (relativeConstructibleClass_isTransitive a) x y z

/-- The values of a graph in L[a]. -/
theorem constructible_functionValue_iff (graph x y : (constructibleModel a).Carrier) :
    InternalFunctionValue (constructibleModel a) graph x y ↔ ZFSet.pair x.1 y.1 ∈ graph.1 := by
  constructor
  · rintro ⟨p, hp, h⟩
    rw [← (constructible_isKuratowskiPair_iff x y p).mp h]
    exact hp
  · intro h
    exact ⟨⟨_, pair_mem_relativeConstructibleClass x.2 y.2⟩, h,
      (constructible_isKuratowskiPair_iff _ _ _).mpr rfl⟩

/-- A graph in L[a] which is the graph of an injection. -/
theorem isInternalInjection_of_graph {P B G : (constructibleModel a).Carrier}
    (hG : ∀ z ∈ G.1, ∃ x ∈ P.1, ∃ y ∈ B.1, z = ZFSet.pair x y)
    (htotal : ∀ x ∈ P.1, ∃ y, ZFSet.pair x y ∈ G.1)
    (hunique : ∀ x y z, ZFSet.pair x y ∈ G.1 → ZFSet.pair x z ∈ G.1 → y = z)
    (hinj : ∀ x x' y, ZFSet.pair x y ∈ G.1 → ZFSet.pair x' y ∈ G.1 → x = x') :
    IsInternalInjection (constructibleModel a) P B G := by
  have htrans := relativeConstructibleClass_isTransitive a
  have hB {x y : ZFSet.{u}} (h : ZFSet.pair x y ∈ G.1) : y ∈ B.1 := by
    obtain ⟨x', -, y', hy', h1⟩ := hG _ h
    rwa [(ZFSet.pair_inj.mp h1).2]
  refine ⟨⟨fun z hz ↦ ?_, fun x hx ↦ ?_, fun x y z e f he hf hxy hxz ↦ ?_⟩, fun x y h ↦ ?_,
    fun x x' y h h' ↦ ?_⟩
  · obtain ⟨x, hx, y, hy, h⟩ := hG z.1 hz
    exact ⟨⟨x, htrans P.2 hx⟩, ⟨y, htrans B.2 hy⟩, hx,
      (constructible_isKuratowskiPair_iff _ _ _).mpr h⟩
  · obtain ⟨y, hy⟩ := htotal x.1 hx
    have hyL := htrans B.2 (hB hy)
    exact ⟨⟨y, hyL⟩, ⟨_, pair_mem_relativeConstructibleClass x.2 hyL⟩, hy,
      (constructible_isKuratowskiPair_iff _ _ _).mpr rfl⟩
  · refine Subtype.ext (hunique x.1 y.1 z.1 ?_ ?_)
    · rw [← (constructible_isKuratowskiPair_iff x y e).mp hxy]
      exact he
    · rw [← (constructible_isKuratowskiPair_iff x z f).mp hxz]
      exact hf
  · exact hB ((constructible_functionValue_iff G x y).mp h)
  · exact Subtype.ext (hinj _ _ _ ((constructible_functionValue_iff G x y).mp h)
      ((constructible_functionValue_iff G x' y).mp h'))

/-- The set ω is the least inductive set of L[a]. -/
theorem isInternalOmega_constructible :
    IsInternalOmega (constructibleModel a)
      ⟨ZFSet.omega, omega_mem_relativeConstructibleClass a⟩ := by
  let num (n : ℕ) : (constructibleModel a).Carrier :=
    ⟨setNumeral n, setNumeral_mem_relativeConstructibleClass n⟩
  have hzero : (constructibleModel a).IsEmptySet (num 0) := fun x hx ↦ ZFSet.notMem_empty x.1 hx
  have hsucc (n : ℕ) : (constructibleModel a).IsSuccessor (num n) (num (n + 1)) := fun y ↦ by
    change y.1 ∈ setNumeral (n + 1) ↔ y.1 ∈ setNumeral n ∨ y = num n
    rw [setNumeral_succ, ZFSet.mem_insert_iff, or_comm]
    exact or_congr_right ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  have hext := (relativeConstructibleClass_satisfiesZFC a).extensionality
  refine ⟨⟨⟨num 0, hzero, (mem_setOmega_iff _).mpr ⟨0, rfl⟩⟩, fun x hx ↦ ?_⟩, fun b hb x hx ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (mem_setOmega_iff x.1).mp hx
    obtain rfl : num n = x := Subtype.ext hn
    exact ⟨num (n + 1), hsucc n, (mem_setOmega_iff _).mpr ⟨n + 1, rfl⟩⟩
  · obtain ⟨n, hn⟩ := (mem_setOmega_iff x.1).mp hx
    obtain rfl : num n = x := Subtype.ext hn
    induction n with
    | zero =>
      obtain ⟨e, he, heb⟩ := hb.1
      rwa [hext (num 0) e fun z ↦ iff_of_false (hzero z) (he z)]
    | succ n ih =>
      obtain ⟨s, hs, hsb⟩ := hb.2 (num n) (ih ((mem_setOmega_iff _).mpr ⟨n, rfl⟩) rfl)
      rwa [hext (num (n + 1)) s fun z ↦ (hsucc n z).trans (hs z).symm]

/-- Von Neumann ordinals are ordinals in L[a]. -/
theorem isMembershipOrdinal_constructibleOrdinal (o : Ordinal.{u}) :
    IsMembershipOrdinal (constructibleModel a) (constructibleOrdinal a o) := by
  refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy z hz ↦ ?_, fun x hx y hy ↦ ?_⟩
  · exact (ZFSet.isOrdinal_toZFSet o).isTransitive.mem_trans hy hx
  · obtain ⟨b, -, rfl⟩ := mem_constructibleOrdinal_iff.mp hx
    exact (ZFSet.isOrdinal_toZFSet b).isTransitive.mem_trans hz hy
  · obtain ⟨b, -, rfl⟩ := mem_constructibleOrdinal_iff.mp hx
    obtain ⟨c, -, rfl⟩ := mem_constructibleOrdinal_iff.mp hy
    rw [constructibleOrdinal_mem_iff, constructibleOrdinal_mem_iff]
    rcases lt_trichotomy b c with h | rfl | h
    · exact .inr (.inl h)
    · exact .inl rfl
    · exact .inr (.inr h)

/-- The ordinal ω₁ has no injection into ω in L[a]. -/
theorem not_exists_injection_omega_one :
    ¬ ∃ f, IsInternalInjection (constructibleModel a) (constructibleOrdinal a ω₁)
      ⟨ZFSet.omega, omega_mem_relativeConstructibleClass a⟩ f := by
  rintro ⟨f, ⟨-, htotal, -⟩, hrange, hinj⟩
  have h1 (β : Set.Iio (ω₁ : Ordinal.{u})) : ∃ n : ℕ,
      InternalFunctionValue (constructibleModel a) f (constructibleOrdinal a β.1)
        ⟨setNumeral n, setNumeral_mem_relativeConstructibleClass n⟩ := by
    obtain ⟨y, e, he, hy⟩ := htotal (constructibleOrdinal a β.1)
      (constructibleOrdinal_mem_iff.mpr β.2)
    obtain ⟨n, hn⟩ := (mem_setOmega_iff y.1).mp (hrange _ y ⟨e, he, hy⟩)
    obtain rfl : ⟨setNumeral n, setNumeral_mem_relativeConstructibleClass n⟩ = y :=
      Subtype.ext hn
    exact ⟨n, e, he, hy⟩
  choose k hk using h1
  have hkinj : Function.Injective k := fun β γ h ↦ by
    have h2 := hk β
    rw [h] at h2
    exact Subtype.ext (Ordinal.toZFSet_injective
      (congrArg Subtype.val (hinj _ _ _ h2 (hk γ))))
  exact (lt_omega_one_of_countable_Iio hkinj.countable).false

/-- The triple (x, y, z) belongs to the predicate. -/
def IsOracleTriple (x y z : (constructibleModel a).Carrier) : Prop :=
  ∃ t e, (constructibleModel a).IsKuratowskiPair y z t ∧
    (constructibleModel a).IsKuratowskiPair x t e ∧
      (constructibleModel a).mem e (constructibleOracle a)

theorem isOracleTriple_iff (x y z : (constructibleModel a).Carrier) :
    IsOracleTriple x y z ↔ ZFSet.pair x.1 (ZFSet.pair y.1 z.1) ∈ a := by
  have hA (z : (constructibleModel a).Carrier) :
      (constructibleModel a).mem z (constructibleOracle a) ↔ z.1 ∈ a :=
    Iff.trans (ZFSet.mem_sep (x := a) (y := z.1)) ⟨And.left, fun h ↦ ⟨h, z.2⟩⟩
  constructor
  · rintro ⟨t, e, ht, he, h⟩
    rwa [hA, (constructible_isKuratowskiPair_iff _ _ _).mp he,
      (constructible_isKuratowskiPair_iff _ _ _).mp ht] at h
  · intro h
    have h1 := pair_mem_relativeConstructibleClass y.2 z.2
    exact ⟨⟨_, h1⟩, ⟨_, pair_mem_relativeConstructibleClass x.2 h1⟩,
      (constructible_isKuratowskiPair_iff _ _ _).mpr rfl,
      (constructible_isKuratowskiPair_iff _ _ _).mpr rfl, (hA _).mpr h⟩

theorem constructibleOrdinal_val (β : Ordinal.{u}) : (constructibleOrdinal a β).1 = β.toZFSet :=
  rfl

theorem isOracleTriple_ordinal_iff (β γ : Ordinal.{u}) (z : (constructibleModel a).Carrier) :
    IsOracleTriple (constructibleOrdinal a β) (constructibleOrdinal a γ) z ↔
      ZFSet.pair β.toZFSet (ZFSet.pair γ.toZFSet z.1) ∈ a := by
  rw [isOracleTriple_iff, constructibleOrdinal_val, constructibleOrdinal_val]

theorem definable_isOracleTriple : Definable₃ (constructibleModel a) IsOracleTriple := by
  unfold IsOracleTriple
  membership_definable

/-- If the predicate contains the graph of an injection of β into ω, then β is countable in
L[a]. -/
theorem exists_injection_of_oracle {β : Ordinal.{u}} {g : Ordinal.{u} → ℕ}
    (hg : Set.InjOn g (Set.Iio β))
    (h : ∀ γ < β, ∀ z, ZFSet.pair β.toZFSet (ZFSet.pair γ.toZFSet z) ∈ a ↔ z = setNumeral (g γ)) :
    ∃ f, IsInternalInjection (constructibleModel a) (constructibleOrdinal a β)
      ⟨ZFSet.omega, omega_mem_relativeConstructibleClass a⟩ f := by
  let G : ZFSet.{u} := ZFSet.range fun γ : Set.Iio β ↦
    ZFSet.pair γ.1.toZFSet (setNumeral.{u} (g γ.1))
  have hG (z : ZFSet.{u}) : z ∈ G ↔
      ∃ γ < β, ZFSet.pair γ.toZFSet (setNumeral.{u} (g γ)) = z := by
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨γ, h⟩ ↦ ⟨γ.1, γ.2, h⟩, fun ⟨γ, hγ, h⟩ ↦ ⟨⟨γ, hγ⟩, h⟩⟩
  have hdef : Definable₁ (constructibleModel a) fun z ↦
      ∃ x y, (constructibleModel a).mem x (constructibleOrdinal a β) ∧
        (constructibleModel a).IsKuratowskiPair x y z ∧
          IsOracleTriple (constructibleOrdinal a β) x y := by
    have h1 := definable_isOracleTriple (a := a)
    membership_definable
  have hGL : G ∈ relativeConstructibleClass a := by
    refine mem_relativeConstructibleClass_of_definable (fun z hz ↦ ?_) hdef fun z ↦ ?_
    · obtain ⟨γ, -, rfl⟩ := (hG z).mp hz
      exact pair_mem_relativeConstructibleClass (constructibleOrdinal a γ).2
        (setNumeral_mem_relativeConstructibleClass _)
    · rw [hG]
      constructor
      · rintro ⟨x, y, hx, hz, h2⟩
        obtain ⟨γ, hγ, rfl⟩ := mem_constructibleOrdinal_iff.mp hx
        have h1 := (h γ hγ _).mp ((isOracleTriple_ordinal_iff β γ y).mp h2)
        have h3 : z.1 = ZFSet.pair γ.toZFSet y.1 := by
          rw [(constructible_isKuratowskiPair_iff _ _ _).mp hz, constructibleOrdinal_val]
        exact ⟨γ, hγ, (h3.trans (congrArg (ZFSet.pair γ.toZFSet) h1)).symm⟩
      · rintro ⟨γ, hγ, h2⟩
        refine ⟨constructibleOrdinal a γ,
          ⟨setNumeral (g γ), setNumeral_mem_relativeConstructibleClass _⟩,
          constructibleOrdinal_mem_iff.mpr hγ,
          (constructible_isKuratowskiPair_iff _ _ _).mpr h2.symm,
          (isOracleTriple_ordinal_iff β γ _).mpr ((h γ hγ _).mpr rfl)⟩
  refine ⟨⟨G, hGL⟩, isInternalInjection_of_graph (fun z hz ↦ ?_) (fun x hx ↦ ?_)
    (fun x y z hy hz ↦ ?_) fun x x' y hx hx' ↦ ?_⟩
  · obtain ⟨γ, hγ, rfl⟩ := (hG z).mp hz
    exact ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ, _, (mem_setOmega_iff _).mpr ⟨_, rfl⟩, rfl⟩
  · obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact ⟨_, (hG _).mpr ⟨γ, hγ, rfl⟩⟩
  · obtain ⟨γ, -, h1⟩ := (hG _).mp hy
    obtain ⟨γ', -, h2⟩ := (hG _).mp hz
    obtain ⟨e1, rfl⟩ := ZFSet.pair_inj.mp h1
    obtain ⟨e2, rfl⟩ := ZFSet.pair_inj.mp h2
    rw [Ordinal.toZFSet_injective (e1.trans e2.symm)]
  · obtain ⟨γ, hγ, h1⟩ := (hG _).mp hx
    obtain ⟨γ', hγ', h2⟩ := (hG _).mp hx'
    obtain ⟨rfl, e1⟩ := ZFSet.pair_inj.mp h1
    obtain ⟨rfl, e2⟩ := ZFSet.pair_inj.mp h2
    rw [hg hγ hγ' (setNumeral_injective (e1.trans e2.symm))]

/-- A real which is a section of the predicate belongs to L[a]. -/
theorem natSet_mem_of_oracle {β : Ordinal.{u}} {s : Set ℕ}
    (h : ∀ z, ZFSet.pair β.toZFSet (ZFSet.pair β.toZFSet z) ∈ a ↔ z ∈ natSet s) :
    natSet s ∈ relativeConstructibleClass a := by
  have hdef : Definable₁ (constructibleModel a) fun z ↦
      IsOracleTriple (constructibleOrdinal a β) (constructibleOrdinal a β) z := by
    have h1 := definable_isOracleTriple (a := a)
    membership_definable
  refine mem_relativeConstructibleClass_of_definable (fun z hz ↦ ?_) hdef fun z ↦ ?_
  · obtain ⟨n, -, rfl⟩ := mem_natSet.mp hz
    exact setNumeral_mem_relativeConstructibleClass n
  · exact (isOracleTriple_ordinal_iff β β z).trans (h z.1)

variable {r : Ordinal.{u} → Set ℕ}

/-- If the predicate lists the reals of L[a], then the power set of ω in L[a] consists of the terms
of the list. -/
theorem mem_powerSet_omega_iff
    (hr : ∀ β < ω₁, ∀ z, ZFSet.pair β.toZFSet (ZFSet.pair β.toZFSet z) ∈ a ↔ z ∈ natSet (r β))
    (hrs : ∀ s, natSet s ∈ relativeConstructibleClass a → ∃ β < ω₁, r β = s)
    {P : (constructibleModel a).Carrier}
    (hP : (constructibleModel a).IsPowerSet
      ⟨ZFSet.omega, omega_mem_relativeConstructibleClass a⟩ P) (x : ZFSet.{u}) :
    x ∈ P.1 ↔ ∃ β < ω₁, natSet (r β) = x := by
  have htrans := relativeConstructibleClass_isTransitive a
  constructor
  · intro hx
    have hxL := htrans P.2 hx
    have h1 := (hP ⟨x, hxL⟩).mp hx
    have h2 : natSet {n | setNumeral.{u} n ∈ x} = x := by
      ext z
      rw [mem_natSet]
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact hn
      · intro hz
        obtain ⟨n, rfl⟩ := (mem_setOmega_iff z).mp (h1 ⟨z, htrans hxL hz⟩ hz)
        exact ⟨n, hz, rfl⟩
    obtain ⟨β, hβ, h3⟩ := hrs _ (h2.symm ▸ hxL)
    exact ⟨β, hβ, h3 ▸ h2⟩
  · rintro ⟨β, hβ, rfl⟩
    refine (hP ⟨_, natSet_mem_of_oracle (hr β hβ)⟩).mpr fun y hy ↦ ?_
    obtain ⟨n, -, h⟩ := mem_natSet.mp hy
    exact (mem_setOmega_iff y.1).mpr ⟨n, h⟩

/-- The graph of the correspondence between the reals of the list and their indices is in L[a]. -/
theorem exists_realGraph
    (hr : ∀ β < ω₁, ∀ z, ZFSet.pair β.toZFSet (ZFSet.pair β.toZFSet z) ∈ a ↔ z ∈ natSet (r β)) :
    ∃ G : (constructibleModel a).Carrier, ∀ z, z ∈ G.1 ↔
      ∃ β < ω₁, ZFSet.pair (natSet (r β)) β.toZFSet = z := by
  have htrans := relativeConstructibleClass_isTransitive a
  let G : ZFSet.{u} := ZFSet.range fun β : Set.Iio (ω₁ : Ordinal.{u}) ↦
    ZFSet.pair (natSet (r β.1)) β.1.toZFSet
  have hG (z : ZFSet.{u}) : z ∈ G ↔ ∃ β < ω₁, ZFSet.pair (natSet (r β)) β.toZFSet = z := by
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨γ, h⟩ ↦ ⟨γ.1, γ.2, h⟩, fun ⟨γ, hγ, h⟩ ↦ ⟨⟨γ, hγ⟩, h⟩⟩
  have hreal {β : Ordinal.{u}} (hβ : β < ω₁) := natSet_mem_of_oracle (hr β hβ)
  have hdef : Definable₁ (constructibleModel a) fun z ↦
      ∃ x y, (constructibleModel a).mem y (constructibleOrdinal a ω₁) ∧
        (constructibleModel a).IsKuratowskiPair x y z ∧
          ∀ w, (constructibleModel a).mem w x ↔ IsOracleTriple y y w := by
    have h1 := definable_isOracleTriple (a := a)
    membership_definable
  refine ⟨⟨G, mem_relativeConstructibleClass_of_definable (fun z hz ↦ ?_) hdef fun z ↦ ?_⟩, hG⟩
  · obtain ⟨β, hβ, rfl⟩ := (hG z).mp hz
    exact pair_mem_relativeConstructibleClass (hreal hβ) (constructibleOrdinal a β).2
  · rw [hG]
    constructor
    · rintro ⟨x, y, hy, hz, h⟩
      obtain ⟨β, hβ, rfl⟩ := mem_constructibleOrdinal_iff.mp hy
      have key (w : (constructibleModel a).Carrier) : w.1 ∈ x.1 ↔ w.1 ∈ natSet (r β) :=
        Iff.trans (h w) (Iff.trans (isOracleTriple_ordinal_iff β β w) (hr β hβ w.1))
      have h1 : natSet (r β) = x.1 := ZFSet.ext fun w ↦
        ⟨fun hw ↦ (key ⟨w, htrans (hreal hβ) hw⟩).mpr hw,
          fun hw ↦ (key ⟨w, htrans x.2 hw⟩).mp hw⟩
      have h3 : z.1 = ZFSet.pair x.1 β.toZFSet := by
        rw [(constructible_isKuratowskiPair_iff _ _ _).mp hz, constructibleOrdinal_val]
      exact ⟨β, hβ, (h3.trans (congrArg (fun x ↦ ZFSet.pair x β.toZFSet) h1.symm)).symm⟩
    · rintro ⟨β, hβ, h⟩
      exact ⟨⟨_, hreal hβ⟩, constructibleOrdinal a β, constructibleOrdinal_mem_iff.mpr hβ,
        (constructible_isKuratowskiPair_iff _ _ _).mpr h.symm,
        fun w ↦ ((isOracleTriple_ordinal_iff β β w).trans (hr β hβ w.1)).symm⟩

end Class

/-- **The continuum hypothesis in L[a]**: for the predicate a which lists its own reals, [the class
L[a] satisfies the continuum hypothesis](goal). -/
theorem satisfiesInternalCH_of_real_enumeration {g : Ordinal.{u} → Ordinal.{u} → ℕ}
    {r : Ordinal.{u} → Set ℕ} (hg : ∀ β < ω₁, Set.InjOn (g β) (Set.Iio β))
    (hr : Set.InjOn r (Set.Iio ω₁))
    (hrs : ∀ s, natSet s ∈ relativeConstructibleClass (pieceUnion (realPiece g r) ω₁) →
      ∃ β < ω₁, r β = s) :
    SatisfiesInternalCH ⟨constructibleModel (pieceUnion (realPiece g r) ω₁),
      relativeConstructibleClass_satisfiesZFC _⟩ := by
  have hdiag (β : Ordinal.{u}) (hβ : β < ω₁) (z : ZFSet.{u}) :=
    triple_mem_pieceUnion_iff_diagonal (g := g) (r := r) hβ (z := z)
  obtain ⟨P, hP⟩ := (relativeConstructibleClass_satisfiesZFC _).power_set
    ⟨ZFSet.omega, omega_mem_relativeConstructibleClass (pieceUnion (realPiece g r) ω₁)⟩
  have hPmem := mem_powerSet_omega_iff hdiag hrs hP
  obtain ⟨G, hG⟩ := exists_realGraph hdiag
  refine ⟨_, constructibleOrdinal _ ω₁, P, G, isInternalOmega_constructible,
    ⟨isMembershipOrdinal_constructibleOrdinal _, not_exists_injection_omega_one, fun α hα ↦ ?_⟩, hP,
    isInternalInjection_of_graph (fun z hz ↦ ?_) (fun x hx ↦ ?_) (fun x y z hy hz ↦ ?_)
      (fun x x' y hx hx' ↦ ?_), fun y hy ↦ ?_⟩
  · obtain ⟨β, hβ, rfl⟩ := mem_constructibleOrdinal_iff.mp hα
    exact exists_injection_of_oracle (hg β hβ) fun γ hγ z ↦
      triple_mem_pieceUnion_iff_of_lt hβ hγ
  · obtain ⟨β, hβ, rfl⟩ := (hG z).mp hz
    exact ⟨_, (hPmem _).mpr ⟨β, hβ, rfl⟩, _, Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ, rfl⟩
  · obtain ⟨β, hβ, rfl⟩ := (hPmem x).mp hx
    exact ⟨_, (hG _).mpr ⟨β, hβ, rfl⟩⟩
  · obtain ⟨β, hβ, h1⟩ := (hG _).mp hy
    obtain ⟨γ, hγ, h2⟩ := (hG _).mp hz
    obtain ⟨e1, rfl⟩ := ZFSet.pair_inj.mp h1
    obtain ⟨e2, rfl⟩ := ZFSet.pair_inj.mp h2
    rw [hr hβ hγ (natSet_injective (e1.trans e2.symm))]
  · obtain ⟨β, -, h1⟩ := (hG _).mp hx
    obtain ⟨γ, -, h2⟩ := (hG _).mp hx'
    obtain ⟨rfl, e1⟩ := ZFSet.pair_inj.mp h1
    obtain ⟨rfl, e2⟩ := ZFSet.pair_inj.mp h2
    rw [Ordinal.toZFSet_injective (e1.trans e2.symm)]
  · obtain ⟨β, hβ, rfl⟩ := mem_constructibleOrdinal_iff.mp hy
    exact ⟨⟨_, natSet_mem_of_oracle (hdiag β hβ)⟩,
      (constructible_functionValue_iff _ _ _).mpr ((hG _).mpr ⟨β, hβ, rfl⟩)⟩

/-- **A model of ZFC and CH**: [there is a set a such that the class L[a] satisfies ZFC and the
continuum hypothesis](goal). -/
theorem exists_constructibleModel_CH : ∃ a : ZFSet.{u},
    SatisfiesInternalCH ⟨constructibleModel a, relativeConstructibleClass_satisfiesZFC a⟩ := by
  obtain ⟨g, r, hg, hr, hrs⟩ := exists_real_enumeration.{u}
  exact ⟨_, satisfiesInternalCH_of_real_enumeration hg hr hrs⟩

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
