module

public import Papers.DixmierSpectra260926319v2.Certificate.ArithmeticLocalConditions
public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeTransitiveReals

/-!
# Upward absoluteness of Π¹₁ statements

Let M be a transitive model of ZF which contains ω, and let φ be a formula of arithmetic with
parameters in M and one free real variable. If φ(b) holds for each real b in M, then φ(b) holds for
each real b. This is the easy part of Shoenfield's absoluteness theorem.

If φ(b) fails for some b, then b satisfies finitely many local conditions together with finitely
many auxiliary functions. So some functions in M satisfy the same conditions, and φ fails for a real
in M. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.OmegaModel

open Papers.DixmierSpectra260926319v2.ModelTheory
open BorelRealCode.Arithmetic (StandardOmega)
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)
open Toolkit.Foundations.SetTheory.MembershipDefinability
open Toolkit.Foundations.SetTheory.MembershipRecursion
open Toolkit.Foundations.SetTheory.MembershipRank (exists_relation)

universe u v

variable {M : MembershipModel.{u}} {N : StandardOmega M}

/-- The finite sequence s, which codes a family of functions, satisfies a local condition as far as
it is defined. -/
lemma exists_definable_condition (hM : SatisfiesZF M) {γ : Type} (code : γ → ℕ)
    {c : LocalCondition γ} (hc : c.IsDefinable N) :
    ∃ K : M.Carrier → Prop, Definable₁ M K ∧ ∀ (g : ℕ → ℕ) (m : ℕ) (s : M.Carrier),
      IsSegment N g m s → (K s ↔ ∀ x, (∀ i, Nat.pair (code (c.index i)) (c.position i x) < m) →
        c.rel x (g (Nat.pair (code (c.index 0)) (c.position 0 x)))
          (g (Nat.pair (code (c.index 1)) (c.position 1 x)))
          (g (Nat.pair (code (c.index 2)) (c.position 2 x)))) := by
  have hpos (i : Fin 3) : Primrec fun x ↦ Nat.pair (code (c.index i)) (c.position i x) :=
    Primrec₂.natPair.comp (Primrec.const _) (hc.1 i)
  choose q hq hq' using fun i ↦ (numDefinable_of_primrec (N := N) hM (hpos i)).exists_definable
  obtain ⟨r, hr, hr'⟩ := hc.2.exists_definable
  have hq0 := hq 0
  have hq1 := hq 1
  have hq2 := hq 2
  refine ⟨fun s ↦ ∀ x z₀ z₁ z₂ y₀ y₁ y₂, M.mem x N.omega → M.mem z₀ N.omega → M.mem z₁ N.omega →
    M.mem z₂ N.omega → q 0 x z₀ → q 1 x z₁ → q 2 x z₂ → Related M s z₀ y₀ → Related M s z₁ y₁ →
      Related M s z₂ y₂ → r x y₀ y₁ y₂, ?_, fun g m s hs ↦ ⟨fun h x hx ↦ ?_, ?_⟩⟩
  · membership_definable
  · exact (hr' _ _ _ _).mp (h (N.numeral x) _ _ _ _ _ _ (N.numeral_mem _) (N.numeral_mem _)
      (N.numeral_mem _) (N.numeral_mem _) ((hq' 0 _ _).mpr rfl) ((hq' 1 _ _).mpr rfl)
      ((hq' 2 _ _).mpr rfl) ((hs.2 _ _).mpr ⟨_, hx 0, rfl, rfl⟩)
      ((hs.2 _ _).mpr ⟨_, hx 1, rfl, rfl⟩) ((hs.2 _ _).mpr ⟨_, hx 2, rfl, rfl⟩))
  · intro h x z₀ z₁ z₂ y₀ y₁ y₂ hx hz₀ hz₁ hz₂ h0 h1 h2 hy0 hy1 hy2
    obtain ⟨x, rfl⟩ := N.covers_omega x hx
    obtain ⟨k0, hk0, rfl, rfl⟩ := (hs.2 _ _).mp hy0
    obtain ⟨k1, hk1, rfl, rfl⟩ := (hs.2 _ _).mp hy1
    obtain ⟨k2, hk2, rfl, rfl⟩ := (hs.2 _ _).mp hy2
    obtain rfl := (hq' 0 _ _).mp h0
    obtain rfl := (hq' 1 _ _).mp h1
    obtain rfl := (hq' 2 _ _).mp h2
    exact (hr' _ _ _ _).mpr (h x (Fin.forall_fin_succ.mpr ⟨hk0, Fin.forall_fin_two.mpr ⟨hk1, hk2⟩⟩))

/-- The same for finitely many conditions. -/
lemma exists_definable_conditions (hM : SatisfiesZF M) {γ : Type} (code : γ → ℕ)
    (L : List (LocalCondition γ)) (hL : ∀ c ∈ L, c.IsDefinable N) :
    ∃ K : M.Carrier → Prop, Definable₁ M K ∧ ∀ (g : ℕ → ℕ) (m : ℕ) (s : M.Carrier),
      IsSegment N g m s → (K s ↔ ∀ c ∈ L, ∀ x,
        (∀ i, Nat.pair (code (c.index i)) (c.position i x) < m) →
          c.rel x (g (Nat.pair (code (c.index 0)) (c.position 0 x)))
            (g (Nat.pair (code (c.index 1)) (c.position 1 x)))
            (g (Nat.pair (code (c.index 2)) (c.position 2 x)))) := by
  induction L with
  | nil => exact ⟨fun _ ↦ True, Definable.const _, fun g m s _ ↦ by simp⟩
  | cons c L ih =>
    obtain ⟨K, hK, hK'⟩ := ih fun c hc ↦ hL c (List.mem_cons_of_mem _ hc)
    obtain ⟨J, hJ, hJ'⟩ := exists_definable_condition hM code (hL c List.mem_cons_self)
    exact ⟨fun s ↦ J s ∧ K s, by membership_definable, fun g m s hs ↦ by
      rw [List.forall_mem_cons]
      exact and_congr (hJ' g m s hs) (hK' g m s hs)⟩

/-- **Absoluteness of local properties**: let M be [a well-founded](hyp:hwf) [model of ZF](hyp:hM)
with standard natural numbers. If [some family of functions](hyp:h) has [a property given by local
conditions](hyp:hP), then [some family of functions which belong to M has the property](goal). -/
theorem IsLocal.exists_internal (hM : SatisfiesZF M) (hwf : WellFounded M.mem)
    (hω : ∀ n x, M.mem x (N.numeral n) → M.mem x N.omega) {α : Type} [Finite α]
    {P : (α → ℕ → ℕ) → Prop} (hP : IsLocal N P) (h : ∃ v, P v) :
    ∃ v, P v ∧ ∀ i, ∃ B, (∀ e, M.mem e B → ∃ x y, M.IsKuratowskiPair x y e) ∧
      ∀ x y, Related M B x y ↔ ∃ k, x = N.numeral k ∧ y = N.numeral (v i k) := by
  obtain ⟨β, hβ, L, hL, hP⟩ := hP
  obtain ⟨v, hv⟩ := h
  obtain ⟨w, hw⟩ := (hP v).mp hv
  obtain ⟨code, hcode⟩ : ∃ code : α ⊕ β → ℕ, Function.Injective code :=
    ⟨_, Fin.val_injective.comp (Finite.equivFin (α ⊕ β)).injective⟩
  obtain ⟨K, hK, hK'⟩ := exists_definable_conditions (N := N) hM code L hL
  -- The family is coded by a single function.
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, ∀ i k, p (Nat.pair (code i) k) = Sum.elim v w i k := by
    classical
    refine ⟨fun z ↦ if hz : ∃ i, code i = z.unpair.1 then Sum.elim v w hz.choose z.unpair.2 else 0,
      fun i k ↦ ?_⟩
    have hz : ∃ j, code j = (Nat.pair (code i) k).unpair.1 := ⟨i, by rw [Nat.unpair_pair]⟩
    beta_reduce
    rw [dif_pos hz, hcode (hz.choose_spec.trans (by rw [Nat.unpair_pair])), Nat.unpair_pair]
  obtain ⟨f, F, hF, hFf, hbr⟩ := exists_branch hM hwf hω hK (w := p) fun n s hs ↦
    (hK' p n s hs).mpr fun c hc x _ ↦ by
      simp only [hp]
      exact hw c hc x
  refine ⟨fun i k ↦ f (Nat.pair (code (Sum.inl i)) k),
    (hP _).mpr ⟨fun j k ↦ f (Nat.pair (code (Sum.inr j)) k), fun c hc x ↦ ?_⟩, fun i ↦ ?_⟩
  · obtain ⟨n, hn⟩ : ∃ n, ∀ i, Nat.pair (code (c.index i)) (c.position i x) < n := by
      obtain ⟨n, hn⟩ := (Set.finite_range
        fun i ↦ Nat.pair (code (c.index i)) (c.position i x)).bddAbove
      exact ⟨n + 1, fun i ↦ Nat.lt_succ_of_le (hn ⟨i, rfl⟩)⟩
    obtain ⟨g, m, s, hs, hKs, hnm, hg⟩ := hbr n
    have := (hK' g m s hs).mp hKs c hc x fun i ↦ (hn i).trans_le hnm
    rw [hg _ (hn 0), hg _ (hn 1), hg _ (hn 2)] at this
    have hel (j : α ⊕ β) (k : ℕ) : Sum.elim (fun i k ↦ f (Nat.pair (code (Sum.inl i)) k))
        (fun j k ↦ f (Nat.pair (code (Sum.inr j)) k)) j k = f (Nat.pair (code j) k) := by
      cases j <;> rfl
    simp only [hel]
    exact this
  · obtain ⟨q, hq, hq'⟩ := (numDefinable_of_primrec (N := N) hM (f := Nat.pair (code (Sum.inl i)))
      (Primrec₂.natPair.comp (Primrec.const _) Primrec.id)).exists_definable
    obtain ⟨B, hB, hB'⟩ := exists_relation hM (r := fun x y ↦ ∃ z, M.mem z N.omega ∧ q x z ∧
      Related M F z y) (by membership_definable) N.omega
    refine ⟨B, fun e he ↦ ?_, fun x y ↦ (hB' x y).trans ⟨?_, ?_⟩⟩
    · obtain ⟨x, y, -, -, h⟩ := hB e he
      exact ⟨x, y, h⟩
    · rintro ⟨hx, -, z, -, hxz, hzy⟩
      obtain ⟨k, rfl⟩ := N.covers_omega x hx
      obtain ⟨j, rfl, rfl⟩ := (hFf _ _).mp hzy
      exact ⟨k, rfl, by rw [(hq' _ _).mp hxz]⟩
    · rintro ⟨k, rfl, rfl⟩
      exact ⟨N.numeral_mem _, N.numeral_mem _, _, N.numeral_mem _, (hq' _ _).mpr rfl,
        (hFf _ _).mpr ⟨_, rfl, rfl⟩⟩

end Papers.DixmierSpectra260926319v2.Certificate.OmegaModel

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Papers.DixmierSpectra260926319v2.ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)
open OmegaModel

universe u v

/-- **Upward absoluteness of Π¹₁ statements**: let M be [a transitive set or class of
sets](hyp:hTrans) which [contains ω](hyp:hOmega) and [satisfies ZF](hyp:hZF). Let φ be a formula of
arithmetic with [parameters in M](hyp:hParameters). If [φ(b) holds for each real b in
M](hyp:hInternal), then [φ(b) holds for each real b](goal). -/
theorem holds_of_forall_containedBaire
    {carrier : Set ZFSet.{u}} (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) (hZF : SatisfiesZF (setMembershipModel carrier))
    {ρ : Type v} (matrix : Formula (ρ ⊕ Unit) 0) (parameters : ρ → ℕ → ℕ)
    (hParameters : ∀ r, unarySetGraph (parameters r) ∈ carrier)
    (hInternal : ∀ b : ContainedBaire carrier,
      Holds (Sum.elim parameters (fun _ : Unit => b.val)) matrix Fin.elim0) :
    ∀ b : ℕ → ℕ, Holds (Sum.elim parameters (fun _ : Unit => b)) matrix Fin.elim0 := by
  classical
  let N := standardOmegaOfTransitive carrier hTrans hOmega
  have hwf : WellFounded (setMembershipModel carrier).mem :=
    InvImage.wf (fun x : carrier ↦ x.val) ZFSet.mem_wf
  have hω := mem_omega_of_mem_numeral hTrans hOmega
  have ha (r : ρ) : NumDefinable₂ N fun x y ↦ y = parameters r x := by
    let g : (setMembershipModel carrier).Carrier := ⟨_, hParameters r⟩
    refine ⟨fun v ↦ Toolkit.Foundations.SetTheory.MembershipRecursion.Related
      (setMembershipModel carrier) g (v 0) (v 1), by membership_definable, fun v ↦ ?_⟩
    refine (readsUnaryNumberGraph_iff_pair_mem hTrans g _ _).trans ?_
    exact (mem_unarySetGraph_iff (parameters r) (v 0) (v 1)).trans eq_comm
  intro b
  by_contra hb
  have hloc := (isLocal_formula (N := N) hZF ha matrix).and
    (isLocal_pointwise 1 1 1 (r := fun _ y _ _ ↦ ¬ y = 1)
      (.not (.eq (isNumTerm_var _) (isNumTerm_const _))))
  obtain ⟨v, ⟨hv, hv'⟩, hvM⟩ := hloc.exists_internal hZF hwf hω
    ⟨![b, fun _ ↦ 0], fun x ↦ ⟨fun h ↦ absurd h zero_ne_one, fun h ↦ (hb h).elim⟩,
      fun _ ↦ zero_ne_one⟩
  obtain ⟨B, hB, hB'⟩ := hvM 0
  have hBv : B.val = unarySetGraph (v 0) := by
    ext e
    constructor
    · intro he
      let entry : carrier := ⟨e, hTrans B.property he⟩
      obtain ⟨x, y, hxy⟩ := hB entry he
      obtain ⟨k, rfl, rfl⟩ := (hB' x y).mp ⟨entry, he, hxy⟩
      have hEntry := (model_kuratowskiPair_iff hTrans _ _ entry).mp hxy
      change e = ZFSet.pair (setNumeral k) (setNumeral (v 0 k)) at hEntry
      rw [hEntry]
      exact (mem_unarySetGraph_iff _ _ _).mpr rfl
    · intro he
      rw [unarySetGraph, ZFSet.mem_range] at he
      obtain ⟨k, rfl⟩ := he
      exact (readsUnaryNumberGraph_iff_pair_mem hTrans B _ _).mp ((hB' _ _).mpr ⟨k, rfl, rfl⟩)
  exact hv' 0 ((hv 0).mpr (hInternal ⟨v 0, hBv ▸ B.property⟩))

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
