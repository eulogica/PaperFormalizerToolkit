module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFNaturalPairing
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFOmegaOrdinal
public import Toolkit.Foundations.SetTheory.MembershipRank

/-!
# Injections into omega given by definable relations

Let M be a model of ZF. A definable property of elements of an ordinal which holds for some element
holds for a least element. So a definable relation between a set and omega gives an injection in M
if each element of the set is related to some natural number and no natural number is related to two
elements. There is also an injection in M of the pairs of natural numbers into the natural numbers.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory ForcingSemantics Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)
open Toolkit.Foundations.SetTheory.MembershipDefinability
open Toolkit.Foundations.SetTheory.MembershipRecursion
open Toolkit.Foundations.SetTheory.MembershipRank (exists_iUnion)

universe u

variable {M : MembershipModel.{u}}

/-- [A definable property](hyp:hp) of the elements of [an ordinal](hyp:hα) which [holds for some
element](hyp:h) holds for [a least element](goal). -/
theorem exists_least_of_isMembershipOrdinal (hZF : SatisfiesZF M) {α : M.Carrier}
    (hα : IsMembershipOrdinal M α) {p : M.Carrier → Prop} (hp : Definable₁ M p)
    (h : ∃ x, M.mem x α ∧ p x) : ∃ x, M.mem x α ∧ p x ∧ ∀ y, M.mem y x → ¬ p y := by
  obtain ⟨d, hd⟩ := exists_separation hZF hp α
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy, hy'⟩ := hZF.foundation d ⟨x, (hd x).mpr hx⟩
  obtain ⟨hyα, hyp⟩ := (hd y).mp hy
  exact ⟨y, hyα, hyp, fun z hz hzp ↦ hy' z hz ((hd z).mpr ⟨hα.1 y hyα z hz, hzp⟩)⟩

/-- Two least elements of a property in an ordinal are equal. -/
theorem least_unique_of_isMembershipOrdinal {α x y : M.Carrier} (hα : IsMembershipOrdinal M α)
    {p : M.Carrier → Prop} (hx : M.mem x α ∧ p x ∧ ∀ z, M.mem z x → ¬ p z)
    (hy : M.mem y α ∧ p y ∧ ∀ z, M.mem z y → ¬ p z) : x = y := by
  obtain h | h | h := hα.2.2 x hx.1 y hy.1
  · exact h
  · exact (hy.2.2 x h hx.2.1).elim
  · exact (hx.2.2 y h hy.2.1).elim

/-- [A definable relation](hyp:hr) between the elements of a set d and [the natural
numbers](hyp:hOmega) of the model gives [an injection in the model](goal) if [each element of d is
related to a natural number](hyp:h) and [no natural number is related to two elements](hyp:hinj). -/
theorem exists_internalInjection_omega (hZF : SatisfiesZF M) {omega d : M.Carrier}
    (hOmega : IsInternalOmega M omega) {r : M.Carrier → M.Carrier → Prop} (hr : Definable₂ M r)
    (h : ∀ x, M.mem x d → ∃ i, M.mem i omega ∧ r x i)
    (hinj : ∀ x y i, M.mem x d → M.mem y d → r x i → r y i → x = y) :
    ∃ graph, IsInternalInjection M d omega graph := by
  have hω := zfModel_internalOmega_isMembershipOrdinal M hZF hOmega
  obtain ⟨g, hg, hg'⟩ := exists_graph hZF
    (r := fun x i ↦ M.mem i omega ∧ r x i ∧ ∀ j, M.mem j i → ¬ r x j) (by membership_definable) d
    fun x hx ↦ by
      obtain ⟨i, hi⟩ := exists_least_of_isMembershipOrdinal hZF hω (p := r x)
        (by membership_definable) (h x hx)
      exact ⟨i, hi, fun j hj ↦ least_unique_of_isMembershipOrdinal hω hj hi⟩
  refine ⟨g, (isFunctionGraphOn_iff hZF).mpr ⟨fun e he ↦ ?_, fun x hx ↦ ?_⟩, fun x i hxi ↦ ?_,
    fun x y i hx hy ↦ ?_⟩
  · obtain ⟨x, i, hx, -, hxi⟩ := (hg e).mp he
    exact ⟨x, i, hx, hxi⟩
  · obtain ⟨i, hi⟩ := exists_least_of_isMembershipOrdinal hZF hω (p := r x)
      (by membership_definable) (h x hx)
    exact ⟨i, (hg' x i).mpr ⟨hx, hi⟩, fun j hj ↦
      least_unique_of_isMembershipOrdinal hω ((hg' x j).mp hj).2 hi⟩
  · exact ((hg' x i).mp hxi).2.1
  · obtain ⟨hxd, -, hxi, -⟩ := (hg' x i).mp hx
    obtain ⟨hyd, -, hyi, -⟩ := (hg' y i).mp hy
    exact hinj x y i hxd hyd hxi hyi

/-- [The product of two sets](goal). -/
theorem exists_product (hZF : SatisfiesZF M) (a b : M.Carrier) :
    ∃ product, ∀ p, M.mem p product ↔
      ∃ i j, M.mem i a ∧ M.mem j b ∧ M.IsKuratowskiPair i j p := by
  obtain ⟨u, hu⟩ := exists_iUnion hZF
    (r := fun i p ↦ ∃ j, M.mem j b ∧ M.IsKuratowskiPair i j p) (by membership_definable) a
    fun i _ ↦ by
      obtain ⟨c, hc⟩ := exists_replacement hZF (r := fun j p ↦ M.IsKuratowskiPair i j p)
        (by membership_definable) b fun j _ ↦ by
          obtain ⟨e, he⟩ := exists_pair hZF i j
          exact ⟨e, he, fun e' he' ↦ pair_unique hZF he' he⟩
      exact ⟨c, hc⟩
  exact ⟨u, fun p ↦ (hu p).trans ⟨fun ⟨i, hi, j, h⟩ ↦ ⟨i, j, hi, h⟩,
    fun ⟨i, j, hi, h⟩ ↦ ⟨i, hi, j, h⟩⟩⟩

/-- **Pairing**: there is a definable [injective function of two natural numbers of the model with
values in the natural numbers](goal). -/
theorem exists_definable_pairing (hZF : SatisfiesZF M) {omega : M.Carrier}
    (hOmega : IsInternalOmega M omega) :
    ∃ c : M.Carrier → M.Carrier → M.Carrier → Prop, Definable₃ M c ∧
      (∀ n k, M.mem n omega → M.mem k omega → ∃ m, M.mem m omega ∧ c n k m) ∧
      (∀ n k m m', c n k m → c n k m' → m = m') ∧
      (∀ n k n' k' m, c n k m → c n' k' m → n = n' ∧ k = k') ∧
      ∀ n k m, c n k m → M.mem n omega ∧ M.mem k omega ∧ M.mem m omega := by
  obtain ⟨zero, hZero⟩ := hZF.empty_set
  obtain ⟨product, hProduct⟩ := exists_product hZF omega omega
  obtain ⟨J, ⟨hJ, hJω, hJi⟩, hJv⟩ :=
    zfModel_internalNaturalPairInjection M hZF hOmega hZero hProduct
  have hJ' := ((isFunctionGraphOn_iff hZF).mp hJ).2
  have hdom {p m : M.Carrier} (h : Related M J p m) : M.mem p product := ((hJv p m).mp h).1
  refine ⟨fun n k m ↦ ∃ p, M.IsKuratowskiPair n k p ∧ Related M J p m, by membership_definable,
    fun n k hn hk ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := exists_pair hZF n k
    obtain ⟨m, hm, -⟩ := hJ' p ((hProduct p).mpr ⟨n, k, hn, hk, hp⟩)
    exact ⟨m, hJω p m hm, p, hp, hm⟩
  · rintro n k m m' ⟨p, hp, hm⟩ ⟨p', hp', hm'⟩
    obtain rfl := pair_unique hZF hp hp'
    exact (hJ' p (hdom hm)).unique hm hm'
  · rintro n k n' k' m ⟨p, hp, hm⟩ ⟨p', hp', hm'⟩
    obtain rfl := hJi p p' m hm hm'
    exact pair_injective hZF hp hp'
  · rintro n k m ⟨p, hp, hm⟩
    obtain ⟨n', k', hn, hk, hp'⟩ := (hProduct p).mp (hdom hm)
    obtain ⟨rfl, rfl⟩ := pair_injective hZF hp hp'
    exact ⟨hn, hk, hJω p m hm⟩

end Papers.DixmierSpectra260926319v2.Certificate
