module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.PolishOpenBaireParametrization
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OpenMapBorelReflection
public import Papers.ComplexityPolishSubgroups20261115.Helpers.KechrisWadgeCompletenessStatement
public import Mathlib.Algebra.Group.Subgroup.Basic

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology BorelHierarchy Order
open scoped Ordinal

private abbrev BaireCodes := ℕ → ℕ

private theorem isPi_univ_pi_of_isPi {X : ℕ → Type*} [∀ k, TopologicalSpace (X k)]
    {A : ∀ k, Set (X k)} {α : Ordinal.{0}} (hα : 1 < α) (hA : ∀ k, IsPi (X k) α (A k)) :
    IsPi (∀ k, X k) α (univ.pi A) := by
  classical
  let Q (k : ℕ) : Set (∀ k, X k) := (fun x : ∀ k, X k ↦ x k) ⁻¹' (A k)ᶜ
  have hQ (k : ℕ) : IsSigma (∀ k, X k) α (Q k) :=
    IsSigma.preimage (hA k) (continuous_apply k)
  have hEq : (univ.pi A)ᶜ = ⋃ k, Q k := by
    ext x
    simp only [mem_compl_iff, mem_univ_pi, mem_iUnion, Q, mem_preimage, not_forall]
  choose F β hF he using fun k ↦ (hQ k).exists_iUnion_lowerPi hα
  have hUnion := IsSigma.iUnion_lowerPi (zero_lt_one.trans hα)
    (fun i : ℕ × ℕ ↦ F i.1 i.2) (fun i ↦ β i.1 i.2) (fun i ↦ hF i.1 i.2)
  rw [iUnion_prod'] at hUnion
  change IsSigma (∀ k, X k) α (univ.pi A)ᶜ
  rw [hEq]
  simp_rw [he]
  exact hUnion

private theorem exists_strictMono_in_family (T : ℕ → Set ℕ) (hT : ∀ n, (T n).Infinite) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ n, k n ∈ T n := by
  classical
  choose pick hp hgt using fun n b ↦ (hT n).exists_gt b
  let k (n : ℕ) : ℕ := Nat.rec (motive := fun _ ↦ ℕ) (pick 0 0) (fun n x ↦ pick (n + 1) x) n
  refine ⟨k, strictMono_nat_of_lt_succ (fun n ↦ hgt (n + 1) (k n)), ?_⟩
  intro n
  cases n with
  | zero => exact hp 0 0
  | succ n => exact hp (n + 1) (k n)

private theorem product_wadgePiHard (hWadge : KechrisWadgeCompleteness)
    (a : CountableOrdinal) (ha : 1 < a.val) (P : ℕ → Set BaireCodes)
    (hP : ∀ k, IsPi BaireCodes a.val (P k)) (hNonempty : ∀ k, (P k).Nonempty)
    (hLower : ∀ b : CountableOrdinal, b.val < a.val → {k | ¬ IsPi BaireCodes b.val (P k)}.Infinite) :
    WadgePiHard a (univ.pi P) := by
  classical
  let ZB : HasClopenBasis BaireCodes :=
    hasClopenBasis_pi (fun _ : ℕ ↦ ℕ) (fun _ ↦ hasClopenBasis_discrete ℕ)
  let : MeasurableSpace BaireCodes := borel BaireCodes
  let : BorelSpace BaireCodes := ⟨rfl⟩
  intro Z _ _ hZ C hC
  have hCC : IsSigma Z a.val Cᶜ := hC
  obtain ⟨F, β, hF, hDecomp⟩ := hCC.exists_iUnion_lowerPi ha
  have hCeq : C = ⋂ n, (F n)ᶜ := by
    rw [← compl_compl C, hDecomp, compl_iUnion]
  let b (n : ℕ) : CountableOrdinal := ⟨β n, (hF n).2.1.trans a.property⟩
  obtain ⟨k, hkMono, hk⟩ := exists_strictMono_in_family
    (fun n ↦ {k | ¬ IsPi BaireCodes (b n).val (P k)}) (fun n ↦ hLower (b n) (hF n).2.1)
  have hLift (n : ℕ) : ∃ q : Z → BaireCodes, Continuous q ∧ q ⁻¹' P (k n) = (F n)ᶜ := by
    have hBorel : MeasurableSet (P (k n)) := IsPi.measurable BaireCodes (hP (k n))
    have hHard := ((hWadge BaireCodes ZB (b n)
      (one_le_iff_ne_zero.mpr (ne_of_gt (hF n).1)) (P (k n)) hBorel).1).mpr (hk n)
    exact hHard Z hZ _ (hF n).2.2
  choose q hq hEq using hLift
  choose c hc using hNonempty
  let v (z : Z) (j : ℕ) : BaireCodes :=
    if h : j ∈ range k then q h.choose z else c j
  have hv (z : Z) (n : ℕ) : v z (k n) = q n z := by
    have hn : k n ∈ range k := mem_range_self n
    have hi : hn.choose = n := hkMono.injective hn.choose_spec
    simp only [v, dif_pos hn, hi]
  refine ⟨v, continuous_pi ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ range k
    · simpa only [v, dif_pos hj] using hq hj.choose
    · simp only [v, dif_neg hj]
      exact continuous_const
  · ext z
    rw [hCeq, mem_iInter, mem_preimage, mem_univ_pi]
    constructor
    · intro hz n
      have h := hz (k n)
      rw [hv] at h
      exact (Set.ext_iff.mp (hEq n) z).mp h
    · intro hz j
      by_cases hj : j ∈ range k
      · obtain ⟨n, rfl⟩ := hj
        rw [hv]
        exact (Set.ext_iff.mp (hEq n) z).mpr (hz n)
      · simpa only [v, dif_neg hj] using hc j

/-- Lemma 5.6 with the precise published Wadge hardness equivalences explicit.
The factors may be arbitrary Borel subgroups. The open parametrizations,
reflection of their saturated inverse images, and product assembly are local. -/
theorem product_exact_pi_of_wadge (hWadge : KechrisWadgeCompleteness)
    {G : ℕ → Type*} [∀ k, Group (G k)] [∀ k, TopologicalSpace (G k)] [∀ k, PolishSpace (G k)]
    (H : ∀ k, Subgroup (G k)) (a : CountableOrdinal) (ha : 2 ≤ a.val)
    (hH : ∀ k, IsPi (G k) a.val (H k : Set (G k)))
    (hLower : ∀ b : CountableOrdinal, b.val < a.val →
      {k | ¬ IsPi (G k) b.val (H k : Set (G k))}.Infinite) :
    IsPi (∀ k, G k) a.val (Subgroup.pi univ H : Set (∀ k, G k)) ∧
      ¬ IsSigma (∀ k, G k) a.val (Subgroup.pi univ H : Set (∀ k, G k)) := by
  classical
  let P : Set (∀ k, G k) := univ.pi (fun k ↦ (H k : Set (G k)))
  change IsPi (∀ k, G k) a.val P ∧ ¬ IsSigma (∀ k, G k) a.val P
  have ha' : 1 < a.val := (show (1 : Ordinal) < 2 by norm_num).trans_le ha
  refine ⟨isPi_univ_pi_of_isPi ha' hH, ?_⟩
  choose p hp hpOpen hpSurj using fun k ↦ exists_baire_continuous_open_surjective (G k)
  let B (k : ℕ) : Set BaireCodes := p k ⁻¹' (H k : Set (G k))
  have hB (k) : IsPi BaireCodes a.val (B k) := (hH k).preimage (hp k)
  have hN (k) : (B k).Nonempty := by
    obtain ⟨x, hx⟩ := hpSurj k 1
    exact ⟨x, show p k x ∈ H k from hx ▸ (H k).one_mem⟩
  have hLow (b : CountableOrdinal) (hb : b.val < a.val) :
      {k | ¬ IsPi BaireCodes b.val (B k)}.Infinite := by
    apply (hLower b hb).mono
    intro k hk
    change ¬ IsPi (G k) b.val (H k : Set (G k)) at hk
    change ¬ IsPi BaireCodes b.val (B k)
    intro h
    exact hk (isPi_of_continuous_open_surjective_preimage (p k) (hp k) (hpOpen k) (hpSurj k) h)
  have hPi := isPi_univ_pi_of_isPi ha' hB
  let : MeasurableSpace (ℕ → BaireCodes) := borel _
  let : BorelSpace (ℕ → BaireCodes) := ⟨rfl⟩
  have hBorel : MeasurableSet (univ.pi B) := IsPi.measurable (ℕ → BaireCodes) hPi
  have hZD : HasClopenBasis (ℕ → BaireCodes) := hasClopenBasis_pi (fun _ : ℕ ↦ BaireCodes)
    (fun _ ↦ hasClopenBasis_pi (fun _ : ℕ ↦ ℕ) (fun _ ↦ hasClopenBasis_discrete ℕ))
  have hHard := product_wadgePiHard hWadge a ha' B hB hN hLow
  have hNot := ((hWadge (ℕ → BaireCodes) hZD a ha'.le _ hBorel).2).mp hHard
  let mapP (x : ℕ → BaireCodes) (k : ℕ) := p k (x k)
  have hc : Continuous mapP := continuous_pi fun k ↦ (hp k).comp (continuous_apply k)
  exact fun h ↦ hNot (h.preimage hc)

end Papers.ComplexityPolishSubgroups20261115
