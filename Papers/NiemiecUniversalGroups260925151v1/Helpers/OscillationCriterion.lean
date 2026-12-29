module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.ValueDynamics
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Valued
public import Mathlib.Topology.Instances.Shrink
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.GDelta.Basic

/-! Extreme amenability of the completion of a countable valued abelian group as a countable family
of open conditions on the value. -/

@[expose] public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology unitInterval

section Condition

variable {G : Type u} [AddCommGroup G]

/-- For [a real function on an abelian group](hyp:lam), [the finite oscillation condition for given
parameters](goal): each function on the group with values in a cube which is Lipschitz on the finite
set B, for the distance given by the function, almost agrees on all points of some translate of
the finite set A that is contained in B. -/
def OscGood (lam : G → ℝ) (k L : ℕ) (A : Finset G) (n : ℕ) (B : Finset G) : Prop :=
  ∀ f : G → Fin k → I, (∀ x ∈ B, ∀ y ∈ B, ∀ i, |(f x i : ℝ) - f y i| ≤ L * lam (x - y)) →
    ∃ c, (∀ a ∈ A, c + a ∈ B) ∧
      ∀ a ∈ A, ∀ b ∈ A, ∀ i, |(f (c + a) i : ℝ) - f (c + b) i| < 1 / ((n : ℝ) + 1)

/-- [The finite oscillation condition for given parameters defines an open set](goal) of functions
for pointwise convergence. -/
lemma isOpen_oscGood (k L : ℕ) (A : Finset G) (n : ℕ) (B : Finset G) :
    IsOpen {lam : G → ℝ | OscGood lam k L A n B} := by
  let Z : Set ((G → ℝ) × (G → Fin k → I)) :=
    {z | (∀ x ∈ B, ∀ y ∈ B, ∀ i, |(z.2 x i : ℝ) - z.2 y i| ≤ L * z.1 (x - y)) ∧
      ∀ c, (∀ a ∈ A, c + a ∈ B) →
        ∃ a ∈ A, ∃ b ∈ A, ∃ i, 1 / ((n : ℝ) + 1) ≤ |(z.2 (c + a) i : ℝ) - z.2 (c + b) i|}
  have hev (x : G) (i : Fin k) : Continuous fun z : (G → ℝ) × (G → Fin k → I) ↦ (z.2 x i : ℝ) := by
    fun_prop
  have hZ : IsClosed Z := by
    refine IsClosed.and ?_ ?_
    · simp only [Set.ofPred_forall]
      refine isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun y ↦
        isClosed_iInter fun _ ↦ isClosed_iInter fun i ↦ isClosed_le ?_ ?_
      · exact ((hev x i).sub (hev y i)).abs
      · fun_prop
    · simp only [Set.ofPred_forall]
      refine isClosed_iInter fun c ↦ isClosed_iInter fun _ ↦ ?_
      have h : {z : (G → ℝ) × (G → Fin k → I) | ∃ a ∈ A, ∃ b ∈ A, ∃ i,
          1 / ((n : ℝ) + 1) ≤ |(z.2 (c + a) i : ℝ) - z.2 (c + b) i|} =
          ⋃ a ∈ A, ⋃ b ∈ A, ⋃ i,
            {z | 1 / ((n : ℝ) + 1) ≤ |(z.2 (c + a) i : ℝ) - z.2 (c + b) i|} := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      rw [h]
      refine isClosed_biUnion_finset fun a _ ↦ isClosed_biUnion_finset fun b _ ↦
        isClosed_iUnion_of_finite fun i ↦ isClosed_le continuous_const ?_
      exact ((hev _ i).sub (hev _ i)).abs
  have hcompl : {lam : G → ℝ | OscGood lam k L A n B} = (Prod.fst '' Z)ᶜ := by
    ext lam
    constructor
    · rintro h ⟨⟨lam', f⟩, ⟨h1, h2⟩, rfl⟩
      obtain ⟨c, hc, hosc⟩ := h f h1
      obtain ⟨a, ha, b, hb, i, hi⟩ := h2 c hc
      exact absurd (hosc a ha b hb i) (not_lt.mpr hi)
    · intro h f hf
      by_contra hcon
      refine h ⟨(lam, f), ⟨hf, fun c hc ↦ ?_⟩, rfl⟩
      by_contra hcon'
      refine hcon ⟨c, hc, fun a ha b hb i ↦ ?_⟩
      by_contra hlt
      exact hcon' ⟨a, ha, b, hb, i, not_lt.mp hlt⟩
  rw [hcompl]
  exact (isClosedMap_fst_of_compactSpace _ hZ).isOpen_compl

/-- For [a real function on an abelian group](hyp:lam), [the oscillation condition](goal) requires
the finite oscillation condition for all parameters and some finite set B. -/
def HasOscillation (lam : G → ℝ) : Prop :=
  ∀ (k L : ℕ) (A : Finset G) (n : ℕ), ∃ B : Finset G, OscGood lam k L A n B

/-- For a countable group, [the functions with the oscillation condition form a countable
intersection of open sets](goal). -/
lemma isGδ_hasOscillation [Countable G] : IsGδ {lam : G → ℝ | HasOscillation lam} := by
  have h : {lam : G → ℝ | HasOscillation lam} =
      ⋂ q : ℕ × ℕ × Finset G × ℕ, ⋃ B : Finset G,
        {lam : G → ℝ | OscGood lam q.1 q.2.1 q.2.2.1 q.2.2.2 B} := by
    ext lam
    simp only [Set.mem_ofPred_eq, HasOscillation, Set.mem_iInter, Set.mem_iUnion, Prod.forall]
  rw [h]
  exact .iInter_of_isOpen fun q ↦ isOpen_iUnion fun B ↦ isOpen_oscGood _ _ _ _ _

end Condition

section Criterion

variable {G : Type u} [AddCommGroup G] {Y : Type u} [NormedAddCommGroup Y]

/-- [A dense homomorphism from a countable group into a normed group whose acting spaces have a
fixed point](hyp:hd,hY) [gives a norm with the oscillation condition](goal). -/
theorem hasOscillation_of_extremelyAmenable [Countable G] (ι : G →+ Y) (hd : DenseRange ι)
    (hY : ExtremelyAmenable.{u, v} Y) : HasOscillation fun g ↦ ‖ι g‖ := by
  classical
  intro k L A n
  by_contra hcon
  push Not at hcon
  -- A limit function on the group.
  let C (B : Finset G) : Set (G → Fin k → I) :=
    {f | (∀ x ∈ B, ∀ y ∈ B, ∀ i, |(f x i : ℝ) - f y i| ≤ L * ‖ι (x - y)‖) ∧
      ∀ c, (∀ a ∈ A, c + a ∈ B) →
        ∃ a ∈ A, ∃ b ∈ A, ∃ i, 1 / ((n : ℝ) + 1) ≤ |(f (c + a) i : ℝ) - f (c + b) i|}
  have hev (x : G) (i : Fin k) : Continuous fun f : G → Fin k → I ↦ (f x i : ℝ) := by fun_prop
  have hCcl (B : Finset G) : IsClosed (C B) := by
    refine IsClosed.and ?_ ?_
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun y ↦
        isClosed_iInter fun _ ↦ isClosed_iInter fun i ↦
          isClosed_le ((hev x i).sub (hev y i)).abs continuous_const
    · simp only [Set.ofPred_forall]
      refine isClosed_iInter fun c ↦ isClosed_iInter fun _ ↦ ?_
      have h : {f : G → Fin k → I | ∃ a ∈ A, ∃ b ∈ A, ∃ i,
          1 / ((n : ℝ) + 1) ≤ |(f (c + a) i : ℝ) - f (c + b) i|} =
          ⋃ a ∈ A, ⋃ b ∈ A, ⋃ i,
            {f | 1 / ((n : ℝ) + 1) ≤ |(f (c + a) i : ℝ) - f (c + b) i|} := by
        ext f
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      rw [h]
      exact isClosed_biUnion_finset fun a _ ↦ isClosed_biUnion_finset fun b _ ↦
        isClosed_iUnion_of_finite fun i ↦
          isClosed_le continuous_const ((hev _ i).sub (hev _ i)).abs
  have hCne (B : Finset G) : (C B).Nonempty := by
    have h := hcon B
    unfold OscGood at h
    push Not at h
    obtain ⟨f, h1, h2⟩ := h
    refine ⟨f, h1, fun c hc ↦ ?_⟩
    obtain ⟨a, ha, b, hb, i, hi⟩ := h2 c hc
    exact ⟨a, ha, b, hb, i, hi⟩
  have hCdir : Directed (· ⊇ ·) C := by
    refine Antitone.directed_ge fun B B' hBB' f hf ↦
      ⟨fun x hx y hy i ↦ hf.1 x (Finset.mem_of_subset hBB' hx) y (Finset.mem_of_subset hBB' hy) i,
        fun c hc ↦ hf.2 c fun a ha ↦ Finset.mem_of_subset hBB' (hc a ha)⟩
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hCdir hCne
    (fun B ↦ (hCcl B).isCompact) hCcl
  have hfL (x y : G) (i : Fin k) : |(f x i : ℝ) - f y i| ≤ L * ‖ι (x - y)‖ :=
    (Set.mem_iInter.mp hf {x, y}).1 x (by simp) y (by simp) i
  have hfosc (c : G) : ∃ a ∈ A, ∃ b ∈ A, ∃ i,
      1 / ((n : ℝ) + 1) ≤ |(f (c + a) i : ℝ) - f (c + b) i| :=
    (Set.mem_iInter.mp hf (A.image fun a ↦ c + a)).2 c fun a ha ↦ Finset.mem_image_of_mem _ ha
  -- The compact space of functions on the normed group.
  let S : Set (Y → Fin k → I) :=
    {F | (∀ x y i, |(F x i : ℝ) - F y i| ≤ L * dist x y) ∧ ∀ y, ∃ a ∈ A, ∃ b ∈ A, ∃ i,
      1 / ((n : ℝ) + 1) ≤ |(F (y + ι a) i : ℝ) - F (y + ι b) i|}
  have hevY (x : Y) (i : Fin k) : Continuous fun f : Y → Fin k → I ↦ (f x i : ℝ) := by fun_prop
  have hScl : IsClosed S := by
    refine IsClosed.and ?_ ?_
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun i ↦
          isClosed_le ((hevY x i).sub (hevY y i)).abs continuous_const
    · simp only [Set.ofPred_forall]
      refine isClosed_iInter fun c ↦ ?_
      have h : {f : Y → Fin k → I | ∃ a ∈ A, ∃ b ∈ A, ∃ i,
          1 / ((n : ℝ) + 1) ≤ |(f (c + ι a) i : ℝ) - f (c + ι b) i|} =
          ⋃ a ∈ A, ⋃ b ∈ A, ⋃ i,
            {f | 1 / ((n : ℝ) + 1) ≤ |(f (c + ι a) i : ℝ) - f (c + ι b) i|} := by
        ext f
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      rw [h]
      exact isClosed_biUnion_finset fun a _ ↦ isClosed_biUnion_finset fun b _ ↦
        isClosed_iUnion_of_finite fun i ↦
          isClosed_le continuous_const ((hevY _ i).sub (hevY _ i)).abs
  have hSne : S.Nonempty := by
    have hext (i : Fin k) : ∃ g : Y → ℝ, LipschitzWith (L : ℝ≥0) g ∧ ∀ x, g (ι x) = f x i := by
      let g₀ (y : Y) : ℝ := f (Function.invFun ι y) i
      have hinv (x : G) : ι (Function.invFun ι (ι x)) = ι x := Function.invFun_eq ⟨x, rfl⟩
      have hg₀ (x : G) : g₀ (ι x) = f x i := by
        have h1 := hfL (Function.invFun ι (ι x)) x i
        rw [map_sub, hinv, sub_self, norm_zero, mul_zero] at h1
        exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)
      have hlip : LipschitzOnWith (L : ℝ≥0) g₀ (Set.range ι) := by
        refine LipschitzOnWith.of_dist_le_mul ?_
        rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
        rw [hg₀, hg₀, Real.dist_eq, dist_eq_norm, ← map_sub]
        exact hfL x y i
      obtain ⟨g, hg, hgg⟩ := hlip.extend_real
      exact ⟨g, hg, fun x ↦ (hgg ⟨x, rfl⟩).symm.trans (hg₀ x)⟩
    choose g hg hgf using hext
    let F (y : Y) (i : Fin k) : I := Set.projIcc 0 1 zero_le_one (g i y)
    have hFf (x : G) (i : Fin k) : F (ι x) i = f x i := by
      simp only [F, hgf]
      exact Set.projIcc_val zero_le_one (f x i)
    have hFL (x y : Y) (i : Fin k) : |(F x i : ℝ) - F y i| ≤ L * dist x y := by
      have h1 : |(F x i : ℝ) - F y i| ≤ |g i x - g i y| := by
        have h2 := (LipschitzWith.projIcc (zero_le_one' ℝ)).dist_le_mul (g i x) (g i y)
        rwa [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq, Real.dist_eq] at h2
      exact h1.trans ((hg i).dist_le_mul x y)
    refine ⟨F, hFL, fun y ↦ ?_⟩
    have hFc (i : Fin k) : Continuous fun y ↦ (F y i : ℝ) :=
      continuous_subtype_val.comp (continuous_projIcc.comp (hg i).continuous)
    let Q : Set Y := {y | ∃ a ∈ A, ∃ b ∈ A, ∃ i,
      1 / ((n : ℝ) + 1) ≤ |(F (y + ι a) i : ℝ) - F (y + ι b) i|}
    have hQ : IsClosed Q := by
      have h : Q = ⋃ a ∈ A, ⋃ b ∈ A, ⋃ i,
          {y | 1 / ((n : ℝ) + 1) ≤ |(F (y + ι a) i : ℝ) - F (y + ι b) i|} := by
        ext f
        simp only [Q, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      rw [h]
      exact isClosed_biUnion_finset fun a _ ↦ isClosed_biUnion_finset fun b _ ↦
        isClosed_iUnion_of_finite fun i ↦ isClosed_le continuous_const
          (((hFc i).comp (continuous_add_const _)).sub ((hFc i).comp (continuous_add_const _))).abs
    refine hd.induction_on (p := (· ∈ Q)) y hQ fun x ↦ ?_
    obtain ⟨a, ha, b, hb, i, hi⟩ := hfosc x
    refine ⟨a, ha, b, hb, i, ?_⟩
    rwa [← map_add, ← map_add, hFf, hFf]
  have hinvS (g : Y) (F : S) : (fun y ↦ F.val (y + g)) ∈ S := by
    refine ⟨fun x y i ↦ (F.property.1 _ _ i).trans_eq (by rw [dist_add_right]), fun y ↦ ?_⟩
    obtain ⟨a, ha, b, hb, i, hi⟩ := F.property.2 (y + g)
    refine ⟨a, ha, b, hb, i, ?_⟩
    change 1 / ((n : ℝ) + 1) ≤ |(F.val (y + ι a + g) i : ℝ) - F.val (y + ι b + g) i|
    rwa [add_right_comm y g (ι a), add_right_comm y g (ι b)] at hi
  let _ : AddAction Y S :=
    { vadd := fun g F ↦ ⟨fun y ↦ F.val (y + g), hinvS g F⟩
      zero_vadd := fun F ↦ Subtype.ext (funext fun y ↦ congrArg F.val (add_zero y))
      add_vadd := fun g h F ↦ Subtype.ext (funext fun y ↦ congrArg F.val (by abel)) }
  have hvadd (g : Y) (F : S) (y : Y) : (g +ᵥ F).val y = F.val (y + g) := rfl
  have hcont : Continuous fun z : Y × S ↦ z.1 +ᵥ z.2 := by
    refine Continuous.subtype_mk (continuous_pi fun y ↦ continuous_pi fun i ↦
      Continuous.subtype_mk ?_ _) _
    refine continuous_iff_continuousAt.mpr fun ⟨g₀, F₀⟩ ↦ ?_
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    have h1 : Tendsto (fun z : Y × S ↦ L * dist z.1 g₀ +
        |(z.2.val (y + g₀) i : ℝ) - F₀.val (y + g₀) i|) (𝓝 (g₀, F₀)) (𝓝 0) := by
      have hc : Continuous fun z : Y × S ↦ L * dist z.1 g₀ +
          |(z.2.val (y + g₀) i : ℝ) - F₀.val (y + g₀) i| := by
        have h2 : Continuous fun z : Y × S ↦ (z.2.val (y + g₀) i : ℝ) :=
          (hevY _ i).comp (continuous_subtype_val.comp continuous_snd)
        fun_prop
      simpa using hc.tendsto (g₀, F₀)
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun z ↦ ?_) h1
    change |(z.2.val (y + z.1) i : ℝ) - F₀.val (y + g₀) i| ≤ _
    have h3 := z.2.property.1 (y + z.1) (y + g₀) i
    rw [dist_add_left] at h3
    exact (abs_sub_le _ (z.2.val (y + g₀) i : ℝ) _).trans (add_le_add_left h3 _)
  have : CompactSpace S := isCompact_iff_compactSpace.mp hScl.isCompact
  have : Nonempty S := hSne.to_subtype
  -- Move the space to the required universe.
  have hsmall : Small.{v} S := by
    have : Small.{v} G := inferInstance
    let R : S → Shrink.{v} G → ULift.{v} (Fin k → I) := fun F x ↦
      ⟨F.val (ι ((equivShrink G).symm x))⟩
    refine small_of_injective (f := R) fun F F' h ↦ Subtype.ext (funext fun y ↦ funext fun i ↦ ?_)
    have hFc (F : S) : Continuous fun y ↦ (F.val y i : ℝ) := by
      refine (LipschitzWith.of_dist_le_mul (K := (L : ℝ≥0)) fun x y ↦ ?_).continuous
      exact F.property.1 x y i
    have h2 : (fun y ↦ (F.val y i : ℝ)) = fun y ↦ (F'.val y i : ℝ) := by
      refine hd.equalizer (hFc F) (hFc F') (funext fun x ↦ ?_)
      have h3 := congrArg ULift.down (congrFun h (equivShrink G x))
      simp only [R, Equiv.symm_apply_apply] at h3
      exact congrArg Subtype.val (congrFun h3 i)
    exact Subtype.ext (congrFun h2 y)
  let e : S ≃ₜ Shrink.{v} S := Shrink.homeomorph S
  let _ : AddAction Y (Shrink.{v} S) :=
    { vadd := fun g x ↦ e (g +ᵥ e.symm x)
      zero_vadd := fun x ↦ by
        change e ((0 : Y) +ᵥ e.symm x) = x
        rw [zero_vadd, e.apply_symm_apply]
      add_vadd := fun g h x ↦ by
        change e ((g + h) +ᵥ e.symm x) = e (g +ᵥ e.symm (e (h +ᵥ e.symm x)))
        rw [e.symm_apply_apply, add_vadd] }
  have hvadd' (g : Y) (x : Shrink.{v} S) : g +ᵥ x = e (g +ᵥ e.symm x) := rfl
  have : ContinuousVAdd Y (Shrink.{v} S) :=
    ⟨e.continuous.comp (hcont.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))⟩
  have : CompactSpace (Shrink.{v} S) := e.compactSpace
  have : T2Space (Shrink.{v} S) := e.symm.isEmbedding.t2Space
  have : Nonempty (Shrink.{v} S) := e.symm.surjective.nonempty
  obtain ⟨x, hx⟩ := hY (Shrink.{v} S)
  have hfix (g : Y) : g +ᵥ e.symm x = e.symm x := by
    have h1 := congrArg e.symm (hx g)
    rwa [hvadd', e.symm_apply_apply] at h1
  obtain ⟨a, -, b, -, i, hi⟩ := (e.symm x).property.2 0
  have h1 (g : Y) : (e.symm x).val (0 + g) = (e.symm x).val 0 := by
    rw [← hvadd, hfix]
  rw [h1, h1, sub_self, abs_zero] at hi
  have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- [A dense homomorphism from a group into a normed group whose norm has the oscillation
condition](hyp:hd,hosc) [makes the normed group extremely amenable](goal). -/
theorem extremelyAmenable_of_hasOscillation (ι : G →+ Y) (hd : DenseRange ι)
    (hosc : HasOscillation fun g ↦ ‖ι g‖) : ExtremelyAmenable.{u, v} Y := by
  classical
  intro X _ _ _ _ _ _
  let x₀ : X := Classical.arbitrary X
  let K (q : Finset C(X, I) × Finset G × ℕ) : Set X :=
    {x | ∀ φ ∈ q.1, ∀ a ∈ q.2.1, |(φ (ι a +ᵥ x) : ℝ) - φ x| ≤ 1 / ((q.2.2 : ℝ) + 1)}
  have hKcl (q) : IsClosed (K q) := by
    simp only [K, Set.ofPred_forall]
    refine isClosed_iInter fun φ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun a ↦
      isClosed_iInter fun _ ↦ isClosed_le ?_ continuous_const
    exact ((continuous_subtype_val.comp (φ.continuous.comp (continuous_const_vadd _))).sub
      (continuous_subtype_val.comp φ.continuous)).abs
  have hKdir : Directed (· ⊇ ·) K := by
    refine Antitone.directed_ge fun q q' hqq' x hx φ hφ a ha ↦ ?_
    obtain ⟨hq1, hq2⟩ := Prod.le_def.mp hqq'
    obtain ⟨hq2, hq3⟩ := Prod.le_def.mp hq2
    refine (hx φ (Finset.mem_of_subset hq1 hφ) a (Finset.mem_of_subset hq2 ha)).trans ?_
    have h1 : (q.2.2 : ℝ) ≤ q'.2.2 := by exact_mod_cast hq3
    gcongr
  have hKne (q) : (K q).Nonempty := by
    obtain ⟨Φ, A, n⟩ := q
    let η : ℝ := 1 / (3 * ((n : ℝ) + 1))
    have hη : 0 < η := by positivity
    -- Uniform continuity of the orbit maps.
    have hunif : ∃ δ > 0, ∀ h : Y, ‖h‖ < δ → ∀ x : X, ∀ φ ∈ Φ, |(φ (h +ᵥ x) : ℝ) - φ x| < η := by
      have h1 (φ : C(X, I)) : ∀ᶠ h : Y in 𝓝 0, ∀ x ∈ (Set.univ : Set X),
          |(φ (h +ᵥ x) : ℝ) - φ x| < η := by
        refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦ ?_
        have hc : Continuous fun z : Y × X ↦ |(φ (z.1 +ᵥ z.2) : ℝ) - φ z.2| :=
          ((continuous_subtype_val.comp (φ.continuous.comp continuous_vadd)).sub
            (continuous_subtype_val.comp (φ.continuous.comp continuous_snd))).abs
        refine hc.continuousAt.eventually (gt_mem_nhds ?_)
        simpa using hη
      have h2 : ∀ᶠ h : Y in 𝓝 0, ∀ φ ∈ Φ, ∀ x ∈ (Set.univ : Set X),
          |(φ (h +ᵥ x) : ℝ) - φ x| < η := (Filter.eventually_all_finset Φ).mpr fun φ _ ↦ h1 φ
      obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp h2
      exact ⟨δ, hδ, fun g hg x φ hφ ↦ h (by simpa using hg) φ hφ x (Set.mem_univ x)⟩
    obtain ⟨δ, hδ, hunif⟩ := hunif
    obtain ⟨L, hL⟩ := exists_nat_ge (1 / δ)
    let k := Φ.card
    let φ (i : Fin k) : C(X, I) := (Φ.equivFin.symm i).val
    have hφ (i : Fin k) : φ i ∈ Φ := (Φ.equivFin.symm i).property
    let f (g : G) (i : Fin k) : ℝ := φ i (ι g +ᵥ x₀)
    have hf0 (g : G) (i : Fin k) : 0 ≤ f g i := (φ i _).property.1
    have hf1 (g : G) (i : Fin k) : f g i ≤ 1 := (φ i _).property.2
    have hfadd (g h : G) : ι (g + h) +ᵥ x₀ = ι h +ᵥ ι g +ᵥ x₀ := by
      rw [← add_vadd, ← map_add, add_comm]
    have hfL (x y : G) (i : Fin k) : f x i ≤ f y i + L * ‖ι (x - y)‖ + η := by
      by_cases hlt : ‖ι (x - y)‖ < δ
      · have h1 := hunif _ hlt (ι y +ᵥ x₀) _ (hφ i)
        rw [← hfadd, add_sub_cancel] at h1
        have h2 : (0 : ℝ) ≤ L * ‖ι (x - y)‖ := by positivity
        linarith [(abs_lt.mp h1).2]
      · have h1 : 1 ≤ L * ‖ι (x - y)‖ := by
          calc (1 : ℝ) = 1 / δ * δ := by field_simp
            _ ≤ L * ‖ι (x - y)‖ := by
              gcongr
              exact not_lt.mp hlt
        linarith [hf1 x i, hf0 y i]
    let F₀ (x : G) (i : Fin k) (y : G) : ℝ := f y i + L * ‖ι (x - y)‖
    have hF₀ (x : G) (i : Fin k) (y : G) : 0 ≤ F₀ x i y := add_nonneg (hf0 y i) (by positivity)
    have hbdd (x : G) (i : Fin k) : BddBelow (Set.range (F₀ x i)) := ⟨0, by
      rintro _ ⟨y, rfl⟩
      exact hF₀ x i y⟩
    let F (x : G) (i : Fin k) : ℝ := ⨅ y, F₀ x i y
    have hFle (x : G) (i : Fin k) : F x i ≤ f x i :=
      (ciInf_le (hbdd x i) x).trans_eq (by simp [F₀])
    have hFge (x : G) (i : Fin k) : f x i - η ≤ F x i :=
      le_ciInf fun y ↦ by linarith [hfL x y i]
    have hF0 (x : G) (i : Fin k) : 0 ≤ F x i := le_ciInf (hF₀ x i)
    have hFL' (x y : G) (i : Fin k) : F x i ≤ F y i + L * ‖ι (x - y)‖ := by
      rw [← sub_le_iff_le_add]
      refine le_ciInf fun z ↦ ?_
      rw [sub_le_iff_le_add]
      refine (ciInf_le (hbdd x i) z).trans ?_
      change f z i + L * ‖ι (x - z)‖ ≤ f z i + L * ‖ι (y - z)‖ + L * ‖ι (x - y)‖
      have h1 : ‖ι (x - z)‖ ≤ ‖ι (y - z)‖ + ‖ι (x - y)‖ := by
        rw [← sub_add_sub_cancel x y z, map_add, add_comm]
        exact norm_add_le _ _
      nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    let F' (x : G) (i : Fin k) : I := ⟨F x i, hF0 x i, (hFle x i).trans (hf1 x i)⟩
    obtain ⟨B, hB⟩ := hosc k L (insert 0 A) (3 * n + 2)
    obtain ⟨c, -, hc⟩ := hB F' fun x _ y _ i ↦ by
      rw [abs_sub_le_iff]
      constructor
      · linarith [hFL' x y i]
      · have h1 := hFL' y x i
        rw [← norm_neg, ← map_neg, neg_sub] at h1
        change F y i - F x i ≤ _
        linarith
    refine ⟨ι c +ᵥ x₀, fun ψ hψ a ha ↦ ?_⟩
    let i : Fin k := Φ.equivFin ⟨ψ, hψ⟩
    have hψi : φ i = ψ := by simp [φ, i]
    have h1 := hc a (Finset.mem_insert_of_mem ha) 0 (Finset.mem_insert_self _ _) i
    rw [add_zero] at h1
    change |F (c + a) i - F c i| < _ at h1
    have h2 : 1 / (((3 * n + 2 : ℕ) : ℝ) + 1) = η := by
      simp only [η]
      push_cast
      ring_nf
    rw [h2, abs_lt] at h1
    have h3 : (ψ (ι a +ᵥ ι c +ᵥ x₀) : ℝ) = f (c + a) i := by
      rw [← hψi, ← hfadd]
    have h4 : (ψ (ι c +ᵥ x₀) : ℝ) = f c i := by rw [← hψi]
    have h5 : 1 / ((n : ℝ) + 1) = 3 * η := by
      simp only [η]
      field_simp
    change |(ψ (ι a +ᵥ ι c +ᵥ x₀) : ℝ) - ψ (ι c +ᵥ x₀)| ≤ 1 / ((n : ℝ) + 1)
    rw [h3, h4, h5, abs_le]
    constructor <;> linarith [hFle c i, hFge c i, hFle (c + a) i, hFge (c + a) i, h1.1, h1.2]
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hKdir hKne
    (fun q ↦ (hKcl q).isCompact) hKcl
  have hxa (a : G) : ι a +ᵥ x = x := by
    by_contra hne
    obtain ⟨f, hf0, hf1, hf01⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := x)) (isClosed_singleton (x := ι a +ᵥ x))
      (Set.disjoint_singleton.mpr (Ne.symm hne))
    let φ : C(X, I) := ⟨fun y ↦ ⟨f y, hf01 y⟩, f.continuous.subtype_mk _⟩
    have h1 := (Set.mem_iInter.mp hx ({φ}, {a}, 1)) φ (Finset.mem_singleton_self _) a
      (Finset.mem_singleton_self _)
    have h2 : (φ (ι a +ᵥ x) : ℝ) = 1 := hf1 rfl
    have h3 : (φ x : ℝ) = 0 := hf0 rfl
    rw [h2, h3] at h1
    norm_num at h1
  refine ⟨x, fun g ↦ ?_⟩
  refine hd.induction_on (p := fun g ↦ g +ᵥ x = x) g (isClosed_eq ?_ continuous_const) hxa
  exact continuous_id.vadd continuous_const

end Criterion

end Papers.NiemiecUniversalGroups260925151v1
