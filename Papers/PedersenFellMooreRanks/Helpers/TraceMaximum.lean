module
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Maximal traces in cosets of a compact normal subgroup

Let N be a subgroup of the group U of unitary elements of a finite-dimensional *-algebra E with a
positive trace τ. If x is close enough to 1, then the real part of the trace has at most one maximum
on the coset xN. For if there were elements y ≠ yd with d in N at which this maximum is attained,
with x and hence y and d arbitrarily close to 1, then the elements (d - 1)/‖d - 1‖ would have a
limit point Y with Y* = -Y. Comparing the values at y and yd with those at yd' and ydd' for elements
d' and d'⁻¹ of N close to 1 gives τ(yY) = 0 = τ(ydY), hence τ(y((d - 1)/‖d - 1‖)Y) = 0 and in the
limit τ(Y²) = 0, while Y ≠ 0.

Let G be a topological group with a homomorphism f to U and an open subgroup F of finite index, all
of whose commutators belong to a compact normal subgroup D of G contained in F. If g in F is close
to 1, then the maximum of the trace on f(gD) is attained at a single point f(gd), which is invariant
under conjugation by the elements of f(F). Hence gd commutes with F modulo K = D ∩ ker f. It
follows that G/K has an open subgroup of finite index whose quotient by its centre is compact.
-/

@[expose] public section

universe u v

namespace Papers.PedersenFellMooreRanks

open Set Filter Topology

section Maximum

variable {E : Type v} [NormedRing E] [StarRing E] [ContinuousStar E] [NormedAlgebra ℝ E]
  [StarModule ℝ E] [ProperSpace E] [CompactSpace (unitary E)]

/-- Let [τ be a continuous linear functional on E](hyp:τ) that [does not change under the
involution](hyp:hstar) and [is positive on the elements a*a with a ≠ 0](hyp:hpos), and let [N be a
group of unitary elements](hyp:N). [For all unitary elements x sufficiently close to 1, the
functional τ has at most one maximum on the coset xN](goal). -/
theorem eventually_unique_maximum (τ : E →L[ℝ] ℝ) (hstar : ∀ a, τ (star a) = τ a)
    (hpos : ∀ a, a ≠ 0 → 0 < τ (star a * a)) (N : Subgroup (unitary E)) :
    ∀ᶠ x in 𝓝 (1 : unitary E), ∀ y z : unitary E, x⁻¹ * y ∈ N → x⁻¹ * z ∈ N →
      (∀ w : unitary E, x⁻¹ * w ∈ N → τ w ≤ τ y) →
      (∀ w : unitary E, x⁻¹ * w ∈ N → τ w ≤ τ z) → y = z := by
  by_contra hcon
  rw [not_eventually] at hcon
  let S : Set (unitary E) := {x | ¬ ∀ y z : unitary E, x⁻¹ * y ∈ N → x⁻¹ * z ∈ N →
      (∀ w : unitary E, x⁻¹ * w ∈ N → τ w ≤ τ y) →
      (∀ w : unitary E, x⁻¹ * w ∈ N → τ w ≤ τ z) → y = z}
  have hne : NeBot (𝓝 (1 : unitary E) ⊓ 𝓟 S) := frequently_mem_iff_neBot.mp hcon
  let l : Ultrafilter (unitary E) := Ultrafilter.of (𝓝 (1 : unitary E) ⊓ 𝓟 S)
  have hl : (l : Filter (unitary E)) ≤ 𝓝 1 := (Ultrafilter.of_le _).trans inf_le_left
  have hS : ∀ᶠ x in l, x ∈ S := (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self S)
  have hex (x : unitary E) (hx : x ∈ S) : ∃ y z : unitary E, x⁻¹ * y ∈ N ∧ x⁻¹ * z ∈ N ∧
      (∀ w : unitary E, x⁻¹ * w ∈ N → τ w ≤ τ y) ∧
      (∀ w : unitary E, x⁻¹ * w ∈ N → τ w ≤ τ z) ∧ y ≠ z := by
    by_contra! h
    exact hx fun y z h1 h2 h3 h4 ↦ h y z h1 h2 h3 h4
  choose! y z hy hz hymax hzmax hyz using hex
  -- Maxima on xN converge to 1 as x does.
  have hlim (y : unitary E → unitary E)
      (hymax : ∀ x ∈ S, ∀ w : unitary E, x⁻¹ * w ∈ N → τ w ≤ τ (y x)) :
      Tendsto y l (𝓝 1) := by
    let y₀ := (l.map y).lim
    have h1 : Tendsto y l (𝓝 y₀) := (l.map y).le_nhds_lim
    have h2 : τ ((1 : unitary E) : E) ≤ τ (y₀ : E) := by
      refine le_of_tendsto_of_tendsto
        ((τ.continuous.comp continuous_subtype_val).continuousAt.tendsto.mono_left hl)
        ((τ.continuous.comp continuous_subtype_val).continuousAt.tendsto.comp h1) ?_
      filter_upwards [hS] with x hx
      exact hymax x hx x (by rw [inv_mul_cancel]; exact N.one_mem)
    have h3 : y₀ = 1 := by
      by_contra hne
      have h4 : ((y₀ : E) - 1) ≠ 0 := fun h ↦ hne (Subtype.ext (sub_eq_zero.mp h))
      have h5 := hpos _ h4
      have h6 : star ((y₀ : E) - 1) * ((y₀ : E) - 1) = 1 + 1 - star (y₀ : E) - y₀ := by
        rw [star_sub, star_one, sub_mul, mul_sub, mul_sub, Unitary.coe_star_mul_self]
        noncomm_ring
      rw [h6, map_sub, map_sub, map_add, hstar] at h5
      rw [OneMemClass.coe_one] at h2
      linarith
    exact h3 ▸ h1
  have hy1 := hlim y hymax
  have hz1 := hlim z hzmax
  let d (x : unitary E) : unitary E := (y x)⁻¹ * z x
  have hdN (x : unitary E) (hx : x ∈ S) : d x ∈ N := by
    have h1 := N.mul_mem (N.inv_mem (hy x hx)) (hz x hx)
    have h2 : (x⁻¹ * y x)⁻¹ * (x⁻¹ * z x) = d x := by simp only [d]; group
    rwa [h2] at h1
  have hd1 : Tendsto d l (𝓝 1) := by
    have h1 := hy1.inv.mul hz1
    rwa [inv_one, one_mul] at h1
  let s (x : unitary E) : ℝ := ‖(d x : E) - 1‖
  have hs (x : unitary E) (hx : x ∈ S) : 0 < s x := by
    refine norm_pos_iff.mpr fun h ↦ hyz x hx ?_
    have h1 : d x = 1 := Subtype.ext (sub_eq_zero.mp h)
    exact inv_mul_eq_one.mp h1
  have hs0 : Tendsto s l (𝓝 0) := by
    have h1 : Tendsto (fun x ↦ ‖(d x : E) - 1‖) l (𝓝 ‖((1 : unitary E) : E) - 1‖) :=
      ((continuous_subtype_val.continuousAt.tendsto.comp hd1).sub_const 1).norm
    simpa using h1
  -- The limit direction Y.
  let e (x : unitary E) : E := (s x)⁻¹ • ((d x : E) - 1)
  have he (x : unitary E) (hx : x ∈ S) : ‖e x‖ = 1 := by
    simp only [e]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hs x hx).le]
    exact inv_mul_cancel₀ (hs x hx).ne'
  have hse (x : unitary E) (hx : x ∈ S) : (d x : E) - 1 = s x • e x := by
    simp only [e]
    rw [smul_smul, mul_inv_cancel₀ (hs x hx).ne', one_smul]
  obtain ⟨Y, -, hY⟩ := (isCompact_closedBall (0 : E) 1).ultrafilter_le_nhds (l.map e) (by
    rw [le_principal_iff]
    change ∀ᶠ x in l, e x ∈ Metric.closedBall 0 1
    filter_upwards [hS] with x hx
    rw [mem_closedBall_zero_iff, he x hx])
  have hY' : Tendsto e l (𝓝 Y) := hY
  have hY1 : ‖Y‖ = 1 := by
    refine tendsto_nhds_unique hY'.norm (tendsto_const_nhds.congr' ?_)
    filter_upwards [hS] with x hx
    exact (he x hx).symm
  have hYstar : star Y = -Y := by
    have h1 : Tendsto (fun x ↦ star (e x) + e x + s x • (star (e x) * e x)) l
        (𝓝 (star Y + Y + (0 : ℝ) • (star Y * Y))) :=
      ((hY'.star.add hY').add (hs0.smul (hY'.star.mul hY')))
    have h2 : star Y + Y + (0 : ℝ) • (star Y * Y) = 0 := by
      refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
      filter_upwards [hS] with x hx
      have h3 : star ((d x : E) - 1) * ((d x : E) - 1) + star ((d x : E) - 1) +
          ((d x : E) - 1) = 0 := by
        rw [star_sub, star_one, sub_mul, mul_sub, mul_sub, Unitary.coe_star_mul_self]
        noncomm_ring
      rw [hse x hx, star_smul, star_trivial, smul_mul_smul_comm] at h3
      have h4 : s x • (star (e x) + e x + s x • (star (e x) * e x)) = 0 := by
        rw [← h3, smul_add, smul_add, smul_smul (s x) (s x) (star (e x) * e x)]
        abel
      exact ((smul_eq_zero.mp h4).resolve_left (hs x hx).ne').symm
    rw [zero_smul, add_zero] at h2
    exact eq_neg_of_add_eq_zero_left h2
  -- At a maximum the derivative in the direction Y vanishes.
  have hcrit (w : unitary E) (hw : ∀ n ∈ N, τ ((w * n : unitary E) : E) ≤ τ (w : E)) :
      τ (w * Y) = 0 := by
    have h1 : Tendsto (fun x ↦ τ (w * e x)) l (𝓝 (τ (w * Y))) :=
      (τ.continuous.tendsto _).comp (hY'.const_mul _)
    have h2 : Tendsto (fun x ↦ τ (w * star (e x))) l (𝓝 (τ (w * star Y))) :=
      (τ.continuous.tendsto _).comp (hY'.star.const_mul _)
    have h3 : τ (w * Y) ≤ 0 := by
      refine le_of_tendsto h1 ?_
      filter_upwards [hS] with x hx
      have h4 := hw (d x) (hdN x hx)
      have h5 : τ (w * e x) = (s x)⁻¹ * (τ ((w * d x : unitary E) : E) - τ (w : E)) := by
        simp only [e]
        rw [mul_smul_comm, map_smul, mul_sub, mul_one, map_sub, smul_eq_mul]
        rfl
      rw [h5]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hs x hx).le) (sub_nonpos.mpr h4)
    have h4 : τ (w * star Y) ≤ 0 := by
      refine le_of_tendsto h2 ?_
      filter_upwards [hS] with x hx
      have h4 := hw (d x)⁻¹ (N.inv_mem (hdN x hx))
      have h5 : τ (w * star (e x)) =
          (s x)⁻¹ * (τ ((w * (d x)⁻¹ : unitary E) : E) - τ (w : E)) := by
        simp only [e]
        rw [star_smul, star_trivial, mul_smul_comm, map_smul, star_sub, star_one, mul_sub, mul_one,
          map_sub, smul_eq_mul]
        rfl
      rw [h5]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hs x hx).le) (sub_nonpos.mpr h4)
    rw [hYstar, mul_neg, map_neg] at h4
    linarith
  have h1 : Tendsto (fun x ↦ τ (y x * e x * Y)) l (𝓝 (τ (((1 : unitary E) : E) * Y * Y))) :=
    (τ.continuous.tendsto _).comp
      (((continuous_subtype_val.continuousAt.tendsto.comp hy1).mul hY').mul_const Y)
  have h2 : τ (((1 : unitary E) : E) * Y * Y) = 0 := by
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hS] with x hx
    have h3 := hcrit (y x) fun n hn ↦ hymax x hx _ (by
      rw [← mul_assoc]
      exact N.mul_mem (hy x hx) hn)
    have h4 := hcrit (z x) fun n hn ↦ hzmax x hx _ (by
      rw [← mul_assoc]
      exact N.mul_mem (hz x hx) hn)
    have h5 : (z x : E) = y x * d x := by
      rw [← Submonoid.coe_mul, mul_inv_cancel_left]
    have h6 : (y x : E) * e x * Y = (s x)⁻¹ • ((z x : E) * Y - y x * Y) := by
      simp only [e]
      rw [h5, mul_smul_comm, smul_mul_assoc, mul_sub, mul_one, sub_mul]
    rw [h6, map_smul, map_sub, h3, h4, sub_zero, smul_zero]
  have hY0 : Y ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hY1
    exact zero_ne_one hY1
  have h3 := hpos Y hY0
  rw [hYstar, neg_mul, map_neg] at h3
  rw [OneMemClass.coe_one, one_mul] at h2
  linarith

end Maximum

section Quotient

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Let [F be a subgroup of finite index](hyp:F) and [f a homomorphism from G to a compact
group](hyp:f). [If a subgroup H contains the elements of F whose image is close to 1](hyp:hV,hH),
then [H has finite index](goal). -/
theorem finiteIndex_of_compact_hom {C : Type v} [Group C] [TopologicalSpace C]
    [IsTopologicalGroup C] [CompactSpace C] (F H : Subgroup G) [F.FiniteIndex] (f : G →* C)
    {V : Set C} (hV : V ∈ 𝓝 (1 : C)) (hH : ∀ g ∈ F, f g ∈ V → g ∈ H) : H.FiniteIndex := by
  obtain ⟨W, hW, hWV⟩ : ∃ W ∈ 𝓝 (1 : C), ∀ a ∈ W, ∀ b ∈ W, a⁻¹ * b ∈ V := by
    have h1 : Tendsto (fun p : C × C ↦ p.1⁻¹ * p.2) (𝓝 (1, 1)) (𝓝 1) := by
      have h2 : Continuous fun p : C × C ↦ p.1⁻¹ * p.2 := by fun_prop
      simpa using h2.tendsto (1, 1)
    rw [nhds_prod_eq] at h1
    obtain ⟨W, hW, h2⟩ := mem_prod_same_iff.mp (h1 hV)
    exact ⟨W, hW, fun a ha b hb ↦ h2 (mk_mem_prod ha hb)⟩
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun c : C ↦ (fun x ↦ c⁻¹ * x) ⁻¹' W)
    fun c _ ↦ (by fun_prop : Continuous fun x : C ↦ c⁻¹ * x).continuousAt.preimage_mem_nhds
      (by rwa [inv_mul_cancel])
  have hu (g : G) : ∃ c : t, (c : C)⁻¹ * f g ∈ W := by
    obtain ⟨c, hc, hgc⟩ := mem_iUnion₂.mp (ht (mem_univ (f g)))
    exact ⟨⟨c, hc⟩, hgc⟩
  choose u hu using hu
  have hinj : Function.Injective fun q : G ⧸ H ↦ (u q.out, (q.out : G ⧸ F)) := by
    intro p q hpq
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hpq
    have h3 : p.out⁻¹ * q.out ∈ H := by
      refine hH _ (QuotientGroup.eq.mp h2) ?_
      have h4 := hWV _ (hu p.out) _ (hu q.out)
      have h5 : u p.out = u q.out := h1
      rw [h5, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at h4
      rwa [map_mul, map_inv]
    have h4 := QuotientGroup.eq.mpr h3
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h4
  have := Finite.of_injective _ hinj
  exact Subgroup.finiteIndex_of_finite_quotient

variable {E : Type v} [NormedRing E] [StarRing E] [ContinuousStar E] [NormedAlgebra ℝ E]
  [StarModule ℝ E] [ProperSpace E] [CompactSpace (unitary E)]

/-- Let [D be a compact normal subgroup of G](hyp:hD), contained in [a subgroup F](hyp:hDF) and
[containing the commutators of F](hyp:hcomm), and let [f be a homomorphism from G to the unitary
elements of E](hyp:f). Let [τ be a positive trace on E](hyp:τ,hstar,hpos,htrace). [If g in F has an
image close to 1, then for some d in D the element gd commutes with F modulo the intersection of D
with the kernel of f](goal). -/
theorem eventually_exists_commutator_mem (F D : Subgroup G) [D.Normal] (hD : IsCompact (D : Set G))
    (hDF : D ≤ F) (hcomm : ∀ x ∈ F, ∀ y ∈ F, x * y * x⁻¹ * y⁻¹ ∈ D) (f : G →* unitary E)
    (hf : Continuous f) (τ : E →L[ℝ] ℝ) (hstar : ∀ a, τ (star a) = τ a)
    (hpos : ∀ a, a ≠ 0 → 0 < τ (star a * a)) (htrace : ∀ a b, τ (a * b) = τ (b * a)) :
    ∃ V ∈ 𝓝 (1 : unitary E), ∀ g ∈ F, f g ∈ V → ∃ d ∈ D, ∀ x ∈ F,
      g * d * x * (g * d)⁻¹ * x⁻¹ ∈ D ⊓ f.ker := by
  refine ⟨_, eventually_unique_maximum τ hstar hpos (D.map f), fun g hg hgV ↦ ?_⟩
  obtain ⟨d, hd, hmax⟩ := hD.exists_isMaxOn ⟨1, D.one_mem⟩
    (f := fun d ↦ τ ((f (g * d) : unitary E) : E)) (by fun_prop)
  have hmax' (w : unitary E) (hw : (f g)⁻¹ * w ∈ D.map f) : τ w ≤ τ (f (g * d) : E) := by
    obtain ⟨c, hc, hcw⟩ := hw
    have h1 : w = f (g * c) := by rw [map_mul, hcw, mul_inv_cancel_left]
    rw [h1]
    exact hmax hc
  refine ⟨d, hd, fun x hx ↦ ?_⟩
  have h1 : f (g * d) = f (x * (g * d) * x⁻¹) := by
    refine hgV _ _ ⟨d, hd, by rw [map_mul, inv_mul_cancel_left]⟩ ?_ hmax' fun w hw ↦ ?_
    · refine ⟨g⁻¹ * x * g⁻¹⁻¹ * x⁻¹ * (x * d * x⁻¹),
        D.mul_mem (hcomm _ (F.inv_mem hg) x hx) (Subgroup.Normal.conj_mem ‹_› d hd x), ?_⟩
      rw [← map_inv, ← map_mul]
      congr 1
      group
    · refine (hmax' w hw).trans (le_of_eq ?_)
      have h2 := htrace ((f x * f (g * d) : unitary E) : E) (((f x)⁻¹ : unitary E) : E)
      rw [← Submonoid.coe_mul, ← Submonoid.coe_mul, inv_mul_cancel_left] at h2
      rw [map_mul f _ x⁻¹, map_mul f x, map_inv, h2]
  refine ⟨hcomm _ (F.mul_mem hg (hDF hd)) x hx, ?_⟩
  change f _ = 1
  have h2 : g * d * x * (g * d)⁻¹ * x⁻¹ = (g * d) * (x * (g * d) * x⁻¹)⁻¹ := by group
  rw [h2, map_mul, map_inv, ← h1, mul_inv_cancel]

/-- Let [D be a compact normal subgroup of G](hyp:hD), contained in [an open subgroup F of finite
index](hyp:hF,hDF) and [containing the commutators of F](hyp:hcomm), and let [f be a continuous
homomorphism from G to the unitary elements of E](hyp:f,hf), where E has [a positive
trace](hyp:τ,hstar,hpos,htrace). [The quotient of G by the intersection K of D with the kernel of
f](hyp:hK) [has an open subgroup of finite index whose quotient by its centre is compact](goal). -/
theorem exists_open_finiteIndex_compactSpace_quotient_center (F D : Subgroup G) [D.Normal]
    [F.FiniteIndex] (hF : IsOpen (F : Set G)) (hD : IsCompact (D : Set G))
    (hDF : D ≤ F) (hcomm : ∀ x ∈ F, ∀ y ∈ F, x * y * x⁻¹ * y⁻¹ ∈ D) (f : G →* unitary E)
    (hf : Continuous f) (τ : E →L[ℝ] ℝ) (hstar : ∀ a, τ (star a) = τ a)
    (hpos : ∀ a, a ≠ 0 → 0 < τ (star a * a)) (htrace : ∀ a b, τ (a * b) = τ (b * a))
    (K : Subgroup G) [K.Normal] (hK : K = D ⊓ f.ker) :
    ∃ H : Subgroup (G ⧸ K), IsOpen (H : Set (G ⧸ K)) ∧ H.FiniteIndex ∧
      CompactSpace (H ⧸ Subgroup.center H) := by
  obtain ⟨V, hV, hgood⟩ :=
    eventually_exists_commutator_mem F D hD hDF hcomm f hf τ hstar hpos htrace
  let π : G →* G ⧸ K := QuotientGroup.mk' K
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective K
  have hπc : Continuous π := QuotientGroup.continuous_mk
  let F' : Subgroup (G ⧸ K) := F.map π
  let Z : Subgroup (G ⧸ K) := F' ⊓ Subgroup.centralizer (F' : Set (G ⧸ K))
  let D' : Subgroup (G ⧸ K) := D.map π
  have hD' : D'.Normal := Subgroup.Normal.map ‹_› π hπ
  let H : Subgroup (G ⧸ K) := D' ⊔ Z
  have hHF : H ≤ F' := sup_le (Subgroup.map_mono hDF) inf_le_left
  -- The elements of F with image close to 1 belong to H.
  have hmem (g : G) (hg : g ∈ F) (hgV : f g ∈ V) : g ∈ H.comap π := by
    obtain ⟨d, hd, h1⟩ := hgood g hg hgV
    have h2 : π (g * d) ∈ Z := by
      refine ⟨Subgroup.mem_map_of_mem π (F.mul_mem hg (hDF hd)),
        Subgroup.mem_centralizer_iff.mpr ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have h3 : π (g * d * x * (g * d)⁻¹ * x⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (hK ▸ h1 x hx)
      rw [← map_mul, ← map_mul, ← mul_inv_eq_one, ← map_inv, ← map_mul]
      have h4 : (g * d * x * (g * d)⁻¹ * x⁻¹)⁻¹ = x * (g * d) * (g * d * x)⁻¹ := by group
      rw [← h4, map_inv, h3, inv_one]
    change π g ∈ H
    have h4 : π g = π (g * d) * π d⁻¹ := by
      rw [← map_mul]
      congr 1
      group
    rw [h4]
    exact H.mul_mem (Subgroup.mem_sup_right h2)
      (Subgroup.mem_sup_left (Subgroup.mem_map_of_mem π (D.inv_mem hd)))
  refine ⟨H, ?_, ?_, ?_⟩
  · have h1 : IsOpen ((H.comap π : Subgroup G) : Set G) := by
      refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
      filter_upwards [hF.mem_nhds F.one_mem, hf.continuousAt.preimage_mem_nhds
        (by rwa [map_one])] with g hg hgV
      exact hmem g hg hgV
    exact (QuotientGroup.isQuotientMap_mk K).isOpen_preimage.mp h1
  · have h1 : (H.comap π).FiniteIndex := finiteIndex_of_compact_hom F _ f hV hmem
    exact ⟨by rw [← Subgroup.index_comap_of_surjective H hπ]; exact h1.index_ne_zero⟩
  · have : CompactSpace D := isCompact_iff_compactSpace.mp hD
    let c (d : D) : H := ⟨π d, Subgroup.mem_sup_left (Subgroup.mem_map_of_mem π d.2)⟩
    have hc : Continuous fun d : D ↦ (c d : H ⧸ Subgroup.center H) :=
      QuotientGroup.continuous_mk.comp
        ((hπc.comp continuous_subtype_val).subtype_mk _)
    refine Function.Surjective.compactSpace hc fun q ↦ ?_
    obtain ⟨⟨h, hh⟩, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨_, ⟨d, hd, rfl⟩, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hh
    refine ⟨⟨d, hd⟩, QuotientGroup.eq.mpr ?_⟩
    rw [Subgroup.mem_center_iff]
    intro x
    have h1 : (c ⟨d, hd⟩)⁻¹ * ⟨π d * z, hh⟩ = (⟨z, Subgroup.mem_sup_right hz⟩ : H) :=
      Subtype.ext (inv_mul_cancel_left (π d) z)
    rw [h1]
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hz.2 x (hHF x.2))

end Quotient

end Papers.PedersenFellMooreRanks
