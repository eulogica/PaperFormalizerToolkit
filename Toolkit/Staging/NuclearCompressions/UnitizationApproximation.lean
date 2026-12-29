module

public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Toolkit.Staging.NuclearCompressions.MatrixMaps

/-!
# The approximation property of the unitization

Let A be a C*-algebra, with or without unit, that has the completely positive approximation
property. We prove that the unitization of A has the unital approximation property. For elements g
and h of an approximate unit of A, an element λ + a of the unitization is sent to the pair of g (λ +
a) g and λ, the first entry is approximated in A, and the pair of b and λ is sent to h b h + λ (1 -
h²).
-/

@[expose] public section

namespace Toolkit.Staging.NuclearCompressions

open Filter Topology
open Toolkit.Tricks.Analysis.Normed Toolkit.Foundations.Operator.Nuclearity
open scoped CStarAlgebra ComplexOrder

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

local notation "A₁" => Unitization ℂ A

/-- [The compression of the unitization to A by a self-adjoint element g](goal). -/
noncomputable def cpCut {g : A} (hg : star g = g) : A₁ →CP A :=
  cpOfGram
    { toFun := fun x ↦ x.fst • (g * g) + g * x.snd * g
      map_add' := fun x y ↦ by
        rw [Unitization.fst_add, Unitization.snd_add, add_smul, mul_add, add_mul]
        abel
      map_smul' := fun c x ↦ by
        rw [Unitization.fst_smul, Unitization.snd_smul, smul_eq_mul, mul_smul, mul_smul_comm,
          smul_mul_assoc, smul_add, RingHom.id_apply] }
    fun k s ↦ by
      have h1 := row_nonneg fun i : Fin k ↦ (s i).fst • g + (s i).snd * g
      convert h1 using 1
      ext i j
      change (star (s i) * s j).fst • (g * g) + g * (star (s i) * s j).snd * g =
        star ((s i).fst • g + (s i).snd * g) * ((s j).fst • g + (s j).snd * g)
      rw [Unitization.fst_mul, Unitization.snd_mul, Unitization.fst_star, Unitization.snd_star,
        star_add, star_smul, star_mul, hg]
      simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_smul, mul_assoc, smul_add]
      rw [smul_comm (s j).fst (star (s i).fst) (g * g)]
      abel

lemma cpCut_apply {g : A} (hg : star g = g) (x : A₁) :
    cpCut hg x = x.fst • (g * g) + g * x.snd * g := rfl

/-- [The map a ↦ h a h of A into the unitization](goal), for a self-adjoint element h. -/
noncomputable def cpExpand {h : A} (hh : star h = h) : A →CP A₁ :=
  cpOfGram
    { toFun := fun a ↦ ((h * a * h : A) : A₁)
      map_add' := fun x y ↦ by rw [mul_add, add_mul, Unitization.inr_add]
      map_smul' := fun c x ↦ by
        rw [mul_smul_comm, smul_mul_assoc, Unitization.inr_smul, RingHom.id_apply] }
    fun k s ↦ by
      have h1 := row_nonneg fun i : Fin k ↦ ((s i * h : A) : A₁)
      convert h1 using 1
      refine CStarMatrix.ext fun i j ↦ ?_
      change ((h * (star (s i) * s j) * h : A) : A₁) =
        star ((s i * h : A) : A₁) * ((s j * h : A) : A₁)
      rw [← Unitization.inr_star, ← Unitization.inr_mul, star_mul, hh]
      simp only [mul_assoc]

lemma cpExpand_apply {h : A} (hh : star h = h) (a : A) :
    cpExpand hh a = ((h * a * h : A) : A₁) := rfl

omit [PartialOrder A] [StarOrderedRing A] in
lemma norm_fst_le (x : A₁) : ‖x.fst‖ ≤ ‖x‖ := by
  let f : A₁ →⋆ₐ[ℂ] ℂ :=
    { Unitization.fstHom ℂ A with map_star' := fun x ↦ Unitization.fst_star x }
  exact NonUnitalStarAlgHom.norm_apply_le f x

/-- [The character of the unitization with kernel A](goal). -/
noncomputable def unitizationCharacter (A : Type u) [NonUnitalCStarAlgebra A] :
    WeakDual ℂ (Unitization ℂ A) :=
  StrongDual.toWeakDual (LinearMap.mkContinuous (Unitization.fstHom ℂ A).toLinearMap 1 fun x ↦
    (norm_fst_le x).trans_eq (one_mul _).symm)

omit [PartialOrder A] [StarOrderedRing A] in
lemma unitizationCharacter_mem : unitizationCharacter A ∈ quasiStateSpace A₁ :=
  quasiState_mem_of_norm_le_one_apply_one_eq_one _
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
      (norm_fst_le x).trans_eq (one_mul _).symm) (Unitization.fst_one (R := ℂ) (A := A))

/-- [The coefficient functional of a matrix algebra at a diagonal entry](goal). -/
noncomputable def diagonalState {k : Type*} [Fintype k] [DecidableEq k] (c : k) :
    WeakDual ℂ (CStarMatrix k k ℂ) :=
  StrongDual.toWeakDual (LinearMap.mkContinuous
    ({ toFun := fun m ↦ m c c, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      CStarMatrix k k ℂ →ₗ[ℂ] ℂ) 1 fun m ↦
        (CStarMatrix.norm_entry_le_norm (M := m)).trans_eq (one_mul _).symm)

lemma diagonalState_mem {k : Type*} [Fintype k] [DecidableEq k] (c : k) :
    diagonalState c ∈ quasiStateSpace (CStarMatrix k k ℂ) :=
  quasiState_mem_of_norm_le_one_apply_one_eq_one _
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun m ↦
      (CStarMatrix.norm_entry_le_norm (M := m)).trans_eq (one_mul _).symm)
    (CStarMatrix.one_apply_eq (A := ℂ) c)

/-- [The matrices of size n as the matrices supported in the first block](goal). -/
def blockHom (n : ℕ) : CStarMatrix (Fin n) (Fin n) ℂ →⋆ₙₐ[ℂ]
    CStarMatrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ where
  toFun m := CStarMatrix.ofMatrix (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm m) 0 0 0)
  map_smul' c m := by
    change CStarMatrix.ofMatrix (Matrix.fromBlocks (c • CStarMatrix.ofMatrix.symm m) 0 0 0) =
      CStarMatrix.ofMatrix (c • Matrix.fromBlocks (CStarMatrix.ofMatrix.symm m) 0 0 0)
    rw [Matrix.fromBlocks_smul, smul_zero, smul_zero, smul_zero]
  map_zero' := by
    change CStarMatrix.ofMatrix (Matrix.fromBlocks 0 0 0 0) = CStarMatrix.ofMatrix 0
    rw [Matrix.fromBlocks_zero]
  map_add' m m' := by
    change CStarMatrix.ofMatrix (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm m +
      CStarMatrix.ofMatrix.symm m') 0 0 0) = CStarMatrix.ofMatrix (Matrix.fromBlocks _ 0 0 0 +
        Matrix.fromBlocks _ 0 0 0)
    rw [Matrix.fromBlocks_add, add_zero, add_zero, add_zero]
  map_mul' m m' := by
    change CStarMatrix.ofMatrix (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm m *
      CStarMatrix.ofMatrix.symm m') 0 0 0) = CStarMatrix.ofMatrix (Matrix.fromBlocks _ 0 0 0 *
        Matrix.fromBlocks _ 0 0 0)
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
  map_star' m := by
    change CStarMatrix.ofMatrix (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm m).conjTranspose
      0 0 0) = CStarMatrix.ofMatrix (Matrix.fromBlocks _ 0 0 0).conjTranspose
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_zero]

/-- [The projection onto the last coordinate](goal). -/
def lastProjection (n : ℕ) : CStarMatrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ :=
  CStarMatrix.ofMatrix (Matrix.fromBlocks 0 0 0 1)

lemma lastProjection_nonneg (n : ℕ) : 0 ≤ lastProjection n := by
  have h1 : lastProjection n = star (lastProjection n) * lastProjection n := by
    let P : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ := Matrix.fromBlocks 0 0 0 1
    change CStarMatrix.ofMatrix P = CStarMatrix.ofMatrix (P.conjTranspose * P)
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero, Matrix.conjTranspose_one, Matrix.mul_zero, add_zero,
      Matrix.mul_one, zero_add]
    rfl
  rw [h1]
  exact star_mul_self_nonneg _

lemma blockHom_one_add (n : ℕ) : blockHom n 1 + lastProjection n = 1 := by
  let P : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ := Matrix.fromBlocks 1 0 0 0
  let Q : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ := Matrix.fromBlocks 0 0 0 1
  change CStarMatrix.ofMatrix (P + Q) = CStarMatrix.ofMatrix 1
  rw [Matrix.fromBlocks_add, add_zero, add_zero, add_zero, zero_add, Matrix.fromBlocks_one]

/-- [Elements g and h of an approximate unit](goal) for the approximation of a finite set of
elements of the unitization. -/
lemma exists_unit_pair (F : Finset (Unitization ℂ A)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g h : A, 0 ≤ g ∧ ‖g‖ ≤ 1 ∧ 0 ≤ h ∧ ‖h‖ ≤ 1 ∧ ∀ x ∈ F,
      ‖h * (x.fst • (g * g) + g * x.snd * g) * h - x.fst • (h * h) - x.snd‖ < ε := by
  have hu := CStarAlgebra.increasingApproximateUnit A
  let u := CStarAlgebra.approximateUnit A
  -- Two elements of the approximate unit.
  obtain ⟨h, ⟨hh0, hh1⟩, hhF⟩ : ∃ h : A, (0 ≤ h ∧ ‖h‖ ≤ 1) ∧
      ∀ x ∈ F, ‖h * x.snd * h - x.snd‖ < ε := by
    refine ((hu.eventually_nonneg.and hu.eventually_norm).and
      ((Finset.eventually_all F).mpr fun x _ ↦ ?_)).exists
    have h1 : Tendsto (fun h ↦ h * x.snd * h) u (𝓝 x.snd) := by
      have h2 : Tendsto (fun h ↦ (h * x.snd, h)) u (𝓝 x.snd ×ˢ u) :=
        (hu.tendsto_mul_right x.snd).prodMk tendsto_id
      have h3 : Tendsto (fun h ↦ (h * x.snd - x.snd) * h) u (𝓝 0) := by
        have h4 := (tendsto_iff_norm_sub_tendsto_zero.mp (hu.tendsto_mul_right x.snd))
        refine squeeze_zero_norm' (hu.eventually_norm.mono fun h hh ↦ ?_) h4
        exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hh)
      have h5 := h3.add (hu.tendsto_mul_left x.snd)
      rw [zero_add] at h5
      exact h5.congr fun h ↦ by rw [sub_mul, sub_add_cancel]
    exact (tendsto_iff_norm_sub_tendsto_zero.mp h1).eventually (gt_mem_nhds (hε))
  have hhs : star h = h := (IsSelfAdjoint.of_nonneg hh0).star_eq
  obtain ⟨g, ⟨hg0, hg1⟩, hgF⟩ : ∃ g : A, (0 ≤ g ∧ ‖g‖ ≤ 1) ∧ ∀ x ∈ F,
      ‖h * (x.fst • (g * g) + g * x.snd * g) * h - x.fst • (h * h) - x.snd‖ < ε := by
    refine ((hu.eventually_nonneg.and hu.eventually_norm).and
      ((Finset.eventually_all F).mpr fun x hx ↦ ?_)).exists
    have h1 : Tendsto (fun g ↦ x.fst • ((h * g) * (g * h)) + (h * g) * x.snd * (g * h) -
        x.fst • (h * h) - x.snd) u (𝓝 (x.fst • (h * h) + h * x.snd * h - x.fst • (h * h) -
          x.snd)) := by
      have hl := hu.tendsto_mul_left h
      have hr := hu.tendsto_mul_right h
      exact ((((hl.mul hr).const_smul _).add ((hl.mul_const _).mul hr)).sub_const _).sub_const _
    rw [add_sub_cancel_left] at h1
    refine (h1.norm.eventually (gt_mem_nhds (hhF x hx))).mono fun g hg ↦ (le_of_eq ?_).trans_lt hg
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  exact ⟨g, h, hg0, hg1, hh0, hh1, hgF⟩

/-- [The map of the unitization into the matrices of size n + 1](goal), for a completely positive
map φ of A into the matrices of size n and a self-adjoint element g. -/
noncomputable def intoBlocks {g : A} (hg : star g = g) {n : ℕ}
    (φ : A →CP CStarMatrix (Fin n) (Fin n) ℂ) :
    A₁ →CP CStarMatrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ :=
  addState (cpComp (blockHom n : _ →CP CStarMatrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ)
    (cpComp φ (cpCut hg))) unitizationCharacter_mem (lastProjection_nonneg n)

lemma intoBlocks_apply {g : A} (hg : star g = g) {n : ℕ} (φ : A →CP CStarMatrix (Fin n) (Fin n) ℂ)
    (x : A₁) :
    intoBlocks hg φ x = blockHom n (φ (cpCut hg x)) + x.fst • lastProjection n := rfl

/-- The square of a contraction is at most one in the unitization. -/
lemma one_sub_nonneg {h : A} (hh : star h = h) (h1 : ‖h‖ ≤ 1) :
    (0 : A₁) ≤ 1 - ((h * h : A) : A₁) := by
  rw [sub_nonneg]
  refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ ?_).mp ?_
  · rw [Unitization.inr_nonneg_iff]
    have h2 := star_mul_self_nonneg h
    rwa [hh] at h2
  · rw [Unitization.norm_inr]
    exact (norm_mul_le _ _).trans (mul_le_one₀ h1 (norm_nonneg _) h1)

/-- [The map of the matrices of size n + 1 into the unitization](goal), for a completely positive
map ψ of the matrices of size n into A and a self-adjoint contraction h. -/
noncomputable def fromBlocks {h : A} (hh : star h = h) (h1 : ‖h‖ ≤ 1) {n : ℕ}
    (ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP A) :
    CStarMatrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ →CP A₁ :=
  addState (cpComp (cpExpand hh) (cpComp ψ (cpCorner Sum.inl)))
    (diagonalState_mem (Sum.inr ())) (one_sub_nonneg hh h1)

lemma fromBlocks_apply {h : A} (hh : star h = h) (h1 : ‖h‖ ≤ 1) {n : ℕ}
    (ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP A) (m : CStarMatrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ) :
    fromBlocks hh h1 ψ m = ((h * ψ (cpCorner Sum.inl m) * h : A) : A₁) +
      m (Sum.inr ()) (Sum.inr ()) • (1 - ((h * h : A) : A₁)) := rfl

/-- [If φ and g are contractive](hyp:hφ,hg1), then [the value at the unit is at most
one](goal). -/
lemma intoBlocks_one_le {g : A} (hg : star g = g) (hg1 : ‖g‖ ≤ 1) {n : ℕ}
    (φ : A →CP CStarMatrix (Fin n) (Fin n) ℂ) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) :
    intoBlocks hg φ 1 ≤ 1 := by
  have h1 : φ (cpCut hg 1) ≤ 1 := by
    have h2 : ‖φ (cpCut hg 1)‖ ≤ 1 := by
      refine (hφ _).trans ?_
      rw [cpCut_apply, Unitization.fst_one, Unitization.snd_one, one_smul, mul_zero, zero_mul,
        add_zero]
      exact (norm_mul_le _ _).trans (mul_le_one₀ hg1 (norm_nonneg _) hg1)
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg _
      (map_nonneg φ (map_nonneg (cpCut hg) zero_le_one))).mp h2
  rw [intoBlocks_apply, Unitization.fst_one, one_smul, ← blockHom_one_add]
  exact add_le_add_left (OrderHomClass.mono (blockHom n) h1) _

/-- [If ψ is contractive](hyp:hψ), then [the value at the unit is at most one](goal). -/
lemma fromBlocks_one_le {h : A} (hh : star h = h) (h1 : ‖h‖ ≤ 1) {n : ℕ}
    (ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP A) (hψ : ∀ a, ‖ψ a‖ ≤ ‖a‖) :
    fromBlocks hh h1 ψ 1 ≤ 1 := by
  have h0 : cpCorner Sum.inl (1 : CStarMatrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ) = 1 := by
    ext a b
    rw [cpCorner_apply, CStarMatrix.one_apply, CStarMatrix.one_apply]
    simp only [Sum.inl_injective.eq_iff]
  have h2 : ‖ψ 1‖ ≤ 1 := by
    refine (hψ 1).trans ?_
    rcases subsingleton_or_nontrivial (CStarMatrix (Fin n) (Fin n) ℂ) with h | h
    · rw [Subsingleton.elim (1 : CStarMatrix (Fin n) (Fin n) ℂ) 0, norm_zero]
      exact zero_le_one
    · exact norm_one.le
  have h3 : ((ψ 1 : A) : A₁) ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _
      (Unitization.inr_nonneg_iff.mpr (map_nonneg ψ zero_le_one))).mp
        ((Unitization.norm_inr _).trans_le h2)
  have h4 : ((h * ψ 1 * h : A) : A₁) ≤ ((h * h : A) : A₁) := by
    have h5 := star_left_conjugate_le_conjugate h3 (h : A₁)
    rwa [← Unitization.inr_star, hh, mul_one, ← Unitization.inr_mul, ← Unitization.inr_mul,
      ← Unitization.inr_mul] at h5
  rw [fromBlocks_apply, h0, CStarMatrix.one_apply_eq, one_smul]
  calc ((h * ψ 1 * h : A) : A₁) + (1 - ((h * h : A) : A₁)) ≤
        ((h * h : A) : A₁) + (1 - ((h * h : A) : A₁)) := add_le_add_left h4 _
    _ = 1 := add_sub_cancel _ _

/-- [The composition of the two maps](goal). -/
lemma fromBlocks_intoBlocks_sub {g h : A} (hg : star g = g) (hh : star h = h) (h1 : ‖h‖ ≤ 1)
    {n : ℕ} (φ : A →CP CStarMatrix (Fin n) (Fin n) ℂ) (ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP A)
    (x : A₁) : fromBlocks hh h1 ψ (intoBlocks hg φ x) - x =
      ((h * (ψ (φ (cpCut hg x)) - cpCut hg x) * h +
        (h * (x.fst • (g * g) + g * x.snd * g) * h - x.fst • (h * h) - x.snd) : A) : A₁) := by
  have h2 : cpCorner Sum.inl (intoBlocks hg φ x) = φ (cpCut hg x) := by
    ext a b
    rw [cpCorner_apply, intoBlocks_apply]
    change φ (cpCut hg x) a b + x.fst * 0 = _
    rw [mul_zero, add_zero]
  have h3 : intoBlocks hg φ x (Sum.inr ()) (Sum.inr ()) = x.fst := by
    rw [intoBlocks_apply]
    change (0 : ℂ) + x.fst * (1 : Matrix Unit Unit ℂ) () () = _
    rw [Matrix.one_apply_eq, mul_one, zero_add]
  rw [fromBlocks_apply, h2, h3, ← cpCut_apply hg x]
  refine Unitization.ext ?_ ?_
  · simp only [sub_eq_add_neg, Unitization.fst_add, Unitization.fst_neg, Unitization.fst_smul,
      Unitization.fst_inr, Unitization.fst_one, neg_zero, add_zero, zero_add, smul_eq_mul, mul_one,
      add_neg_cancel]
  · simp only [sub_eq_add_neg, Unitization.snd_add, Unitization.snd_neg, Unitization.snd_smul,
      Unitization.snd_inr, Unitization.snd_one, zero_add, smul_neg, mul_add, add_mul, mul_neg,
      neg_mul]
    abel

/-- **Unitization**: [if a C*-algebra has the completely positive approximation property](hyp:hA),
then [its unitization has the unital approximation property](goal). -/
theorem unitalApproximationProperty_unitization
    (hA : CompletelyPositiveApproximationProperty A) :
    UnitalApproximationProperty (Unitization ℂ A) := by
  classical
  refine unitalApproximationProperty_of_index fun F ε hε ↦ ?_
  obtain ⟨g, h, hg0, hg1, hh0, hh1, hgF⟩ := exists_unit_pair F (half_pos hε)
  have hhs : star h = h := (IsSelfAdjoint.of_nonneg hh0).star_eq
  have hgs : star g = g := (IsSelfAdjoint.of_nonneg hg0).star_eq
  obtain ⟨n, φ, ψ, hφ, hψ, happ⟩ := hA (F.image (cpCut hgs)) (ε / 2) (half_pos hε)
  refine ⟨Fin n ⊕ Unit, inferInstance, inferInstance, intoBlocks hgs φ, fromBlocks hhs hh1 ψ,
    intoBlocks_one_le hgs hg1 φ hφ, fromBlocks_one_le hhs hh1 ψ hψ, fun x hx ↦ ?_⟩
  rw [fromBlocks_intoBlocks_sub, Unitization.norm_inr]
  refine (norm_add_le _ _).trans ?_
  have h4 := happ _ (Finset.mem_image_of_mem _ hx)
  have h5 : ‖h * (ψ (φ (cpCut hgs x)) - cpCut hgs x) * h‖ ≤
      ‖ψ (φ (cpCut hgs x)) - cpCut hgs x‖ := by
    calc _ ≤ ‖h‖ * ‖ψ (φ (cpCut hgs x)) - cpCut hgs x‖ * ‖h‖ := norm_mul₃_le
      _ ≤ 1 * ‖ψ (φ (cpCut hgs x)) - cpCut hgs x‖ * 1 := by gcongr
      _ = _ := by rw [one_mul, mul_one]
  linarith [hgF x hx]

end Toolkit.Staging.NuclearCompressions
