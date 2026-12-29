module

public import Toolkit.Staging.UnitaryCocycles.Representation
public import Toolkit.Staging.UnitaryCocycles.Shift

/-!
# A sign system for eventual equality

The group of the finitely supported sequences of permutations of a set with two points acts on the
sequences of points. The orbit equivalence relation of this action is eventual equality, and the
action preserves the fair product measure. The functions with values 1 and −1 that depend on
finitely many coordinates form a sign system for the action, and the semidirect product is the union
of an increasing sequence of finite subgroups.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.UnitaryCocycles

open MeasureTheory

/-! ### The group and its action -/

/-- [The group of the flips](goal): the sequences of permutations of a two-point set that are
eventually trivial. -/
def flipGroup : Subgroup (ℕ → Equiv.Perm Bool) where
  carrier := {g | ∃ k, ∀ i, k ≤ i → g i = 1}
  one_mem' := ⟨0, fun _ _ ↦ rfl⟩
  mul_mem' := by
    rintro g h ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨max k l, fun i hi ↦ ?_⟩
    rw [Pi.mul_apply, hk i (le_of_max_le_left hi), hl i (le_of_max_le_right hi), one_mul]
  inv_mem' := by
    rintro g ⟨k, hk⟩
    exact ⟨k, fun i hi ↦ by rw [Pi.inv_apply, hk i hi, inv_one]⟩

/-- [The finite subgroup of the flips of the first k coordinates](goal). -/
def flipStage (k : ℕ) : Set flipGroup := {g | ∀ i, k ≤ i → g.val i = 1}

theorem finite_flipStage (k : ℕ) : (flipStage k).Finite := by
  refine Set.Finite.of_injOn (f := fun g : flipGroup ↦ fun i : Fin k ↦ g.val i)
    (t := Set.univ) (fun _ _ ↦ Set.mem_univ _) (fun g hg h hh hgh ↦ ?_) Set.finite_univ
  refine Subtype.ext (funext fun i ↦ ?_)
  by_cases hi : i < k
  · exact congrFun hgh ⟨i, hi⟩
  · rw [hg i (not_lt.mp hi), hh i (not_lt.mp hi)]

theorem flipStage_mono {k l : ℕ} (h : k ≤ l) : flipStage k ⊆ flipStage l :=
  fun _ hg i hi ↦ hg i (h.trans hi)

theorem exists_mem_flipStage (g : flipGroup) : ∃ k, g ∈ flipStage k := g.property

instance : Countable flipGroup := by
  refine Set.countable_univ_iff.mp ?_
  have h1 : (Set.univ : Set flipGroup) = ⋃ k, flipStage k := by
    ext g
    simpa using exists_mem_flipStage g
  rw [h1]
  exact Set.countable_iUnion fun k ↦ (finite_flipStage k).countable

theorem flip_smul_apply (g : flipGroup) (x : ℕ → Bool) (i : ℕ) : (g • x) i = g.val i (x i) := rfl

instance : MeasurableConstSMul flipGroup (ℕ → Bool) :=
  ⟨fun g ↦ measurable_pi_lambda _ fun i ↦
    (measurable_of_countable (g.val i)).comp (measurable_pi_apply i)⟩

instance : SMulInvariantMeasure flipGroup (ℕ → Bool) (Measure.infinitePi fun _ : ℕ ↦ fairCoin) := by
  refine ⟨fun g s hs ↦ ?_⟩
  have h1 : MeasurePreserving (fun x : ℕ → Bool ↦ g • x) (Measure.infinitePi fun _ : ℕ ↦ fairCoin)
      (Measure.infinitePi fun _ : ℕ ↦ fairCoin) := by
    refine ⟨measurable_const_smul g, ?_⟩
    have h2 := Measure.infinitePi_map_pi (fun _ : ℕ ↦ fairCoin)
      (f := fun i ↦ (g.val i : Bool → Bool)) fun _ ↦ measurable_of_countable _
    refine h2.trans ?_
    congr 1
    funext i
    exact (measurePreserving_perm_fairCoin (g.val i)).map_eq
  exact h1.measure_preimage hs.nullMeasurableSet

/-- [The orbit equivalence relation of the flips is eventual equality](goal). -/
theorem orbitPair_flipGroup_iff (x y : ℕ → Bool) :
    OrbitPair flipGroup x y ↔ ∃ N : ℕ, ∀ n, N ≤ n → x n = y n := by
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨k, hk⟩ := g.property
    exact ⟨k, fun n hn ↦ by rw [flip_smul_apply, hk n hn, Equiv.Perm.one_apply]⟩
  · rintro ⟨N, hN⟩
    refine ⟨⟨fun i ↦ Equiv.swap (x i) (y i), N, fun i hi ↦ ?_⟩, funext fun i ↦ ?_⟩
    · change Equiv.swap (x i) (y i) = 1
      rw [hN i hi, Equiv.swap_self]
      rfl
    · exact Equiv.swap_apply_left _ _

/-! ### The functions that depend on finitely many coordinates -/

/-- [The functions to {1, −1} that depend on the first k coordinates](goal). -/
def cylinderSignStage (k : ℕ) : Subgroup ((ℕ → Bool) → ℤˣ) where
  carrier := {n | ∀ x y : ℕ → Bool, (∀ i, i < k → x i = y i) → n x = n y}
  one_mem' := fun _ _ _ ↦ rfl
  mul_mem' := fun hn hm x y h ↦ by rw [Pi.mul_apply, Pi.mul_apply, hn x y h, hm x y h]
  inv_mem' := fun hn x y h ↦ by rw [Pi.inv_apply, Pi.inv_apply, hn x y h]

theorem cylinderSignStage_mono {k l : ℕ} (h : k ≤ l) :
    cylinderSignStage k ≤ cylinderSignStage l :=
  fun _ hn x y hxy ↦ hn x y fun i hi ↦ hxy i (hi.trans_le h)

theorem finite_cylinderSignStage (k : ℕ) :
    (cylinderSignStage k : Set ((ℕ → Bool) → ℤˣ)).Finite := by
  let e (z : Fin k → Bool) (i : ℕ) : Bool := if hi : i < k then z ⟨i, hi⟩ else false
  refine Set.Finite.of_injOn (f := fun n : (ℕ → Bool) → ℤˣ ↦ fun z ↦ n (e z))
    (t := Set.univ) (fun _ _ ↦ Set.mem_univ _) (fun n hn m hm hnm ↦ ?_) Set.finite_univ
  funext x
  have h1 (i : ℕ) (hi : i < k) : x i = e (fun j ↦ x j) i := by simp only [e, dif_pos hi]
  rw [hn x _ h1, hm x _ h1]
  exact congrFun hnm fun j ↦ x j

/-- [The group of the functions to {1, −1} that depend on finitely many coordinates](goal). -/
def cylinderSignGroup : Subgroup ((ℕ → Bool) → ℤˣ) where
  carrier := {n | ∃ k, n ∈ cylinderSignStage k}
  one_mem' := ⟨0, one_mem _⟩
  mul_mem' := by
    rintro n m ⟨k, hk⟩ ⟨l, hl⟩
    exact ⟨max k l, mul_mem (cylinderSignStage_mono (le_max_left k l) hk)
      (cylinderSignStage_mono (le_max_right k l) hl)⟩
  inv_mem' := by
    rintro n ⟨k, hk⟩
    exact ⟨k, inv_mem hk⟩

instance : Countable cylinderSignGroup := by
  have h1 : (cylinderSignGroup : Set ((ℕ → Bool) → ℤˣ)) =
      ⋃ k, (cylinderSignStage k : Set ((ℕ → Bool) → ℤˣ)) := by
    ext n
    simp only [Set.mem_iUnion]
    rfl
  exact Set.countable_coe_iff.mpr
    (h1 ▸ Set.countable_iUnion fun k ↦ (finite_cylinderSignStage k).countable)

theorem comp_smul_mem_cylinderSignStage (g : flipGroup) {k : ℕ} {n : (ℕ → Bool) → ℤˣ}
    (hn : n ∈ cylinderSignStage k) : (fun x ↦ n (g • x)) ∈ cylinderSignStage k :=
  fun x y h ↦ hn _ _ fun i hi ↦ by rw [flip_smul_apply, flip_smul_apply, h i hi]

/-- [The action of the flips on the functions that depend on finitely many coordinates](goal). -/
def flipAct : flipGroup →* MulAut cylinderSignGroup where
  toFun g :=
    { toFun := fun n ↦ ⟨fun x ↦ n.val (g⁻¹ • x),
        n.property.imp fun _ h ↦ comp_smul_mem_cylinderSignStage g⁻¹ h⟩
      invFun := fun n ↦ ⟨fun x ↦ n.val (g • x),
        n.property.imp fun _ h ↦ comp_smul_mem_cylinderSignStage g h⟩
      left_inv := fun n ↦ Subtype.ext (funext fun x ↦ by
        change n.val (g⁻¹ • g • x) = n.val x
        rw [inv_smul_smul])
      right_inv := fun n ↦ Subtype.ext (funext fun x ↦ by
        change n.val (g • g⁻¹ • x) = n.val x
        rw [smul_inv_smul])
      map_mul' := fun _ _ ↦ rfl }
  map_one' := by
    ext1 n
    refine Subtype.ext (funext fun x ↦ ?_)
    change n.val ((1 : flipGroup)⁻¹ • x) = n.val x
    rw [inv_one, one_smul]
  map_mul' g h := by
    ext1 n
    refine Subtype.ext (funext fun x ↦ ?_)
    change n.val ((g * h)⁻¹ • x) = n.val (h⁻¹ • g⁻¹ • x)
    rw [mul_inv_rev, mul_smul]

open scoped Classical in
/-- [The sign system for eventual equality](goal). -/
noncomputable def flipSignSystem : SignSystem flipGroup (ℕ → Bool) cylinderSignGroup where
  sign := cylinderSignGroup.subtype
  act := flipAct
  sign_act _ _ _ := rfl
  isPiSystem n m := by
    obtain ⟨k, hk⟩ := n.property
    obtain ⟨l, hl⟩ := m.property
    have hk' := cylinderSignStage_mono (le_max_left k l) hk
    have hl' := cylinderSignStage_mono (le_max_right k l) hl
    refine ⟨⟨fun x ↦ if n.val x = 1 ∧ m.val x = 1 then 1 else -1, max k l, fun x y h ↦ ?_⟩, ?_⟩
    · simp only [hk' x y h, hl' x y h]
    · ext x
      change (if n.val x = 1 ∧ m.val x = 1 then (1 : ℤˣ) else -1) = 1 ↔ n.val x = 1 ∧ m.val x = 1
      split_ifs with h
      · simp [h]
      · simp only [h, iff_false]
        decide
  generateFrom_eq := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · refine iSup_le fun i ↦ ?_
      rw [← measurable_iff_comap_le]
      let _ : MeasurableSpace (ℕ → Bool) := MeasurableSpace.generateFrom
        (Set.range fun n : cylinderSignGroup ↦ {x | cylinderSignGroup.subtype n x = 1})
      refine measurable_to_bool ?_
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨⟨fun x ↦ if x i = true then 1 else -1, i + 1, fun x y h ↦ ?_⟩, ?_⟩
      · simp only [h i (Nat.lt_succ_self i)]
      · ext x
        change (if x i = true then (1 : ℤˣ) else -1) = 1 ↔ x i = true
        split_ifs with h
        · simp [h]
        · simp only [h]
          decide
    · rintro _ ⟨n, rfl⟩
      obtain ⟨k, hk⟩ := n.property
      -- the function factors through the first k coordinates
      let e (z : Fin k → Bool) (i : ℕ) : Bool := if hi : i < k then z ⟨i, hi⟩ else false
      have h1 : {x | cylinderSignGroup.subtype n x = 1} =
          (fun (x : ℕ → Bool) (j : Fin k) ↦ x j) ⁻¹' {z | n.val (e z) = 1} := by
        ext x
        have h2 : n.val x = n.val (e fun j ↦ x j) := hk _ _ fun i hi ↦ by
          simp only [e, dif_pos hi]
        change n.val x = 1 ↔ n.val (e fun j ↦ x j) = 1
        rw [h2]
      change MeasurableSet {x | cylinderSignGroup.subtype n x = 1}
      rw [h1]
      exact measurableSet_preimage (by fun_prop) (Set.toFinite _).measurableSet

/-! ### Local finiteness -/

/-- [The finite subgroup of the pairs (n, g) in which n depends on the first k coordinates and g
moves only these](goal). -/
def flipSemidirectStage (k : ℕ) : Subgroup (cylinderSignGroup ⋊[flipAct] flipGroup) where
  carrier := {p | p.left.val ∈ cylinderSignStage k ∧ p.right ∈ flipStage k}
  one_mem' := ⟨one_mem _, fun _ _ ↦ rfl⟩
  mul_mem' := by
    rintro p q ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨mul_mem h1 (comp_smul_mem_cylinderSignStage p.right⁻¹ h3), fun i hi ↦ ?_⟩
    change p.right.val i * q.right.val i = 1
    rw [h2 i hi, h4 i hi, one_mul]
  inv_mem' := by
    rintro p ⟨h1, h2⟩
    refine ⟨comp_smul_mem_cylinderSignStage p.right⁻¹⁻¹ (inv_mem h1), fun i hi ↦ ?_⟩
    change (p.right.val i)⁻¹ = 1
    rw [h2 i hi, inv_one]

theorem finite_flipSemidirectStage (k : ℕ) : Finite (flipSemidirectStage k) := by
  refine Set.finite_coe_iff.mpr ?_
  refine Set.Finite.of_injOn (f := fun p ↦ (p.left.val, p.right))
    (t := (cylinderSignStage k : Set ((ℕ → Bool) → ℤˣ)) ×ˢ flipStage k) (fun p hp ↦ hp)
    (fun p _ q _ hpq ↦ ?_) ((finite_cylinderSignStage k).prod (finite_flipStage k))
  exact SemidirectProduct.ext (Subtype.ext (congrArg Prod.fst hpq)) (congrArg Prod.snd hpq)

/-- [Every finite subset of the semidirect product lies in a finite subgroup](goal). -/
theorem exists_finite_subgroup_flipSemidirect
    (Q : Finset (cylinderSignGroup ⋊[flipAct] flipGroup)) :
    ∃ F : Subgroup (cylinderSignGroup ⋊[flipAct] flipGroup), Finite F ∧ ∀ g ∈ Q, g ∈ F := by
  have h1 (p : cylinderSignGroup ⋊[flipAct] flipGroup) : ∃ k, p ∈ flipSemidirectStage k := by
    obtain ⟨k, hk⟩ := p.left.property
    obtain ⟨l, hl⟩ := exists_mem_flipStage p.right
    exact ⟨max k l, cylinderSignStage_mono (le_max_left k l) hk,
      flipStage_mono (le_max_right k l) hl⟩
  choose k hk using h1
  refine ⟨flipSemidirectStage (Q.sup k), finite_flipSemidirectStage _, fun p hp ↦ ?_⟩
  have h2 : k p ≤ Q.sup k := Finset.le_sup hp
  exact ⟨cylinderSignStage_mono h2 (hk p).1, flipStage_mono h2 (hk p).2⟩

instance (φ : flipGroup →* MulAut cylinderSignGroup) :
    Countable (cylinderSignGroup ⋊[φ] flipGroup) :=
  SemidirectProduct.equivProd.injective.countable

end Toolkit.Foundations.Operator.UnitaryCocycles
