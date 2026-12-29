module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchActionClassificationClosedImage
public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchActionClassificationLabels

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.NonarchAction

open FirstOrder Set Filter Topology TopologicalSpace

universe u v

/-- One fixed relation per finite tuple orbit presentation, and one unary
relation per label. -/
inductive ActionRelationSymbol : ℕ → Type
  | orbit {n : ℕ} (tuple : Fin n → ℕ) : ActionRelationSymbol n
  | label (j : ℕ) : ActionRelationSymbol 1

instance actionRelationSymbol_countable (n : ℕ) : Countable (ActionRelationSymbol n) := by
  let encode : ∀ m, ActionRelationSymbol m → (Fin m → ℕ) ⊕ ℕ
    | _, .orbit t => .inl t
    | _, .label j => .inr j
  refine Function.Injective.countable (f := encode n) ?_
  intro a b h
  cases a <;> cases b <;> simp_all [encode]

def actionLanguage : Language.{0, 0} where
  Functions := fun _ ↦ Empty
  Relations := ActionRelationSymbol

private theorem actionCode_relabel_iff (c d : LanguageCode actionLanguage) (σ : Equiv.Perm ℕ) :
    σ • c = d ↔
      ∀ n (r : ActionRelationSymbol n) (t : Fin n → ℕ),
        c.2 n r t = d.2 n r (fun i ↦ σ (t i)) := by
  constructor
  · intro h n r t
    have hCode : LanguageCode.relabel σ c = d := by simpa using h
    have hr := congrArg (fun q : LanguageCode actionLanguage ↦ q.2 n r (fun i ↦ σ (t i))) hCode
    simpa [LanguageCode.relabel] using hr
  · intro h
    apply Prod.ext
    · funext n f
      cases f
    · funext n r t
      rw [LanguageCode.smul_eq_relabel]
      change c.2 n r (fun i ↦ σ.symm (t i)) = d.2 n r t
      simpa only [Equiv.apply_symm_apply] using h n r (fun i ↦ σ.symm (t i))

private theorem fixedTupleOrbit_smul_iff {G : Type u} [Group G] (ρ : G →* Equiv.Perm ℕ)
    {n : ℕ} (s t : Fin n → ℕ) (g : G) :
    (∃ h : G, ∀ i, ρ h (s i) = ρ g (t i)) ↔ (∃ h : G, ∀ i, ρ h (s i) = t i) := by
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨g⁻¹ * h, fun i ↦ (ρ g).injective ?_⟩
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left]
    exact hh i
  · rintro ⟨h, hh⟩
    exact ⟨g * h, fun i ↦ by rw [map_mul, Equiv.Perm.mul_apply, hh]⟩

private theorem bool_eq_of_eq_true_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem measurable_decide_predicate {X : Type*} [MeasurableSpace X] {P : X → Prop}
    [DecidablePred P] (hP : MeasurableSet {x | P x}) : Measurable (fun x ↦ decide (P x)) := by
  apply measurable_to_countable'
  intro b
  cases b with
  | false =>
    change MeasurableSet {x | decide (P x) = false}
    rw [show {x | decide (P x) = false} = {x | P x}ᶜ by ext x; simp]
    exact hP.compl
  | true =>
    change MeasurableSet {x | decide (P x) = true}
    simpa only [decide_eq_true_eq] using hP

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type v} [MulAction G X]

/-- The input point changes only the unary predicates. The tuple-orbit relations
impose the exact closed subgroup of permitted relabelings. -/
noncomputable def actionCode [SecondCountableTopology G]
    (U : ℕ → OpenSubgroup G) (Λ : ℕ → Cosets U → Set X) (x : X) :
    LanguageCode actionLanguage := by
  classical
  refine ⟨fun _ f ↦ Empty.elim f, ?_⟩
  intro n r t
  change ActionRelationSymbol n at r
  cases r with
  | orbit s => exact decide (∃ g : G, ∀ i, cosetRepresentation U g (s i) = t i)
  | label j => exact decide (x ∈ Λ j ((cosetEnumeration U).symm (t 0)))

omit [MulAction G X] in
theorem actionCode_orbit_eq_true [SecondCountableTopology G]
    (U : ℕ → OpenSubgroup G) (Λ : ℕ → Cosets U → Set X) (x : X)
    {n : ℕ} (s t : Fin n → ℕ) :
    (actionCode U Λ x).2 n (.orbit s) t = true ↔
      ∃ g : G, ∀ i, cosetRepresentation U g (s i) = t i := by
  classical
  exact of_eq decide_eq_true_eq

omit [MulAction G X] in
theorem actionCode_label_eq_true [SecondCountableTopology G]
    (U : ℕ → OpenSubgroup G) (Λ : ℕ → Cosets U → Set X) (x : X)
    (j : ℕ) (t : Fin 1 → ℕ) :
    (actionCode U Λ x).2 1 (.label j) t = true ↔
      x ∈ Λ j ((cosetEnumeration U).symm (t 0)) := by
  classical
  exact of_eq decide_eq_true_eq

omit [MulAction G X] in
theorem measurable_actionCode [SecondCountableTopology G] [MeasurableSpace X]
    (U : ℕ → OpenSubgroup G) (Λ : ℕ → Cosets U → Set X) (hΛ : ∀ j q, MeasurableSet (Λ j q)) :
    @Measurable X (LanguageCode actionLanguage) inferInstance (borel _) (actionCode U Λ) := by
  classical
  let I := Σ n : ℕ, ActionRelationSymbol n × (Fin n → ℕ)
  let _ : Countable I := by
    let _ : ∀ n, Countable (Fin n → ℕ) := fun _ ↦ inferInstance
    change Countable (Σ n : ℕ, ActionRelationSymbol n × (Fin n → ℕ))
    infer_instance
  let labels : X → I → Bool := fun x s ↦ (actionCode U Λ x).2 s.1 s.2.1 s.2.2
  let decode : (I → Bool) → LanguageCode actionLanguage := fun z ↦
    ⟨fun _ f ↦ Empty.elim f, fun n r t ↦ z ⟨n, r, t⟩⟩
  have hDecode : Continuous decode :=
    continuous_const.prodMk (continuous_pi fun n ↦
      continuous_pi fun r ↦ continuous_pi fun t ↦ continuous_apply (⟨n, r, t⟩ : I))
  have hLabels : @Measurable X (I → Bool) inferInstance (borel _) labels := by
    rw [← BorelSpace.measurable_eq (α := I → Bool)]
    apply measurable_pi_lambda
    rintro ⟨n, r, t⟩
    cases r with
    | orbit s => exact measurable_const
    | label j =>
      exact measurable_decide_predicate (hΛ j ((cosetEnumeration U).symm (t 0)))
  exact hDecode.borel_measurable.comp hLabels

private theorem decode_cosetRepresentation [SecondCountableTopology G]
    (U : ℕ → OpenSubgroup G) (g : G) (k : ℕ) :
    (cosetEnumeration U).symm (cosetRepresentation U g k) = g • (cosetEnumeration U).symm k := by
  have h := cosetRepresentation_apply U g ((cosetEnumeration U).symm k)
  rw [Equiv.apply_symm_apply] at h
  rw [h, Equiv.symm_apply_apply]

/-- If the labels are equivariant and separate the points, then the orbit relation is the
isomorphism relation of the codes. -/
theorem orbit_iff_actionCode_isomorphic [PolishSpace G]
    (U : ℕ → OpenSubgroup G) (hU : ∀ V ∈ 𝓝 (1 : G), ∃ n, (U n : Set G) ⊆ V)
    (Λ : ℕ → Cosets U → Set X) (hΛ : ∀ j (g : G) q x, g • x ∈ Λ j (g • q) ↔ x ∈ Λ j q)
    (hsep : ∀ x y, (∀ j q, x ∈ Λ j q ↔ y ∈ Λ j q) → x = y)
    (x y : X) :
    (∃ g : G, g • x = y) ↔ StructureIsomorphic (actionCode U Λ x) (actionCode U Λ y) := by
  change _ ↔ Nonempty (@Language.Equiv actionLanguage ℕ ℕ
    (actionCode U Λ x).toStructure (actionCode U Λ y).toStructure)
  rw [← LanguageCode.relabelOrbit_iff_structureEquiv]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨cosetRepresentation U g, (actionCode_relabel_iff _ _ _).mpr ?_⟩
    intro n r t
    apply bool_eq_of_eq_true_iff
    cases r with
    | orbit s =>
      rw [actionCode_orbit_eq_true, actionCode_orbit_eq_true]
      exact (fixedTupleOrbit_smul_iff (cosetRepresentation U) s t g).symm
    | label j =>
      rw [actionCode_label_eq_true, actionCode_label_eq_true, decode_cosetRepresentation]
      exact (hΛ j g ((cosetEnumeration U).symm (t 0)) x).symm
  · rintro ⟨σ, hσ⟩
    have hR := (actionCode_relabel_iff _ _ _).mp hσ
    have hApprox (n : ℕ) : ∃ g : G, ∀ i : Fin n, cosetRepresentation U g i.val = σ i.val := by
      let t : Fin n → ℕ := Fin.val
      have hTrue : (actionCode U Λ x).2 n (.orbit t) t = true :=
        (actionCode_orbit_eq_true U Λ x t t).mpr ⟨1, fun _ ↦ by simp⟩
      have hY : (actionCode U Λ y).2 n (.orbit t) (fun i ↦ σ (t i)) = true :=
        (hR n (.orbit t) t).symm.trans hTrue
      exact (actionCode_orbit_eq_true U Λ y t (fun i ↦ σ (t i))).mp hY
    obtain ⟨g, hg⟩ := mem_closedPermRange_of_initial_segments (cosetRepresentation U)
      (cosetRepresentation_isClosedEmbedding U hU).isClosed_range hApprox
    subst σ
    refine ⟨g, hsep _ _ ?_⟩
    intro j q'
    let q := g⁻¹ • q'
    let t : Fin 1 → ℕ := fun _ ↦ cosetEnumeration U q
    have hLabel : x ∈ Λ j q ↔ y ∈ Λ j (g • q) := by
      have h := hR 1 (.label j) t
      have hIff : (actionCode U Λ x).2 1 (.label j) t = true ↔
          (actionCode U Λ y).2 1 (.label j) (fun i ↦ cosetRepresentation U g (t i)) = true := by
        rw [h]
      rw [actionCode_label_eq_true, actionCode_label_eq_true, decode_cosetRepresentation] at hIff
      simpa only [t, Equiv.symm_apply_apply] using hIff
    have hEquiv := hΛ j g q x
    have hFix : g • q = q' := smul_inv_smul g _
    simpa only [hFix] using hEquiv.trans hLabel

/-- Every continuous action of a non-Archimedean Polish group on a Polish
space has a Borel reduction to isomorphism of countable structures. -/
theorem countableStructuresClassifiability_of_nonarchimedean_action
    {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [PolishSpace G]
    {X : Type v} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] :
    CountableStructuresClassifiability (fun x y : X ↦ ∃ g : G, g • x = y) := by
  obtain ⟨U, hU⟩ := exists_openSubgroup_sequence (G := G)
  obtain ⟨B, hOpen, hB⟩ := exists_open_basis_sequence X
  exact ⟨actionLanguage, fun _ ↦ inferInstanceAs (Countable Empty), actionRelationSymbol_countable,
    actionCode U fun j ↦ cosetOpenLabel (B j),
    measurable_actionCode U _ fun j q ↦ (isOpen_cosetOpenLabel (hOpen j) q).measurableSet,
    orbit_iff_actionCode_isomorphic U hU _ (fun j ↦ mem_cosetOpenLabel_smul_iff (B j))
      fun _ _ h ↦ eq_of_baseCoset_labels U hU B hB fun n j ↦ h j (baseCoset U n)⟩

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.NonarchAction
