module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.FriedmanBinaryRelationLanguage
public import Papers.ComplexityPolishSubgroups20261115.Helpers.FriedmanBinaryRelationMarkers

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.FriedmanBinaryRelation

open FirstOrder Set Function

variable {L : Language.{0, 0}}

private def PreservesCoordinates (σ : Equiv.Perm ℕ) (c d : LanguageCode L) : Prop :=
  (∀ n (f : L.Functions n) (t : Fin n → ℕ),
    σ (c.1 n f t) = d.1 n f (fun i ↦ σ (t i))) ∧
  (∀ n (r : L.Relations n) (t : Fin n → ℕ),
    c.2 n r t = d.2 n r (fun i ↦ σ (t i)))

private theorem structureIsomorphic_iff_coordinates (c d : LanguageCode L) :
    StructureIsomorphic c d ↔ ∃ σ, PreservesCoordinates σ c d := by
  change Nonempty (@Language.Equiv L ℕ ℕ c.toStructure d.toStructure) ↔ _
  rw [← LanguageCode.relabelOrbit_iff_structureEquiv]
  constructor
  · rintro ⟨σ, hσ⟩
    have hCode : LanguageCode.relabel σ c = d := by simpa using hσ
    refine ⟨σ, ?_, ?_⟩
    · intro n f t
      have h := congrArg (fun q : LanguageCode L ↦ q.1 n f (fun i ↦ σ (t i))) hCode
      simpa [LanguageCode.relabel] using h
    · intro n r t
      have h := congrArg (fun q : LanguageCode L ↦ q.2 n r (fun i ↦ σ (t i))) hCode
      simpa [LanguageCode.relabel] using h
  · rintro ⟨σ, hFn, hRel⟩
    refine ⟨σ, ?_⟩
    rw [LanguageCode.smul_eq_relabel]
    apply Prod.ext
    · funext n f t
      change σ (c.1 n f (fun i ↦ σ.symm (t i))) = d.1 n f t
      simpa only [Equiv.apply_symm_apply] using hFn n f (fun i ↦ σ.symm (t i))
    · funext n r t
      change c.2 n r (fun i ↦ σ.symm (t i)) = d.2 n r t
      simpa only [Equiv.apply_symm_apply] using hRel n r (fun i ↦ σ.symm (t i))

private theorem bool_eq_of_eq_true_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem vertexPerm_preserves_edges {c d : LanguageCode L} {σ : Equiv.Perm ℕ}
    (h : PreservesCoordinates σ c d) (x y : Vertex L) :
    languageEdges c x y = languageEdges d (vertexPerm σ x) (vertexPerm σ y) := by
  have hTupleArg (s t : Tuple L) (i : Fin t.1.1) :
      languageEdges c (tuple s) (argument t i) =
        languageEdges d (vertexPerm σ (tuple s)) (vertexPerm σ (argument t i)) := by
    apply bool_eq_of_eq_true_iff
    simp only [vertexPerm_tuple, vertexPerm_argument]
    rw [languageEdges_tuple_argument_eq_true c s t i,
      languageEdges_tuple_argument_eq_true d (tuplePerm σ s) (tuplePerm σ t) i]
    exact (tuplePerm σ).injective.eq_iff.symm
  have hArgElem (t : Tuple L) (i : Fin t.1.1) (k : ℕ) :
      languageEdges c (argument t i) (element k) =
        languageEdges d (vertexPerm σ (argument t i)) (vertexPerm σ (element k)) := by
    apply bool_eq_of_eq_true_iff
    simp only [vertexPerm_argument, vertexPerm_element]
    rw [languageEdges_argument_element_eq_true c t i k,
      languageEdges_argument_element_eq_true d (tuplePerm σ t) i (σ k)]
    change t.2 i = k ↔ σ (t.2 i) = σ k
    exact σ.injective.eq_iff.symm
  have hFnEdge (n : ℕ) (f : L.Functions n) (t : Fin n → ℕ) (k : ℕ) :
      languageEdges c (tuple (functionTuple f t)) (element k) =
        languageEdges d (vertexPerm σ (tuple (functionTuple f t)))
          (vertexPerm σ (element k)) := by
    apply bool_eq_of_eq_true_iff
    change languageEdges c (tuple (functionTuple f t)) (element k) = true ↔
      languageEdges d (tuple (functionTuple f (fun i ↦ σ (t i)))) (element (σ k)) = true
    rw [languageEdges_function_element_eq_true, languageEdges_function_element_eq_true, ← h.1 n f t]
    exact σ.injective.eq_iff.symm
  have hRelEdge (n : ℕ) (r : L.Relations n) (t : Fin n → ℕ) :
      languageEdges c (tuple (relationTuple r t)) truth =
        languageEdges d (vertexPerm σ (tuple (relationTuple r t))) (vertexPerm σ truth) := by
    change languageEdges c (tuple (relationTuple r t)) truth =
      languageEdges d (tuple (relationTuple r (fun i ↦ σ (t i)))) truth
    rw [languageEdges_relation_truth, languageEdges_relation_truth]
    exact h.2 n r t
  rcases x with (i | u) | (⟨⟨n, f | r⟩, t⟩ | ⟨a, k⟩) <;>
    rcases y with (j | v) | (s | ⟨b, l⟩) <;>
    try rfl
  all_goals first | apply hTupleArg | apply hArgElem | apply hFnEdge | apply hRelEdge

private theorem element_injective : Injective (element : ℕ → Vertex L) :=
  fun _ _ h ↦ Sum.inl_injective (Sum.inl_injective h)

private theorem mem_range_element_iff_color (v : Vertex L) :
    v ∈ range (element : ℕ → Vertex L) ↔ colorOf v = colorOf (element (L := L) 0) := by
  rcases v with (n | u) | (t | a) <;> simp [element, colorOf]

private theorem truth_of_color (v : Vertex L)
    (h : colorOf v = colorOf (truth : Vertex L)) : v = truth := by
  rcases v with (n | u) | (t | a) <;> simp [colorOf] at h
  cases u
  rfl

private theorem tuple_of_color (s : Tuple L) (v : Vertex L)
    (h : colorOf v = colorOf (tuple s)) :
    ∃ t : Tuple L, v = tuple t ∧ t.1 = s.1 := by
  rcases v with (n | u) | (t | a) <;> simp [colorOf] at h
  exact ⟨t, rfl, h⟩

private theorem argument_of_color (s : Tuple L) (i : Fin s.1.1) (v : Vertex L)
    (h : colorOf v = colorOf (argument s i)) :
    ∃ a : Argument L, v = argument a.1 a.2 ∧ a.2.val = i.val := by
  rcases v with (n | u) | (t | a) <;> simp [colorOf] at h
  exact ⟨a, rfl, h⟩

/-- Colored edge isomorphisms recover exactly the original structures. -/
theorem colored_isomorphic_iff (c d : LanguageCode L) :
    (∃ e : Equiv.Perm (Vertex L), (∀ v, colorOf v = colorOf (e v)) ∧
      ∀ x y, languageEdges c x y = languageEdges d (e x) (e y)) ↔
      StructureIsomorphic c d := by
  rw [structureIsomorphic_iff_coordinates]
  constructor
  · rintro ⟨e, hColor, hEdge⟩
    have hRange (v : Vertex L) : v ∈ range (element : ℕ → Vertex L) ↔
        e v ∈ range (element : ℕ → Vertex L) := by
      rw [mem_range_element_iff_color, mem_range_element_iff_color, hColor v]
    let σ := restrictRange element element_injective e hRange
    have hElement (n : ℕ) : e (element n) = element (σ n) :=
      (restrictRange_apply element element_injective e hRange n).symm
    have hTruth : e truth = truth := truth_of_color _ (hColor truth).symm
    have hTuple (s : Tuple L) : e (tuple s) = tuple (tuplePerm σ s) := by
      obtain ⟨t, hEt, hSymbol⟩ := tuple_of_color s (e (tuple s)) (hColor (tuple s)).symm
      rcases s with ⟨symbol, u⟩
      rcases t with ⟨other, v⟩
      change other = symbol at hSymbol
      subst other
      have hCoords (i : Fin symbol.1) : v i = σ (u i) := by
        obtain ⟨⟨q, j⟩, hArg, hPos⟩ :=
          argument_of_color ⟨symbol, u⟩ i _ (hColor (argument ⟨symbol, u⟩ i)).symm
        have hHit := hEdge (tuple ⟨symbol, u⟩) (argument ⟨symbol, u⟩ i)
        have hOrig : languageEdges c (tuple ⟨symbol, u⟩) (argument ⟨symbol, u⟩ i) = true :=
          (languageEdges_tuple_argument_eq_true c _ _ i).mpr rfl
        rw [hOrig, hEt, hArg] at hHit
        have hQ : (⟨symbol, v⟩ : Tuple L) = q :=
          (languageEdges_tuple_argument_eq_true d ⟨symbol, v⟩ q j).mp hHit.symm
        subst q
        have hji : j = i := Fin.ext hPos
        subst j
        have hVal := hEdge (argument ⟨symbol, u⟩ i) (element (u i))
        have hOrigVal : languageEdges c (argument ⟨symbol, u⟩ i) (element (u i)) = true :=
          (languageEdges_argument_element_eq_true c ⟨symbol, u⟩ i _).mpr rfl
        rw [hOrigVal, hArg, hElement] at hVal
        exact (languageEdges_argument_element_eq_true d ⟨symbol, v⟩ i _).mp hVal.symm
      have hFiber : (⟨symbol, v⟩ : Tuple L) = tuplePerm σ ⟨symbol, u⟩ :=
        congrArg (Sigma.mk symbol) (funext hCoords)
      exact hEt.trans (congrArg tuple hFiber)
    refine ⟨σ, ?_, ?_⟩
    · intro n f t
      have h := hEdge (tuple (functionTuple f t)) (element (c.1 n f t))
      have hOrig : languageEdges c (tuple (functionTuple f t)) (element (c.1 n f t)) = true :=
        (languageEdges_function_element_eq_true c f t _).mpr rfl
      rw [hOrig, hTuple, hElement] at h
      exact ((languageEdges_function_element_eq_true d f (fun i ↦ σ (t i)) _).mp h.symm).symm
    · intro n r t
      have h := hEdge (tuple (relationTuple r t)) truth
      rw [hTuple, hTruth] at h
      change languageEdges c (tuple (relationTuple r t)) truth =
        languageEdges d (tuple (relationTuple r (fun i ↦ σ (t i)))) truth at h
      simpa only [languageEdges_relation_truth] using h
  · rintro ⟨σ, h⟩
    exact ⟨vertexPerm σ, colorOf_vertexPerm σ, vertexPerm_preserves_edges h⟩

/-- A first-order code on ℕ is sent to a binary relation on ℕ. The vertex
enumeration and the color labels depend only on the language. -/
noncomputable def encodeLanguage (hFunctions : ∀ n, Countable (L.Functions n))
    (hRelations : ∀ n, Countable (L.Relations n)) (c : LanguageCode L) : BinaryRelationCode :=
  reindex (vertexEnumeration hFunctions hRelations)
    (withMarkers (colorEmbedding hFunctions hRelations ∘ colorOf) (languageEdges c))

theorem continuous_encodeLanguage (hFunctions : ∀ n, Countable (L.Functions n))
    (hRelations : ∀ n, Countable (L.Relations n)) :
    Continuous (encodeLanguage hFunctions hRelations) :=
  continuous_reindex _ _ (continuous_withMarkers_of_coordinates _ _ continuous_languageEdges_coordinate)

theorem encodeLanguage_isomorphic_iff (hFunctions : ∀ n, Countable (L.Functions n))
    (hRelations : ∀ n, Countable (L.Relations n)) (c d : LanguageCode L) :
    BinaryRelationIsomorphic (encodeLanguage hFunctions hRelations c)
      (encodeLanguage hFunctions hRelations d) ↔ StructureIsomorphic c d := by
  rw [encodeLanguage, encodeLanguage, binaryRelationIsomorphic_reindex_iff,
    withMarkers_isomorphic_iff _ _ _ (languageEdges_loopless c) (languageEdges_loopless d),
    ← colored_isomorphic_iff]
  simp only [Function.comp_apply, (colorEmbedding hFunctions hRelations).injective.eq_iff]

/-- Isomorphism of structures on ℕ in any countable first-order language
continuously reduces to isomorphism of binary relations on ℕ. -/
theorem borelReducible_structureIsomorphic_binaryRelationIsomorphic
    (hFunctions : ∀ n, Countable (L.Functions n))
    (hRelations : ∀ n, Countable (L.Relations n)) :
    @BorelReducible (LanguageCode L) BinaryRelationCode (borel (LanguageCode L)) inferInstance
      StructureIsomorphic BinaryRelationIsomorphic := by
  let : MeasurableSpace (LanguageCode L) := borel _
  let : BorelSpace (LanguageCode L) := ⟨rfl⟩
  exact ⟨encodeLanguage hFunctions hRelations,
    (continuous_encodeLanguage hFunctions hRelations).measurable,
    fun c d ↦ (encodeLanguage_isomorphic_iff hFunctions hRelations c d).symm⟩

theorem borelReducible_binaryRelationIsomorphic_of_classifiability {X : Type*}
    [MeasurableSpace X] {E : X → X → Prop} (h : CountableStructuresClassifiability E) :
    BorelReducible E BinaryRelationIsomorphic := by
  obtain ⟨L, hFunctions, hRelations, f, hf, hEq⟩ := h
  let : MeasurableSpace (LanguageCode L) := borel _
  obtain ⟨g, hg, hG⟩ := borelReducible_structureIsomorphic_binaryRelationIsomorphic
    hFunctions hRelations
  exact ⟨g ∘ f, hg.comp hf, fun x y ↦ (hEq x y).trans (hG (f x) (f y))⟩

/-- Apply the source theorem to the binary-relation reduction obtained from
the original countable-structure classifier. -/
theorem borelReducible_boundedOrbit_of_classifiability
    (friedman : FriedmanBoundednessStatement.{u})
    {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : X → X → Prop) (hEquiv : Equivalence E)
    (hBorel : MeasurableSet {p : X × X | E p.1 p.2})
    (h : CountableStructuresClassifiability E) :
    ∃ a : CountableOrdinal,
      BorelReducible E (fun c d : MembershipCode.BoundedCode (MembershipCode.friedmanRank a) ↦
        ∃ σ : Equiv.Perm ℕ, σ • c = d) :=
  borelReducible_boundedOrbit_of_friedmanBoundedness friedman E hEquiv hBorel
    (borelReducible_binaryRelationIsomorphic_of_classifiability h)

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.FriedmanBinaryRelation
