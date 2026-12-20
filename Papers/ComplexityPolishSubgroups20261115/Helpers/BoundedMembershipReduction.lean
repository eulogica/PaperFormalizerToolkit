module

public import Papers.ComplexityPolishSubgroups20261115.CountableStructureCodes

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.MembershipCode

/-- A Borel assignment of raw pointed codes that recognizes equivalence by collapse
gives a Borel reduction to the orbit relation on the actual bounded code class. -/
theorem borelReducible_boundedOrbit_of_rawCodes
    {X : Type*} [MeasurableSpace X] (E : X → X → Prop) (α : CountableOrdinal)
    (f : X → MembershipCode) (hf : Measurable f)
    (hValid : ∀ x, (f x).RawValid α)
    (hCollapse : ∀ x y, E x y ↔
      relationCollapse (hValid x).wellFounded (f x).root =
        relationCollapse (hValid y).wellFounded (f y).root) :
    BorelReducible E (fun c d : BoundedCode α ↦ ∃ σ : Equiv.Perm ℕ, σ • c = d) := by
  let g : X → BoundedCode α := fun x ↦ ⟨normalize α (f x), normalize_valid (hValid x)⟩
  have hg : Measurable g := ((measurable_normalize α).comp hf).subtype_mk
  refine ⟨g, hg, fun x y ↦ (hCollapse x y).trans ?_⟩
  exact ((boundedOrbit_iff_languageIso (g x) (g y)).trans
    (normalize_languageIso_iff (hValid x) (hValid y))).symm

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.MembershipCode
