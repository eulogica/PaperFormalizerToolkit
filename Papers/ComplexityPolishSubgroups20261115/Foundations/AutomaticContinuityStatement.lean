module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BaireMeasurableMap
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# The precise statement of Kechris Theorem 9.10

This module defines the proposition for a source/type-correspondence check. It neither proves
nor assumes that proposition. The independently verified published source is Kechris, Classical
Descriptive Set Theory, Springer1995, Theorem9.10, printed page61 (PDFpage83 of the hashed copy).
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.Literature

open TopologicalSpace

universe u v

/-- The exact automatic-continuity proposition in the reviewed published theorem: the source
is Baire, the target separable, and inverse images of open sets have the property of Baire. -/
def Kechris910Statement : Prop :=
  ∀ (G : Type u) (H : Type v) [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [BaireSpace G] [SeparableSpace H] (f : G →* H),
    BaireMeasurableMap f → Continuous f

set_option pp.explicit true in
#print Kechris910Statement

#print axioms Kechris910Statement

end Papers.ComplexityPolishSubgroups20261115.Literature
