module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelRankExistence

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.FractionalOrdinal

open Set Order
open scoped Ordinal

/-- The realization set `ℐ_Z` consists of all whole and half indices
and the upper-half indices with base zero or a limit. -/
def realizationIndexZ : Set FractionalOrdinal :=
  {ξ | (∃ a : CountableOrdinal, ξ = whole a ∨ ξ = half a) ∨
    ∃ a : CountableOrdinal, (a.val = 0 ∨ IsSuccLimit a.val) ∧ ξ = upper a}

/-- The realization set `ℐ_B` omits the positive limit whole indices
from the least-index scale. -/
def realizationIndexB : Set FractionalOrdinal :=
  {ξ | IsDeltaIndex ξ} \ {ξ | ∃ a : CountableOrdinal, IsSuccLimit a.val ∧ ξ = whole a}

end Papers.ComplexityPolishSubgroups20261115.FractionalOrdinal
