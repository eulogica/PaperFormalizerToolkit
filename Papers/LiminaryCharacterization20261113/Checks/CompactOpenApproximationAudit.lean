module

public import Papers.LiminaryCharacterization20261113.Helpers.CompactOpenOpenSupportApprox

/-!
# Audit for compact-open AF approximation helpers

Check the compact-open basis, indicators, finite step approximation, and support-restricted step
approximation declarations used by the AF realization work.
-/

open Papers.LiminaryCharacterization20261113.Helpers
open Papers.LiminaryCharacterization20261113.Helpers.ContinuousField

#check exists_compact_open_nhds
#check compactOpen_disjointRefinement
#check exists_compact_open_between_compact_and_open
#check complexification
#check compactOpenIndicator
#check compactOpenIndicatorComplex
#check exists_compactOpen_stepApprox_of_supported
#check exists_compactOpen_stepApprox_of_vanishing_off_open

#print axioms exists_compact_open_nhds
#print axioms compactOpen_disjointRefinement
#print axioms exists_compact_open_between_compact_and_open
#print axioms complexification
#print axioms compactOpenIndicator
#print axioms compactOpenIndicatorComplex
#print axioms exists_compactOpen_stepApprox_of_supported
#print axioms exists_compactOpen_stepApprox_of_vanishing_off_open
