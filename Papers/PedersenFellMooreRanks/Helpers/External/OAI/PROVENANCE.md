# Source provenance

The theorem real_character is extracted from openai/math at immutable commit
4eaee87548250b2682affda7d05d947c05554bae, path
lean/OAI/Analysis/PlaneSpectrum/Basic.lean, source lines 424–456.

Source URL: https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/Analysis/PlaneSpectrum/Basic.lean#L424
Full source snapshot SHA-256: DBD906849CCFFF1BFD2137836F75E594452DF8DB521A50882DD2A8E44AB1B40B

The theorem statement and proof body are retained. Only the namespace, module exposure,
and narrow imports are adapted to the paper-owned project at its existing Lean/mathlib pin.
The original broad Mathlib import is replaced by its actual covering-map, local convexity,
and contractibility prerequisites. No statement strengthening or weakening is made.
The copied root Apache-2.0 LICENSE has SHA-256: C95BAE1D1CE0235ECCCD3560B772EC1EFB97F348A79F0FBE0A634F0C2CCEFE2C

The theorem classifies continuous real-line characters. It does not assume or state the
paper's complex finite-coordinate homeomorphism; that construction, compact-open continuity,
inverse continuity, and explicit Hermitian formula are proved locally in
Helpers/ComplexCharacterCoordinates.lean. This is paper-owned reuse, not a Toolkit library promotion.
