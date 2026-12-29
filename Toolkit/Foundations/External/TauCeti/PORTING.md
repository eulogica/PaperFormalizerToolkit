# Files from Tau Ceti

Source: https://github.com/TauCetiProject/TauCeti at commit
a6027b1d24fcb935c53bd5b50d11b40991cda418, Apache License 2.0. The copyright notices are kept, and the
licence is in LICENSE.txt. The source uses a later version of Lean and Mathlib; the files here compile
with Lean 4.33.0 and Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.

The files keep their paths below the folder `TauCeti` of the source:

- `Data/Setoid/Basic.lean`, `Data/Vector/Basic.lean`
- `MeasureTheory/Constructions/Polish/Analytic.lean`
- `SetTheory/Descriptive/BorelColoring.lean`, `GSGraph.lean`, `GZeroDichotomy.lean`
- `SetTheory/Descriptive/SmallFamily/Basic.lean`, `SmallFamily/WitnessExtension.lean`
- `Topology/Baire/KuratowskiUlam.lean`, `Topology/Instances/CantorSpace.lean`

They prove the Kuratowski–Ulam theorem and the G₀ dichotomy of Kechris, Solecki and Todorcevic. The
toolkit uses them for the category quantifiers and for the Lusin–Novikov and Feldman–Moore theorems.

Changes to the source:

- The imports name the modules of this repository.
- `Data/Setoid/Basic.lean` imports `Mathlib.Data.Rel` and `Mathlib.Data.Setoid.Basic`.
- `Topology/Instances/CantorSpace.lean` uses `measurable_pi_iff.mpr`, and it gives the function in one
  application of `continuous_of_discreteTopology`.
- `SetTheory/Descriptive/GZeroDichotomy.lean` uses `if_pos`, `if_neg` and `dif_pos`, the names in this
  version of Mathlib.
