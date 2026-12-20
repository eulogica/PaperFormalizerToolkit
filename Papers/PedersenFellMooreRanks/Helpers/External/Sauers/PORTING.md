# Paper-owned maximal tensor proof port

Source: [SauersML/group-approximation](https://github.com/SauersML/group-approximation),
revision `b4cbab68177c23556f0db49f8a45a431729f6e23`, Apache 2.0.
The complete license, original source hashes, and dependency provenance are preserved.
All fourteen staged Lean files match their Git blob hashes exactly.

The upstream pins are Lean 4.32.0 and Mathlib
`81a5d257c8e410db227a6665ed08f64fea08e997`. The port keeps the Toolkit pins:
Lean 4.33.0 and Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`.

The fifteen paper-owned modules retain the original `GroupApproximation` namespaces.
Imports and public module exposure are adapted. The spatial tensor file is split before
its injectivity section (original line 386), retaining the original declarations and
variable block. Two quotient-star implementation helpers are public because Lean 4.33
does not allow an exposed instance body to use their original private names.
No mathematical hypothesis or conclusion was changed.

The maximal tensor target built successfully (3,052 jobs, exit 0). Imported axiom checks
for its universal property, C*-structure, cross norm, and injective algebraic embedding
report only `propext`, `Classical.choice`, and `Quot.sound`.
Build logs and the actual axiom output are preserved under
`formalization/sauers-port-2026-11-11` in the paper run.
Upstream proof-style warnings are recorded in the build log.

The checked source proves the unital maximal tensor product and universal property.
The separate paper-owned `NonUnitalTensorModel` now supplies the complete nonunital
unitization/closed-span adaptation. Its integrated public API and the existing dependent
product proofs build; the two former nonunital source gates have proved replacements with
their original signatures, each using only the standard three axioms. The nonunital
checkpoint and actual imported axiom output are preserved in the same evidence directory.
The paper product Fell-rank proof and independent final correspondence review remain open.
This is a paper-owned import, not a Toolkit library promotion.