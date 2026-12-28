# Robertson scaffold verification - build round 5

The active contract forbids new axioms. The entry headline was an axiom, despite stale documents claiming authorization. Entry sources were archived under {temp}/RobertsonRound5Entry. MooreGroups and CyclicUnitary were restored from the same run's round-4 scaffold; the completed PositiveDefiniteKernel, UnitaryKernelAction, and UnitaryContinuity proofs were preserved. Haar irreducible-separation assembly was restored without an unnecessary completeness assumption on its input space.

Targeted command: lake build Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.MooreGroups. Exit 0, 3041 jobs, twelve sorry warnings, no hard errors or other warnings. All thirteen modules are in the import closure. Source scan: twelve sorry proof bodies, zero axiom commands, zero admit commands. SourceHashes.sha256 records this round's Lean sources. No paper modules, other staging runs, Mathlib umbrella imports, or Mathlib.Tactic umbrella imports occur. No module exceeds 600 lines.

{temp}/RobertsonRound5Audit.lean was executed using lake env lean, exit 0. The four analytic helpers and cyclic-realization assembly use only propext, Classical.choice, and Quot.sound. The same holds for the audited coefficient positivity, finite-index spanning, compact-commutator closure, compact-unitary separation, and topological-characteristicity helpers. The headline still depends on sorryAx and is not a completed theorem. No claim of a full proof is made.

New lowest-layer modules: PositiveDefiniteGeometry (convexity, norm bound, squared-difference estimate) and UnitaryInvariantProjection (orthogonal invariance, projection commutation, coefficient splitting). Their six focused obligations are assigned to two independent fillers. The two CyclicUnitary obligations and four MooreGroups structural obligations remain open and are not reassigned monolithically this round.

Search: the requested Toolkit CLI was attempted and failed with esbuild spawn EPERM. Direct Toolkit/Mathlib searches plus LeanSearch and Loogle found RKHS, matrix positivity, convexity, and orthogonal-projection machinery, but no Moore structure theorem or group pure-coefficient separation theorem. Online DOI and AMS PDF fetches failed. The local primary attachment was re-extracted with pdftotext (pp. 594-597) and p. 597 was rendered and inspected. Theorem 1 and [Tak] are on pp. 594-595; the compact-conjugacy construction is on p. 596; homeomorphic automorphisms are explicit in section 5.3, p. 597.

Primary attachment: {zotero}/storage/7THMHMRZ/Robertson - 1969 - A note on the structure of Moore groups.pdf. SHA256: 8391b37085e385529a8d84c6a299b5e713af90ff6775b7ea60ea867a68d3d988. Extraction: {temp}/RobertsonRound5Source.txt. Render: {temp}/RobertsonRound5P597.png.

## Status on 28 December 2026

The theorem is proved. Lean reports that `Toolkit.Tricks.Topology.isMoore_iff_exists_characteristic_finiteIndex` depends on no axioms other than `propext`, `Classical.choice` and `Quot.sound`. The same holds for `Papers.PedersenFellMooreRanks.robertsonStatement`, which was an axiom until this date and is now deduced from it in `Papers/PedersenFellMooreRanks/T4.lean`.

The proof does not follow Robertson's outline. That a Moore group has a subgroup of finite index with compact commutator closure is proved in `Papers/PedersenFellMooreRanks/Helpers/MooreCompactCommutator.lean` and the modules it imports; the sufficiency of the conditions is proved in `Papers/PedersenFellMooreRanks/Helpers/TakahashiMoore.lean`. `MooreFCWitness.lean` and `MooreGroups.lean` use these modules. `SourceHashes.sha256` still records the round-5 sources.
