# Pedersen–Fell SetTheory module split plan

Status: approved planning only; no module moves or code changes have been made.

## Scope and constraints

The user approved preparing this split plan for the two SetTheory files that exceed the Toolkit module-size limit. This document proposes boundaries only. It does not authorize applying the splits, extracting reusable SetTheory APIs, or promoting additional Toolkit library items. Keep the existing module paths, all 123 paper nodes and theorem statements, and every source-axiom citation and paper-node link unchanged. No paper result may be weakened.

The live files at planning time are:

- Toolkit/Foundations/SetTheory/CorazzaForcing.lean (numbered source runs through line 1670; layout audit recorded 1,668 non-import lines).
- Toolkit/Foundations/SetTheory/ModelInternalRecursion.lean (numbered source runs through line 2177; layout audit recorded 2,177 non-import lines).

Both files currently import the Pedersen-specific Papers.DixmierSpectra260926319v2.Helpers.* layer. Removing those dependencies belongs to the separately approved reusable SetTheory foundations work item documented in doc/proposals/reusable-settheory-foundations-plan.md; it is not part of these module splits.

## Proposed module tree

Keep each current module as a compatibility facade that imports the new child modules. Reopen the existing namespace in each child and retain the public section and declaration names. This keeps fully qualified theorem names and downstream imports stable while splitting the source across compilation units.

### ModelInternalRecursion

Suggested child modules and boundaries in the current source:

| New module | Existing source block | Approximate source lines | Main contents |
| --- | --- | ---: | --- |
| ModelInternalRecursion.PairRankFoundation | Initial declarations through zfcModel_membershipRelation_internallyWellFounded | 1–537 | Pair codes, pair-rank formulas, relation-code predicates, and internal well-foundedness foundations. |
| ModelInternalRecursion.PairContainment | pairContainsCoordinateMapLeft through the pair-containment and double-union results | 538–910 | Pair-coordinate formulas, Separation results, and pair-rank relation consequences. |
| ModelInternalRecursion.NamePairRank | zfcModel_replacementImageWithParameter through zfcModel_namePairRankImage | 911–1300 | Replacement images and the unique rank-pair representation for name pairs. |
| ModelInternalRecursion.NamePairRelation | NamePairRankBelow through zfcModel_namePairRankRelation_internallyWellFounded | 1301–1595 | Name-pair rank relation codes and internal well-foundedness. |
| ModelInternalRecursion.ForcingNameContext | zfcModel_binaryUnion through zfcModel_commonNamePairRelation_internallyWellFounded | 1596–1816 | Closure unions and common name-pair contexts. |
| ModelInternalRecursion.RelationRestriction | relationPairMap through the final formula realization theorem | 1817–2177 | Decoded relations, predecessor sets, graph restriction, and internally well-founded formulas. |

All proposed source blocks are below 600 lines before adding repeated module headers. The facade should import the six child modules in dependency order. Child modules must not import the facade.

### CorazzaForcing

Suggested child modules and boundaries in the current source:

| New module | Existing source block | Approximate source lines | Main contents |
| --- | --- | ---: | --- |
| CorazzaForcing.BooleanAlgebraCore | File start through zfcModel_mBooleanNameCode_iff_closureFunctionCode | 1–252 | Coded graph predicates, the model-complete Boolean algebra interface, positive conditions, and basic name/preorder codes. |
| CorazzaForcing.BooleanNameEntryFormulas | namespace BooleanNameFormula through binaryGraphFormula_realizes | 253–580 | Name entries, domains, unary graphs, atomic-value graphs, and binary graphs. |
| CorazzaForcing.BooleanNameOperationFormulas | membershipTermEntryMap through end BooleanNameFormula | 581–915 | Membership-term and equality/implication formula encodings. |
| CorazzaForcing.BooleanNameZFC | namespace MCompleteBooleanAlgebra through zfcModel_equalityImplication_lookup_isPredecessor | 917–1297 | Separation, Boolean-name values, and predecessor/lookup results. |
| CorazzaForcing.JechRankGraphs | IsJechDefinableRankGraphOn through the last name-pair rank-edge result | 1299–1567 | Formula-defined rank graphs and rank-decreasing name-pair edges. |
| CorazzaForcing.GenericUltrafilters | IsMBooleanGeneric through the end of the file | 1568–1670 | Model-generic ultrafilters and generic contexts. |

All proposed source blocks are below 600 lines before adding repeated module headers. Preserve the current top-level CorazzaForcing namespace and nested namespaces. The CorazzaForcing.lean facade should import the six children in dependency order and retain the current Toolkit.Foundations.SetTheory.CorazzaForcing import path.

## Dependency and compatibility rules

1. Split ModelInternalRecursion first, then split CorazzaForcing, because CorazzaForcing imports the former.
2. Replicate each file's module header, required imports, @[expose] public section, universe declarations, open declarations, and namespace openings in each child where they are needed. Keep declarations public with their current fully qualified names.
3. Build an acyclic import graph. Child modules may import preceding children; no child may import its compatibility facade.
4. Keep original facade paths so existing imports continue to work. Do not rename theorem declarations, alter their types or proof terms, or change statement registry hashes except where the Toolkit's generated metadata explicitly hashes module text.
5. Preserve all 123 paper-node IDs and statement hashes. Preserve every source-axiom record's bibliography key, pinpoint locator, cited paper node, and actual-use status. After implementation, refresh only hashes and module-path metadata that necessarily changed and validate the ledger against the declarations that actually use the axioms.

## Verification required before applying any future split

- Confirm each new module has fewer than 600 non-import lines and a valid module header/topic.
- Run Lean diagnostics on each child and both compatibility facades; then run the complete Toolkit build and layout audit.
- Compare all declaration names and elaborated types with the pre-split version, including the declarations in the source-axiom ledger.
- Recheck the 123-node paper coverage and the actual source-axiom dependency ledger; no axiom may lack a bibliography source, precise source location, and cited paper node.
- Confirm the change contains only a semantics-preserving file split and import facades. Do not apply any promotion, generic SetTheory extraction, or paper-statement edit as part of that change.

## Current related planning

The approved Operator and SetTheory taxonomy topics are already recorded in doc/taxonomy.json, and their current module paths are preserved. The separate reusable SetTheory foundations work item is planned in doc/proposals/reusable-settheory-foundations-plan.md. This split plan completes the third approved planning item. Applying any of the code changes described above remains a distinct future action.
