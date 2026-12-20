# SetTheory foundations work item and module split plan

**Status:** planning only. The Toolkit owner authorized preparing this reusable foundations work and the module split plan. No declaration extraction, module move, Lean file edit, or source axiom change is included in this authorization.

## Separate reusable SetTheory foundations work item

### Objective

Remove the dependency from reusable `Toolkit.Foundations.SetTheory` modules to paper-specific helper modules by extracting their generic model-theory and forcing interfaces into the Toolkit. Keep the paper-facing names usable through compatibility imports or aliases, and preserve every source-axiom link.

### Current dependency boundary

- `Toolkit/Foundations/SetTheory/CorazzaForcing.lean` imports `Papers.DixmierSpectra260926319v2.Helpers.ForcingSemantics` and `Papers.DixmierSpectra260926319v2.Helpers.ModelTheoryZF`.
- `Toolkit/Foundations/SetTheory/ModelInternalRecursion.lean` imports `Papers.DixmierSpectra260926319v2.Helpers.ForcingSemantics`.
- `Helpers/MembershipModel.lean` owns the membership language, membership structure, and membership realization interface in the paper namespace. `Helpers/ModelTheoryZF.lean` extends it with the semantic ZFC structure and `ZFCModel`. `Helpers/ForcingSemantics.lean` contains generic model-relative forcing, formula, name, and Boolean-valued interfaces.

### Proposed work sequence

1. Inventory declarations used by the Toolkit modules and their transitive dependencies. Record each declaration's current module, target Toolkit module, consumers, and whether the paper helper needs a compatibility alias.
2. Extract the generic membership-language and membership-model interface into `Toolkit.Foundations.SetTheory.Membership`.
3. Extract the semantic ZFC predicates and model structure into `Toolkit.Foundations.SetTheory.ZFCModel` (or a more precise child module if the dependency inventory supports it).
4. Extract only reusable forcing and formula infrastructure into small `Toolkit.Foundations.SetTheory` modules. Keep paper-specific constructions and results in `Papers.DixmierSpectra260926319v2.Helpers`.
5. Turn the three paper helper files into compatibility layers where needed, preserving existing fully qualified names and theorem statements without duplicate axioms.
6. Replace the Toolkit-to-Papers imports with Toolkit foundation imports, then update umbrella imports and module headers. Keep dependency direction from Toolkit foundations to Mathlib and from papers to Toolkit.

### Source-axiom and paper-certificate constraints

- Keep `corazza_ch3_proposition11` in `Toolkit.Foundations.SetTheory.CorazzaForcing.lean`, with its declaration, type, and source annotation unchanged. Leave its exact bibliography entry, pinpoint location, cited paper node, dependent proof records, and repository-search record in the existing source-axiom ledger.
- Do not copy this axiom into a new leaf module or create a second declaration for it. If later implementation requires changing its module path, update the source-axiom ledger and all import/use references as one reviewed change, with the source and paper-node links unchanged.
- Add no new axiom unless it is tied to a bibliography source, a precise source location, a cited paper node, and a search showing that a corresponding Lean repository is unavailable. Keep a final ledger of every such axiom consumed by the certificate.
- Preserve all paper-node IDs and theorem/lemma statements. Do not replace a result with a weaker interface or an extra premise to make extraction easier.

### Completion checks for the later implementation

- No `Toolkit.*` module imports a `Papers.*` module.
- Existing paper helper import paths remain usable, and their public theorem statements and paper-node mappings remain unchanged.
- The source-axiom inventory is unchanged except for explicitly reviewed metadata-only module-path updates; no duplicate, undocumented, or unlinked axiom is introduced.
- Toolkit and paper builds, axiom inspection, sorry/admit scan, strict module-header/import/layout checks, and certificate export all pass.

## Large-module split plan

The line spans below refer to the current files and are planning boundaries, not edits. Split at declaration and namespace boundaries, preserve declaration names and order, and keep every resulting module under 600 non-import lines. The original paths remain compatibility import modules.

### `CorazzaForcing.lean` (1,668 non-import lines)

| Current content | Approx. lines | Proposed module |
|---|---:|---|
| Coded graphs, complete Boolean algebra interface, positive conditions, and Boolean-name code | 24–251 (228) | `Toolkit/Foundations/SetTheory/CorazzaForcing/BooleanNameCore.lean` |
| Boolean-name entry, domain, unary/binary graph, and atomic-value formulas | 253–580 (328) | `Toolkit/Foundations/SetTheory/CorazzaForcing/NameEntryAndGraphFormulas.lean` |
| Membership-term and equality-implication formulas | 581–915 (335) | `Toolkit/Foundations/SetTheory/CorazzaForcing/NameTermFormulas.lean` |
| Boolean subset/supremum/infimum constructions and lookup lemmas | 917–1297 (381) | `Toolkit/Foundations/SetTheory/CorazzaForcing/BooleanValueOperations.lean` |
| Jech-definable rank graph and name-pair edge results | 1301–1569 (269) | `Toolkit/Foundations/SetTheory/CorazzaForcing/NameRankGraph.lean` |
| Keep the generic-ultrafilter tail, including `corazza_ch3_proposition11`, in the original `CorazzaForcing.lean` (1571–1669; about 99 lines). Make that file import the preceding leaves and serve as the compatibility barrel/source-axiom home. |

The two `BooleanNameFormula` spans need their own balanced namespace wrappers in their respective files. Retain the existing theorem names and source-gate type verbatim; do not move, duplicate, or restate the source axiom.

### `ModelInternalRecursion.lean` (2,177 non-import lines)

| Current content | Approx. lines | Proposed module |
|---|---:|---|
| Product/Kuratowski-pair and membership-edge coding | 25–229 (205) | `Toolkit/Foundations/SetTheory/ModelInternalRecursion/PairCoding.lean` |
| Pair-rank-below formula and pair-rank code/edge realizations | 230–477 (248) | `Toolkit/Foundations/SetTheory/ModelInternalRecursion/PairRankFormula.lean` |
| Internal well-foundedness, membership-relation code, pair coordinates, and pair-rank relation construction | 478–735 (258) | `Toolkit/Foundations/SetTheory/ModelInternalRecursion/MembershipAndPairRelations.lean` |
| Pair-rank relation well-foundedness, replacement images, and name-rank range | 736–1008 (273) | `Toolkit/Foundations/SetTheory/ModelInternalRecursion/PairRankWellFoundedness.lean` |
| Cross-product coding and name-pair-rank formula/image | 1009–1301 (293) | `Toolkit/Foundations/SetTheory/ModelInternalRecursion/CrossProductsAndNamePairRanks.lean` |
| Name-pair-rank relation/edge coding and internal well-foundedness | 1302–1596 (295) | `Toolkit/Foundations/SetTheory/ModelInternalRecursion/NamePairRankRelation.lean` |
| Forcing-name closure, predecessor formulas, restrictions, and internal well-foundedness formula | 1597–2175 (579) | `Toolkit/Foundations/SetTheory/ModelInternalRecursion/ForcingNameClosureRecursion.lean` |

Make each leaf import its earlier dependencies in order, under the same public namespace. Retain `ModelInternalRecursion.lean` as a compatibility barrel importing all seven leaves. The last leaf has about 579 current lines, leaving room for the required module header and namespace wrapper while remaining below the 600-line limit.

### Not included in this authorization

No source extraction, file split, import rewrite, promotion, theorem weakening, or full build has been performed. The split is ready for a separately scoped implementation pass after the dependency inventory and axiom map are reviewed.
