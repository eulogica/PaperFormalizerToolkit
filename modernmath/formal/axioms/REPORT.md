# Axioms of the linked declarations, as Lean reports them

Written by `modernmath/tools/axiom_compare.py` from the output of `modernmath/tools/axiom-check.ps1` in `formal/axioms/output/`. Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are not listed.

```
commit: 9b008cc3dce4a77856ce35b39046bc227a2848d9
lean: Lean (version 4.33.0, x86_64-unknown-linux-gnu, commit d8b18978322de05a8f3dba51ef03cf5461676c17, Release)
date: 2026-12-30 07:09 UTC

groups, run by hand:
  ComplexityPolishSubgroups20261115 : 181 of 181 printed together (lean exit code 0)
  DixmierSpectra260926319v2 : 356 of 356 printed together (lean exit code 0)
  LiminaryCharacterization20261113 : 183 of 183 printed together (lean exit code 0)
  NiemiecUniversalGroups260925151v1 : 162 of 162 printed together (lean exit code 0)
  PedersenFellMooreRanks : 414 of 414 printed together (lean exit code 0)
  Toolkit : 552 of 552 printed together (lean exit code 0)
```

| page | linked | checked | with `sorryAx` | other axioms used | not named on the page | "no axioms" notes contradicted | proofs from their own statement | assumed as hypotheses |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `03-mathematical-logic/01-complexity-classes-polish-subgroups` | 181 | 181 | 0 | 0 | 0 | 0 | 0 | 0 |
| `03-mathematical-logic/02-constructible-classes-models-zfc` | 48 | 48 | 0 | 0 | 0 | 0 | 0 | 0 |
| `03-mathematical-logic/03-projection-keeping-maps` | 36 | 36 | 0 | 0 | 0 | 0 | 0 | 0 |
| `03-mathematical-logic/04-reading-principle` | 23 | 23 | 0 | 0 | 0 | 0 | 0 | 0 |
| `03-mathematical-logic/05-boolean-valued-models` | 44 | 44 | 0 | 0 | 0 | 0 | 0 | 0 |
| `03-mathematical-logic/06-model-reading-principle` | 53 | 53 | 0 | 0 | 0 | 0 | 0 | 0 |
| `22-topological-groups/01-universal-valued-abelian-groups` | 90 | 90 | 0 | 0 | 0 | 0 | 0 | 0 |
| `22-topological-groups/02-ranks-moore-groups` | 139 | 139 | 0 | 0 | 0 | 0 | 0 | 0 |
| `22-topological-groups/03-compact-groups-representations` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `22-topological-groups/04-integrated-forms-group-c-star-algebra` | 56 | 56 | 0 | 0 | 0 | 0 | 0 | 0 |
| `22-topological-groups/05-weak-containment-coefficients` | 13 | 13 | 0 | 0 | 0 | 0 | 0 | 0 |
| `22-topological-groups/06-duals-compact-groups` | 17 | 17 | 0 | 0 | 0 | 0 | 0 | 0 |
| `22-topological-groups/07-open-subgroups-induced-representations` | 16 | 16 | 0 | 0 | 0 | 0 | 0 | 0 |
| `22-topological-groups/08-moore-groups-finite-index` | 10 | 10 | 0 | 0 | 0 | 0 | 0 | 0 |
| `22-topological-groups/09-archbold-kaniuth-formula` | 28 | 28 | 0 | 0 | 0 | 0 | 0 | 0 |
| `22-topological-groups/10-duals-direct-products` | 27 | 27 | 0 | 0 | 0 | 0 | 0 | 0 |
| `22-topological-groups/11-compact-by-abelian-groups` | 12 | 12 | 0 | 0 | 0 | 0 | 0 | 0 |
| `22-topological-groups/12-structure-moore-groups` | 55 | 55 | 0 | 0 | 0 | 0 | 0 | 0 |
| `22-topological-groups/13-moore-groups-projective-limits` | 13 | 13 | 0 | 0 | 0 | 0 | 0 | 0 |
| `22-topological-groups/14-construction-universal-valued-groups` | 42 | 42 | 0 | 0 | 0 | 0 | 0 | 0 |
| `22-topological-groups/15-concentration-whirly-amenability` | 9 | 9 | 0 | 0 | 0 | 0 | 0 | 0 |
| `22-topological-groups/16-pathological-submeasures-exotic-groups` | 18 | 18 | 0 | 0 | 0 | 0 | 0 | 0 |
| `22-topological-groups/17-extremely-amenable-completions` | 16 | 16 | 0 | 0 | 0 | 0 | 0 | 0 |
| `22-topological-groups/18-property-t-sums-of-squares` | 13 | 13 | 0 | 0 | 0 | 0 | 0 | 0 |
| `22-topological-groups/19-unitary-duals-free-amenable-groups` | 33 | 33 | 0 | 0 | 0 | 0 | 0 | 0 |
| `22-topological-groups/20-unitary-cocycles-equivalence-relations` | 61 | 61 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/01-dixmier-problem-spectra` | 131 | 131 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/02-liminary-c-star-algebras` | 134 | 134 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/03-c-star-algebras-operators` | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/04-primitive-ideal-space` | 61 | 61 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/05-hereditary-subalgebras` | 36 | 36 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/06-trace-estimate-rank-functions` | 20 | 20 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/07-homogeneous-c-star-algebras` | 18 | 18 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/08-scattered-c-star-algebras` | 8 | 8 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/09-irreducible-representations-transitivity` | 24 | 24 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/10-upper-multiplicity` | 23 | 23 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/11-representations-same-kernel` | 14 | 14 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/12-hilbert-schmidt-trace-class` | 35 | 35 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/13-unitary-equivalence-pure-states` | 14 | 14 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/14-tensor-norms-nuclearity` | 26 | 26 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/15-reduced-crossed-products` | 39 | 39 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/16-full-c-star-algebras-free-groups` | 12 | 12 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/17-toeplitz-algebras-creation-operators` | 21 | 21 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/18-glimm-dichotomy` | 36 | 36 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/19-averaging-irreducible-representations` | 20 | 20 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/20-universal-simple-spectrum` | 29 | 29 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/21-square-summable-product-states` | 18 | 18 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/22-nuclear-algebras-car-algebra` | 43 | 43 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/23-cuntz-algebras` | 26 | 26 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/24-completely-positive-approximation-nuclearity` | 31 | 31 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/25-tensor-products-simple-nuclear-algebras` | 41 | 41 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/26-measurable-spectra-reading-principle` | 13 | 13 | 0 | 0 | 0 | 0 | 0 | 0 |
| `54-general-topology/02-category-uniformisation-countable-relations` | 22 | 22 | 0 | 0 | 0 | 0 | 0 | 0 |

## `03-mathematical-logic/01-complexity-classes-polish-subgroups`

No problems.


## `03-mathematical-logic/02-constructible-classes-models-zfc`

No problems.


## `03-mathematical-logic/03-projection-keeping-maps`

No problems.


## `03-mathematical-logic/04-reading-principle`

No problems.


## `03-mathematical-logic/05-boolean-valued-models`

No problems.


## `03-mathematical-logic/06-model-reading-principle`

No problems.


## `22-topological-groups/01-universal-valued-abelian-groups`

No problems.


## `22-topological-groups/02-ranks-moore-groups`

No problems.


## `22-topological-groups/03-compact-groups-representations`

No problems.


## `22-topological-groups/04-integrated-forms-group-c-star-algebra`

No problems.


## `22-topological-groups/05-weak-containment-coefficients`

No problems.


## `22-topological-groups/06-duals-compact-groups`

No problems.


## `22-topological-groups/07-open-subgroups-induced-representations`

No problems.


## `22-topological-groups/08-moore-groups-finite-index`

No problems.


## `22-topological-groups/09-archbold-kaniuth-formula`

No problems.


## `22-topological-groups/10-duals-direct-products`

No problems.


## `22-topological-groups/11-compact-by-abelian-groups`

No problems.


## `22-topological-groups/12-structure-moore-groups`

No problems.


## `22-topological-groups/13-moore-groups-projective-limits`

No problems.


## `22-topological-groups/14-construction-universal-valued-groups`

No problems.


## `22-topological-groups/15-concentration-whirly-amenability`

No problems.


## `22-topological-groups/16-pathological-submeasures-exotic-groups`

No problems.


## `22-topological-groups/17-extremely-amenable-completions`

No problems.


## `22-topological-groups/18-property-t-sums-of-squares`

No problems.


## `22-topological-groups/19-unitary-duals-free-amenable-groups`

No problems.


## `22-topological-groups/20-unitary-cocycles-equivalence-relations`

No problems.


## `46-functional-analysis/01-dixmier-problem-spectra`

No problems.


## `46-functional-analysis/02-liminary-c-star-algebras`

No problems.


## `46-functional-analysis/03-c-star-algebras-operators`

No problems.


## `46-functional-analysis/04-primitive-ideal-space`

No problems.


## `46-functional-analysis/05-hereditary-subalgebras`

No problems.


## `46-functional-analysis/06-trace-estimate-rank-functions`

No problems.


## `46-functional-analysis/07-homogeneous-c-star-algebras`

No problems.


## `46-functional-analysis/08-scattered-c-star-algebras`

No problems.


## `46-functional-analysis/09-irreducible-representations-transitivity`

No problems.


## `46-functional-analysis/10-upper-multiplicity`

No problems.


## `46-functional-analysis/11-representations-same-kernel`

No problems.


## `46-functional-analysis/12-hilbert-schmidt-trace-class`

No problems.


## `46-functional-analysis/13-unitary-equivalence-pure-states`

No problems.


## `46-functional-analysis/14-tensor-norms-nuclearity`

No problems.


## `46-functional-analysis/15-reduced-crossed-products`

No problems.


## `46-functional-analysis/16-full-c-star-algebras-free-groups`

No problems.


## `46-functional-analysis/17-toeplitz-algebras-creation-operators`

No problems.


## `46-functional-analysis/18-glimm-dichotomy`

No problems.


## `46-functional-analysis/19-averaging-irreducible-representations`

No problems.


## `46-functional-analysis/20-universal-simple-spectrum`

No problems.


## `46-functional-analysis/21-square-summable-product-states`

No problems.


## `46-functional-analysis/22-nuclear-algebras-car-algebra`

No problems.


## `46-functional-analysis/23-cuntz-algebras`

No problems.


## `46-functional-analysis/24-completely-positive-approximation-nuclearity`

No problems.


## `46-functional-analysis/25-tensor-products-simple-nuclear-algebras`

No problems.


## `46-functional-analysis/26-measurable-spectra-reading-principle`

No problems.


## `54-general-topology/02-category-uniformisation-countable-relations`

No problems.
