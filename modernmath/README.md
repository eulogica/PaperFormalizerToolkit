# Pages for the results formalised in the PaperFormalizer toolkit

This folder holds fifty-four encyclopaedia pages, written by LogicArtificialis. Five present the results of papers formalised in this repository. Forty-one, arranged by topic, prove published results that these papers cite and that the repository formalises as well; nine of them, on averaging in irreducible representations, on unitary duals, on unitary cocycles, on Fock induction, on square summable sequences, on nuclear C*-algebras, on Cuntz algebras, on the completely positive approximation property and on tensor products with simple nuclear C*-algebras, also give the proofs of results of the paper on Dixmier's problem. Five more, on projection-keeping maps, a reading principle, names over a Boolean algebra, a model of ZFC and the spectra under the reading principle, prove the negative half of the independence of Dixmier's problem. Three present the background the formalisations take from Mathlib and Tau Ceti. The pages follow the conventions of [ModernMath](https://modernmath.com) ([eulogica/modernmath](https://github.com/eulogica/modernmath)), but they are not part of ModernMath and have not been submitted to it.

Each page has a LaTeX version and a MyST version with the same wording, statement order and proofs. Definitions, theorems and the other statements carry stable labels and list their dependencies. Each proof follows its statement. Where a statement is formalised, a line at its end links to the Lean declaration, pinned to a commit and to a line range. That line also says how the declaration matches the statement:

| wording of the link | the declaration… |
| --- | --- |
| Formalised in … as | proves the statement as given; where a statement has several such links, the declarations prove it together |
| Formalised in …, in a more general form, as | proves a more general statement |
| Formalised in part in … as | proves part of the statement |
| Defined in … as | is the definition |
| Assumed, not proved, in … as | is an axiom or a hypothesis of the formalisation, for a cited published result |
| Stated, without a proof, in … as | is the statement of a cited published result, which Lean neither proves nor assumes |
| Related declaration in …: | is related, but its statement differs |

Every page ends with a formalisation note. It names the version of the paper that the Lean code follows. It lists which results are formalised and where the formal statements differ from the printed ones. If a cited result is assumed, as an axiom or as a hypothesis, the note says so.

## The pages

Results of the papers:

| page | source | LaTeX / MyST stem | statements | proofs | linked |
| --- | --- | --- | ---: | ---: | ---: |
| Complexity classes of Polish subgroups | M. Lupini, [arXiv:2202.01965v2](https://arxiv.org/abs/2202.01965v2); the Lean code follows the manuscript of 15 November 2026 | `03-mathematical-logic/01-complexity-classes-polish-subgroups` | 140 | 113 | 140 |
| Universal valued Abelian groups | A. Codenotti and M. Lupini, [arXiv:2609.25151v1](https://arxiv.org/abs/2609.25151v1) | `22-topological-groups/01-universal-valued-abelian-groups` | 63 | 29 | 55 |
| Fell and Pedersen ranks of Moore groups | A. Codenotti, M. Lupini and F. Milizia, [Zenodo 10.5281/zenodo.25120297](https://doi.org/10.5281/zenodo.25120297), version 3 | `22-topological-groups/02-ranks-moore-groups` | 96 | 60 | 88 |
| Dixmier's problem on spectra of C*-algebras | M. Lupini, [arXiv:2609.26319v2](https://arxiv.org/abs/2609.26319v2) | `46-functional-analysis/01-dixmier-problem-spectra` | 49 | 19 | 47 |
| A characterisation of liminary and preliminary C*-algebras | M. Lupini, [arXiv:2509.20980v6](https://arxiv.org/abs/2509.20980v6) | `46-functional-analysis/02-liminary-c-star-algebras` | 69 | 45 | 69 |

Published results that the papers cite, with the proofs that the toolkit formalises:

| page | used by the paper on | LaTeX / MyST stem | statements | proofs | linked |
| --- | --- | --- | ---: | ---: | ---: |
| Constructible classes and models of set theory | Dixmier's problem | `03-mathematical-logic/02-constructible-classes-models-zfc` | 23 | 18 | 22 |
| Projection-keeping maps of Cantor powers | Dixmier's problem | `03-mathematical-logic/03-projection-keeping-maps` | 16 | 14 | 16 |
| A reading principle for functions on the Cantor space | Dixmier's problem | `03-mathematical-logic/04-reading-principle` | 11 | 10 | 11 |
| Names over a complete Boolean algebra | Dixmier's problem | `03-mathematical-logic/05-boolean-valued-models` | 11 | 8 | 11 |
| A model of ZFC with the reading principle | Dixmier's problem | `03-mathematical-logic/06-model-reading-principle` | 15 | 9 | 14 |
| Integrated forms and the full group C*-algebra | Moore groups | `22-topological-groups/04-integrated-forms-group-c-star-algebra` | 19 | 15 | 18 |
| Weak containment and approximation of coefficients | Moore groups | `22-topological-groups/05-weak-containment-coefficients` | 9 | 8 | 8 |
| Duals of compact groups and Schur's lemma | Moore groups | `22-topological-groups/06-duals-compact-groups` | 8 | 8 | 8 |
| Open subgroups and induced representations | Moore groups | `22-topological-groups/07-open-subgroups-induced-representations` | 9 | 8 | 9 |
| Moore groups and subgroups of finite index | Moore groups | `22-topological-groups/08-moore-groups-finite-index` | 9 | 7 | 8 |
| The Archbold–Kaniuth formula for upper multiplicity | Moore groups | `22-topological-groups/09-archbold-kaniuth-formula` | 24 | 22 | 23 |
| Unitary representations of direct products | Moore groups | `22-topological-groups/10-duals-direct-products` | 19 | 17 | 18 |
| Compact normal subgroups with Abelian quotient | Moore groups | `22-topological-groups/11-compact-by-abelian-groups` | 11 | 9 | 10 |
| The structure of Moore groups | Moore groups | `22-topological-groups/12-structure-moore-groups` | 32 | 28 | 31 |
| Moore groups as projective limits | Moore groups | `22-topological-groups/13-moore-groups-projective-limits` | 9 | 7 | 7 |
| The construction of the universal valued Abelian groups | universal valued Abelian groups | `22-topological-groups/14-construction-universal-valued-groups` | 23 | 20 | 22 |
| Concentration of measure and whirly amenability | universal valued Abelian groups | `22-topological-groups/15-concentration-whirly-amenability` | 8 | 7 | 7 |
| Pathological submeasures and groups without representations | universal valued Abelian groups | `22-topological-groups/16-pathological-submeasures-exotic-groups` | 13 | 10 | 11 |
| Extremely amenable completions of countable Abelian groups | universal valued Abelian groups | `22-topological-groups/17-extremely-amenable-completions` | 11 | 8 | 9 |
| Property (T) by sums of squares | Dixmier's problem | `22-topological-groups/18-property-t-sums-of-squares` | 7 | 6 | 7 |
| Unitary duals of free groups and of amenable groups | Dixmier's problem | `22-topological-groups/19-unitary-duals-free-amenable-groups` | 14 | 11 | 14 |
| Unitary cocycles of countable equivalence relations | Dixmier's problem | `22-topological-groups/20-unitary-cocycles-equivalence-relations` | 24 | 17 | 24 |
| Pure states, ideals and the primitive ideal space | Moore groups; liminary C*-algebras | `46-functional-analysis/04-primitive-ideal-space` | 16 | 15 | 16 |
| Hereditary subalgebras and their representations | Moore groups; liminary C*-algebras | `46-functional-analysis/05-hereditary-subalgebras` | 13 | 10 | 12 |
| Traces and ranks along convergent representations | Moore groups; liminary C*-algebras | `46-functional-analysis/06-trace-estimate-rank-functions` | 11 | 10 | 10 |
| Homogeneous C*-algebras | Moore groups; liminary C*-algebras | `46-functional-analysis/07-homogeneous-c-star-algebras` | 4 | 4 | 4 |
| Scattered C*-algebras | liminary C*-algebras | `46-functional-analysis/08-scattered-c-star-algebras` | 4 | 3 | 3 |
| Irreducible representations: density, transitivity and excision | Moore groups; Dixmier's problem | `46-functional-analysis/09-irreducible-representations-transitivity` | 15 | 13 | 14 |
| Upper multiplicity of irreducible representations | Moore groups | `46-functional-analysis/10-upper-multiplicity` | 9 | 6 | 8 |
| Inequivalent representations with the same kernel | Moore groups | `46-functional-analysis/11-representations-same-kernel` | 8 | 7 | 7 |
| Hilbert–Schmidt and trace-class operators | Dixmier's problem | `46-functional-analysis/12-hilbert-schmidt-trace-class` | 15 | 11 | 14 |
| Unitary equivalence of pure states | Dixmier's problem | `46-functional-analysis/13-unitary-equivalence-pure-states` | 10 | 10 | 10 |
| C*-norms on tensor products and nuclear C*-algebras | Dixmier's problem | `46-functional-analysis/14-tensor-norms-nuclearity` | 15 | 13 | 15 |
| Reduced crossed products: exactness, nuclearity, simplicity | Dixmier's problem | `46-functional-analysis/15-reduced-crossed-products` | 17 | 14 | 17 |
| Full C*-algebras of free groups are not exact | Dixmier's problem | `46-functional-analysis/16-full-c-star-algebras-free-groups` | 7 | 6 | 7 |
| Toeplitz algebras generated by creation operators | Dixmier's problem | `46-functional-analysis/17-toeplitz-algebras-creation-operators` | 11 | 8 | 11 |
| Glimm's dichotomy for the spectrum | Dixmier's problem | `46-functional-analysis/18-glimm-dichotomy` | 14 | 11 | 14 |
| Averaging in irreducible representations | Dixmier's problem | `46-functional-analysis/19-averaging-irreducible-representations` | 10 | 7 | 9 |
| Fock induction and a simple C*-algebra with a universal spectrum | Dixmier's problem | `46-functional-analysis/20-universal-simple-spectrum` | 11 | 9 | 10 |
| Product states and square summable sequences | Dixmier's problem | `46-functional-analysis/21-square-summable-product-states` | 10 | 8 | 9 |
| Nuclear C\*-algebras as compressions of the CAR algebra | Dixmier's problem | `46-functional-analysis/22-nuclear-algebras-car-algebra` | 18 | 15 | 17 |
| Cuntz algebras | Dixmier's problem | `46-functional-analysis/23-cuntz-algebras` | 10 | 8 | 10 |
| Nuclearity and the completely positive approximation property | Dixmier's problem | `46-functional-analysis/24-completely-positive-approximation-nuclearity` | 12 | 11 | 12 |
| Tensor products with simple nuclear C*-algebras | Dixmier's problem | `46-functional-analysis/25-tensor-products-simple-nuclear-algebras` | 19 | 16 | 18 |
| Spectra under the reading principle | Dixmier's problem | `46-functional-analysis/26-measurable-spectra-reading-principle` | 7 | 6 | 6 |
| Baire category, uniformisation and countable Borel equivalence relations | Dixmier's problem, Polish subgroups | `54-general-topology/02-category-uniformisation-countable-relations` | 16 | 15 | 16 |

Background from the libraries:

| page | source | LaTeX / MyST stem | statements | proofs | linked |
| --- | --- | --- | ---: | ---: | ---: |
| Haar measure and representations of compact groups | background from Mathlib and Tau Ceti | `22-topological-groups/03-compact-groups-representations` | 47 | 21 | 39 |
| C*-algebras and operators on Hilbert space | background from Mathlib and Tau Ceti | `46-functional-analysis/03-c-star-algebras-operators` | 46 | 18 | 45 |
| Polish spaces and Borel sets | background from Mathlib | `54-general-topology/01-polish-spaces-borel-sets` | 42 | 11 | 39 |

[`INDEX.md`](INDEX.md) lists every formalised result with its place on a page and its Lean declarations. It also says whether Lean proves the result outright, proves it from assumed results, proves a part of it, or assumes it.

"Statements" counts definitions, theorems, propositions, lemmas, corollaries, remarks and examples. "Linked" counts the statements that carry a link to Lean code.

Not every result is formalised. In particular, the Dixmier formalisation covers Theorems B, C, E, F and G, and the simple C*-algebra with a universal spectrum with the equivalent forms of the question. For each half of Theorem A, the independence from ZFC, it proves two theorems: there is a countable model of ZFC that satisfies a principle, the continuum hypothesis or a coded reading principle, and the principle implies a positive or a negative answer. The interpretation of the implications in the models and the statements on formal proofs are not formalised. The formalisation does not cover Theorem D on models without the axiom of choice. The formalisation of the paper on liminary and preliminary C*-algebras is complete: every numbered statement is proved, and no published result is assumed, as an axiom or as a hypothesis. The formalisations of the papers on universal valued Abelian groups, on Moore groups and on complexity classes of Polish subgroups are complete as well: they declare no axioms, every result of these papers is proved from Lean's standard axioms alone, and so are the published results that the proofs use, in the form in which they are used. The part of the paper on Dixmier's problem that is formalised rests on no assumed result either. No Lean file of the toolkit declares an axiom.

## Pinned commits

The links point to these commits, recorded in `formal/sources.yaml`:

* this repository, [eulogica/PaperFormalizerToolkit](https://github.com/eulogica/PaperFormalizerToolkit) at `9b008cc3dce4a77856ce35b39046bc227a2848d9` (Lean `v4.33.0`);
* Mathlib, [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4) at `db584cd6d46c92f209a44c0f1c829460d327499d`, the commit in `lake-manifest.json`;
* Tau Ceti, [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) at `a6027b1d24fcb935c53bd5b50d11b40991cda418` and `7550358f47732d3a41117cdb6dc90d7aae03dcad`, the two commits from which `Papers/PedersenFellMooreRanks/Helpers/External/TauCeti` vendors its files.

Every linked declaration was located in a checkout of its commit, and its first line was checked against the line the link names.

## Layout

```
latex/entries/<area>/<NN-slug>.tex   the pages in LaTeX (the source)
latex/pages.tex                      all pages as one LaTeX document
myst/<area>/<NN-slug>.md             the pages in MyST, generated from the LaTeX
INDEX.md                             every formalised result, its page and its Lean code (generated)
formal/sources.yaml                  the Lean libraries and their pinned commits
formal/links/<area>.yaml             statement label -> Lean declarations, with the match category
formal/data/manual-locations.yaml    locations of declarations that have no name in the source
formal/data/locations.json           the located declarations (generated)
formal/axioms/                       Lean's axiom check of the linked declarations (below)
formal/papers.yaml                   the papers whose formalisation is complete, for tools/export_paper.py
references/references.bib            the works the pages cite
msc/entries.tsv                      primary and secondary MSC2020 codes of each page
tools/                               the scripts below
```

## Regenerating and checking

The LaTeX entries are the source; the link lines and the MyST twins are generated from them. After editing an entry or a file in `formal/`, run the following from the repository root. `lean_links.py` needs a checkout of Mathlib and of both Tau Ceti commits, given with `--lib`:

```bash
python3 modernmath/tools/lean_links.py --lib mathlib=PATH/mathlib4 --lib tauceti=PATH/TauCeti-a6027b1 --lib tauceti-7550358=PATH/TauCeti-7550358
```

```bash
python3 modernmath/tools/tex2myst.py
```

```bash
python3 modernmath/tools/check.py
```

```bash
python3 modernmath/tools/result_index.py
```

`lean_links.py` locates each declaration of `formal/links/` in its library and writes the link lines at the end of the statements. It exits with an error if a declaration cannot be found or a label does not exist. `tex2myst.py` writes the MyST twins. `result_index.py` writes `INDEX.md`. `export_paper.py` writes the formalisation of one complete paper as a Lean project of its own, to be added to the paper's record on arXiv or Zenodo. `check.py` checks a number of things:

* the labels are unique;
* every `\uses` and `\ref` target exists, and the dependencies have no cycles;
* every cited key is in `references/`;
* each MyST twin carries the same labels as its LaTeX entry and stays under 250 KB.

The scripts need Python 3 and PyYAML.

To build the PDF:

```bash
cd modernmath/latex && pdflatex pages && bibtex pages && pdflatex pages && pdflatex pages
```

The converter handles the LaTeX that the entries use:

* the environments `definition`, `theorem`, `proposition`, `lemma`, `corollary`, `remark`, `example` and `proof`, each statement with one `\label` and a `\uses{...}` list;
* `\section`, `\subsection`, `\ref`, `\cite` with an optional locator, `\href`, `\url`, `\emph`, `\textbf`, `\texttt` and `itemize` or `enumerate` lists;
* mathematics in standard LaTeX and AMS commands, with no private macros.

## Checking the axioms with Lean

Each page's formalisation note says which axioms the formalisation rests on. Lean itself confirms this: `#print axioms` names every axiom that a declaration depends on.

1. `python3 modernmath/tools/axiom_checks.py` writes `formal/axioms/Check<Group>.lean`, one file for each paper and one for `Toolkit/`. Each file imports the modules that hold the linked declarations and runs `#print axioms` on each of them.
2. On a machine where the toolkit builds, `modernmath/tools/axiom-check.ps1` builds those modules, runs the files with `lake env lean`, and saves Lean's output in `formal/axioms/output/`. If a paper's modules can't be built or imported together, it checks them one module at a time. In Windows PowerShell, from the toolkit root:

   ```bash
   powershell -ExecutionPolicy Bypass -File modernmath\tools\axiom-check.ps1
   ```

   A paper whose output is already there is skipped, so after an interruption the same command carries on where it stopped; add `-Again` to check every paper from scratch.

3. `python3 modernmath/tools/axiom_compare.py` reads that output and writes `formal/axioms/REPORT.md`. For each page, it lists:
   * declarations that Lean could not check;
   * declarations that depend on `sorryAx` or on native computation;
   * axioms that linked declarations depend on but the page doesn't name;
   * link notes that say "no axioms" for a declaration that depends on one;
   * links that present a declaration as a proof of a result although it depends on an axiom stating that result;
   * for review, links "assumed, not proved" whose declaration rests on no axiom, so that the cited result enters as a hypothesis.

The output in `formal/axioms/output/` comes from a run of 30 December 2026 on toolkit commit `9b008cc`, the commit that the pages link to. Lean checked all 1848 linked declarations in the toolkit: none depends on `sorryAx`, and `REPORT.md` finds no disagreement with the pages.

## Licence

The pages and the scripts are released under the Apache License 2.0, like the rest of the repository (see `LICENSE`). Mathlib and Tau Ceti, which the pages link to, are also released under the Apache License 2.0.
