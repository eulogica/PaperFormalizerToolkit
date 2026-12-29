# PaperFormalizerToolkit

A Lean 4 project with Mathlib (Lean `v4.33.0`, Mathlib at `db584cd6d46c92f209a44c0f1c829460d327499d`), built with PaperFormalizer. It has two libraries:

* `Toolkit/`: reusable results (`Foundations`, `Tricks`, and `Staging` for results not yet promoted);
* `Papers/`: one module tree for each formalised paper.

The formalised papers are:

| folder | paper |
| --- | --- |
| `Papers/ComplexityPolishSubgroups20261115` | M. Lupini, *Complexity classes of Polish subgroups* ([arXiv:2202.01965](https://arxiv.org/abs/2202.01965)) |
| `Papers/NiemiecUniversalGroups260925151v1` | A. Codenotti and M. Lupini, *The universal valued Abelian groups of Niemiec are Lévy, strongly exotic, extremely amenable, and G<sub>r</sub>(0) is generically monothetic* ([arXiv:2609.25151v1](https://arxiv.org/abs/2609.25151v1)) |
| `Papers/PedersenFellMooreRanks` | A. Codenotti, M. Lupini and F. Milizia, *Pedersen and Fell ranks of Moore groups* ([Zenodo](https://doi.org/10.5281/zenodo.25120297)) |
| `Papers/DixmierSpectra260926319v2` | M. Lupini, *Solution to Dixmier's problem about spectra of C\*-algebras* ([arXiv:2609.26319v2](https://arxiv.org/abs/2609.26319v2)) |
| `Papers/LiminaryCharacterization20261113` | M. Lupini, *A new characterization of (pre)liminary C\*-algebras* ([arXiv:2509.20980v6](https://arxiv.org/abs/2509.20980v6)) |

The formalisation of the paper on (pre)liminary C\*-algebras is complete: every numbered statement is proved, using only Lean's standard axioms. The formalisations of the papers on Moore groups, on universal valued Abelian groups and on complexity classes of Polish subgroups are complete too: every numbered statement is proved using only Lean's standard axioms, and so are the published results that the proofs use, in the form in which they are used. In the paper on Dixmier's problem, 69 of the 70 published results that were first assumed as axioms are no longer assumed: they are now proved in the form in which the paper uses them, or, in a few cases, no longer needed. The last one, Gödel's relative consistency of the continuum hypothesis, still enters as an axiom, and some results of the paper are formalised only in part, or with hypotheses. [`doc/proved-source-results.md`](doc/proved-source-results.md) lists the proved and the assumed results. The pages in [`modernmath/`](modernmath/README.md) state the results, with proofs, and link each formalised statement to its Lean declaration. Twenty-two of them prove published results that the papers cite and that are formalised here too. The pages also cover the background the papers take from Mathlib and Tau Ceti, and say which results are formalised and through which axioms. [`modernmath/INDEX.md`](modernmath/INDEX.md) lists every formalised result with its page and its Lean code. The pages follow the conventions of [ModernMath](https://modernmath.com) but are not part of it.

Build with `lake exe cache get` and then `lake build Toolkit Papers`. `Papers/PedersenFellMooreRanks/Helpers/External` and `Toolkit/Foundations/External` vendor files from Tau Ceti and other Lean projects; their porting notes record the source commits.

## Checks

On every push to `main`, GitHub Actions (`.github/workflows/checks.yml`) runs `.github/scripts/check_public.py`, which fails if a tracked file holds a local path, an email address or what looks like a credential, or if a commit's author or committer address is not a noreply address. It also checks the pages in `modernmath/`: their labels and references, that the MyST pages and the index match the LaTeX pages, and that the pages agree with Lean's axiom output. Run the first check before pushing with `python3 .github/scripts/check_public.py --history`.

## Licence

Apache License 2.0; see [`LICENSE`](LICENSE).
