# Nuclearity and the reduced group algebra

`Toolkit.Foundations.Operator.CompletelyPositiveApproximation` represents
point-norm approximation through finite complex C*-matrix algebras. Its
retraction theorem composes the approximating maps with contractive completely
positive maps whose composite fixes the smaller algebra.
`Toolkit.Foundations.Operator.NuclearTensorNorm` represents the equivalent
formulation through existence and uniqueness of the C*-norm on the algebraic
tensor product against each test algebra. Lean compiled both modules and the algebraic norm completion module in check 126.

The paper uses Brown–Ozawa Theorem 3.8.7 to pass between these formulations
and Lance Theorem 4.2 to pass from nuclearity of the reduced group algebra to
amenability. The formalisation proves the needed direction directly with the
second formulation, for the reduced group algebra
(`lance1973_theorem_4_2_amenable_of_reduced_nuclear`) and for reduced crossed
products with an invariant probability measure
(`not_hasUniqueCStarTensorNorm_of_expectation`), in
`Papers.DixmierSpectra260926319v2.Certificate.PublishedReducedGroupNuclearity`.
Theorem 3.8.7 is not used any more. The paper's later amenable-group corollary uses
the reverse direction of Lance's theorem and is not formalised.
[Brown–Ozawa](https://doi.org/10.1090/gsm/088) · [Lance](https://doi.org/10.1016/0022-1236(73)90021-9).

The invariant-state expectation can be cited as the special case of
equivariant complete positivity on reduced crossed products. The source
version is stated in Kirchberg–Wassermann, *Permanence properties of
C*-exact groups*, p. 516. Amrutam–Glasner–Glasner record the invariant-state
formula before Proposition 5.2 and point to Brown–Ozawa Exercise 4.1.4.
The certificate proves this special case in `PublishedHaarRetraction`.
[Kirchberg–Wassermann](https://ems.press/content/serial-article-files/25846#page=4) · [Amrutam–Glasner–Glasner, author version](https://arxiv.org/pdf/2306.14278v2#page=28) · [Journal version](https://doi.org/10.1016/j.jfa.2024.110456).

The pinned toolchain is Lean `v4.33.0` and Mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`.


`Toolkit.Foundations.Operator.CStarTensorNormCompletion` proves uniqueness
of a least norm and provides the Banach completion with the induced norm
on algebraic tensors. The existence of that least norm (Murphy, Theorem 6.4.18)
is proved in `Toolkit.Staging.CStarTensorNorms.LeastNorm`.
Check 126: `{workspace}/output/dixmier-spectra-2609.26319v2-audit/DixmierZFEndpoint-kernel-check-126.log:2905` · [Murphy, §6.4](https://bpb-us-e2.wpmucdn.com/sites.uci.edu/dist/9/3878/files/2023/10/Murphy.pdf).

## Verification and retrieval

Check 128 built the full Toolkit with these three modules exported. The refreshed index contains 12 declarations from them: two for completely positive approximation, two for tensor nuclearity and eight for tensor-norm completion. All 341 prior entries are retained. [Toolkit index](<../toolkit_index.json>) · Full Toolkit build: `{workspace}/output/dixmier-spectra-2609.26319v2-audit/DixmierZFEndpoint-kernel-check-128.log:3378`.

## Hilbert-sum transposition

`Toolkit.Foundations.Operator.L2Fubini` gives the coordinate transpose of a two-index Hilbert sum and its isometric equivalence. The proof uses Mathlib's summability and sum-interchange results for nonnegative real series. Check 130 verified the equivalence with the standard three Lean axioms, and check 131 verified the Toolkit umbrella export. [Module](<../../Toolkit/Foundations/Operator/L2Fubini.lean>) · Equivalence audit: `{workspace}/output/dixmier-spectra-2609.26319v2-audit/DixmierZFEndpoint-kernel-check-130.log:3628` · Umbrella build: `{workspace}/output/dixmier-spectra-2609.26319v2-audit/DixmierZFEndpoint-kernel-check-131.log:3706`.

The refreshed index contains eight declarations from this module and retains all 353 previous declaration entries. The Hilbert-sum transposition equivalence and its computation rules are now searchable in the Toolkit library. [Toolkit index](<../toolkit_index.json>).
