# Published results proved here

Updated in December 2026. The papers in this repository cite published results that Mathlib does not
contain. At first many of these results entered the Lean code as axioms. None of them does now: no Lean
file of this repository declares an axiom. This note lists the results that are proved here. Older notes
in `doc/sources/` and `doc/proposals/` call the assumed results "source gates"; where they differ from
this note, this note is right.

`Papers/DixmierSpectra260926319v2/Certificate/PublishedAxiomAudit.lean` prints the axioms behind each
declaration. A proved result depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Complete papers

The formalisations of the papers on liminary C\*-algebras, on Moore groups, on universal valued Abelian
groups and on complexity classes of Polish subgroups are complete and use no assumed result.

## The paper on Dixmier's problem

The declarations are in `Papers/DixmierSpectra260926319v2`, unless a module of `Toolkit` is named.
None of the seventy results that were assumed at first is assumed any more. They are proved, in the form
in which the paper uses them, except for a few which the proofs no longer need (among them Theorem 1 of
Glimm (1961) and Theorem 3.8.7 of Brown and Ozawa).

Operator algebras:

- Murphy, *C\*-Algebras and Operator Theory*: 2.4.9 (the compact operators are in the range), 3.1.4,
  3.1.5 and 3.1.6 (quotients, isometry, closed range), 4.1.12 (irreducibility and strong density),
  4.3.3(3) (Kaplansky's density theorem), 6.1.3 (simplicity of a closed union of matrix algebras),
  6.3.11 (its nuclearity), 6.4.15 (commutative algebras are nuclear), 6.4.18 (the least C\*-norm on a
  tensor product), 6.5.1 (its functoriality) and 6.5.2 (nuclear algebras are exact). The proofs are in
  `Toolkit/Staging/CStarTensorNorms`.
- Lance (1973), Theorem 4.2, in the direction that the paper needs (a group with nuclear reduced
  C\*-algebra is amenable), and its extension to reduced crossed products with an invariant probability
  measure. The theorem of Choi, Effros and Kirchberg (Brown and Ozawa, Theorem 3.8.7) was used between
  the two and is no longer needed.
- Kirchberg and Wassermann (1999), Theorem 5.2, in the direction that the paper needs (the reduced crossed
  products by a discrete group with exact reduced C\*-algebra preserve exact sequences).
- Ara, Exel and Katsura (2013), Corollary 5.3, for global actions (reduced crossed products of exact
  C\*-algebras by exact groups are exact).
- Guentner, Higson and Weinberger (2005), Theorem 6, for the groups SL(n, ℤ) (the paper needs n = 3): the
  reduced C\*-algebra is exact. The kernels of positive type are constructed in
  `Toolkit.Foundations.Operator.LinearGroupKernels`.
- Brown and Ozawa, Corollary 3.7.12, for the free group on two generators: its full C\*-algebra is not
  exact. The proof follows Wassermann (1976) with the finite quotients of SL(2, ℤ).
- Archbold and Spielberg (1994), the corollary to Theorem 1, for free minimal actions on compact spaces.
- Brown and Ozawa, Exercise 4.1.4, for an invariant probability measure on a compact space.
- Dereziński and Gérard, 6.29 (intertwining spaces) and 6.36 (uniqueness of the GNS representation).
- Glimm and Kadison (1960), Corollaries 8 and 9; Farah (2011), Propositions 3 and 7.
- Glimm (1961), Theorem 2, (a1) and (a3), with type I in the form that the paper uses: the image of each
  irreducible representation contains the compact operators. A separable C\*-algebra is of type I if and
  only if its Mackey quotient is countably separated, or the equivalence of its pure states is smooth.
  Glimm's construction gives the CAR algebra as a quotient of a C\*-subalgebra
  (`Toolkit.Staging.GlimmTower`), and the pure states of the CAR algebra embed continuously into those
  of the given algebra. Theorem 1 (type I in terms of weak closures) was assumed at first, but the proofs
  don't need it, and it is neither proved nor assumed now.
- Bekka, de la Harpe and Valette (2008), Example 1.7.4(i), for the discrete group SL₃(ℤ): Kazhdan's
  property (T). The proof is a sum of squares in the group ring, found by semidefinite programming (the
  method of Ozawa and of Netzer and Thom) and checked by Lean in exact integer arithmetic
  (`Toolkit.Foundations.Operator.PropertyT`).
- Katsura (2004), Theorem 6.2, and Kumjian (2004), Proposition 2.1 and Theorem 2.8, for the
  correspondences of the paper. The general theorems on gauge-invariant uniqueness and compression are
  in `Toolkit.Foundations.Operator`.
- Katsura (2004), Theorems 7.1 and 7.2, for the correspondences of the paper and in the direction that
  is used: the Toeplitz algebra is exact or nuclear if the coefficient algebra is
  (`Toolkit.Staging.CStarTensorNorms.CreationSystemNorm`).
- Palmer, Theorems 9.1.32, 9.1.35 and 9.1.39 on Hilbert–Schmidt and trace-class operators, for a
  separable Hilbert space; Powers and Størmer (1970), Lemma 4.1
  (`Toolkit.Foundations.Operator.Schatten`).
- Bekka, de la Harpe and Valette, Theorem 1.1.6 (amenable groups with property (T) are compact, for
  discrete groups) and Proposition 1.2.1.
- Cuntz (1977): the C\*-algebra generated by n ≥ 2 isometries with range projections of sum 1 is simple
  and unique up to isomorphism; it also has the completely positive approximation property
  (`Toolkit.Staging.NuclearCompressions`).
- The results of the paper on nuclear C\*-algebras are proved in a different way, without Kirchberg's
  O₂-absorption theorem, the groupoid comparison and Haagerup's theorem, which the paper cites: every
  separable unital C\*-algebra with the completely positive approximation property is a compression of
  the CAR algebra, so its pure states embed into those of the CAR algebra. These cited results are
  neither proved nor assumed.
- Takesaki (1964), Corollary to Theorem 2 (simplicity of tensor products), if one of the two algebras
  is nuclear, also for infinite tensor powers. The tensor product of two purely infinite simple
  C\*-algebras of which one is generated by a Cuntz family is purely infinite; the paper cites a more
  general theorem of Kirchberg and Sierakowski (`Toolkit.Staging.NuclearTensorPowers`). Elliott's
  theorem that 𝒪₂ ⊗ 𝒪₂ is isomorphic to 𝒪₂, which the paper also uses in its example of an
  𝒪₂-absorbing algebra, is neither proved nor assumed: the infinite tensor power of 𝒪₂ takes its
  place.
- Thomas (2015), Theorem 1.11 and Corollary 6.3 (the duals of amenable groups), by the same argument.
- Thomas (2015), Theorem 1.10 (the free groups of rank at least two are representation universal), by a
  short new proof, and Theorems 5.8 and 6.1 (the unitary cocycles of E∞ and of E₀) for the product
  measures. The proof for E₀ does not use Dye's theorem
  (`Toolkit.Staging.UnitaryCocycles`).

Descriptive set theory:

- Kechris, *Classical Descriptive Set Theory*: 8.41, 8.46, 9.B.4, 9.B.6, 15.2, 16.1, 18.10.
- Kechris, *The Theory of Countable Borel Equivalence Relations*: 2.3 (Feldman and Moore), and 5.10 in
  the form in which it is used.
- Becker and Kechris (1996), 3.4.5, 5.1.3(b), 5.1.6 and 5.2.1; Dougherty, Jackson and Kechris (1994),
  Proposition 1.8; Motto Ros (2012), Proposition 2.3; Pinciroli (2007), Remark 3.
- Kechris and Macdonald (2016), Lemma 3.8, for strongly idealistic equivalence relations.

Set theory:

- Jech, *Set Theory*: Corollary 2.16 and Theorem 6.11 inside a model, Theorem 6.11 for relations on
  types, Lemma 6.3 with the definable rank, Lemma 14.4 (generic filters over countably many dense
  sets), Lemma 14.14 (truth in quotients of Boolean-valued models).
- Jech, Theorem 13.22(i) (the class L[a] is a model of ZFC that contains all ordinals) and Lemma 13.23
  (the part of a in L[a] is an element of L[a]).
- Kanamori, *The Higher Infinite*: the upward part of Theorem 13.15 (a Π¹₁ statement which holds in a
  transitive class model of ZF is true).
- Halbeisen, *Combinatorial Set Theory*: Theorem 4.11 and Proposition 4.12 (Specker).
- Corazza, Chapter 3, Proposition 11.
- Gödel (1939), relative consistency of the continuum hypothesis, for models: `GodelConsistencyCH` proves
  that ZFC has a countable model in which the continuum hypothesis holds. The model is an elementary
  submodel of a class L[a], where the predicate a lists its own reals in a sequence of length ω₁. Lean's
  type theory already proves that ZFC has a model, so this is stronger than the implication for models.
  Gödel's arithmetical statement about formal proofs is not formalised.
- Kanovei, *On non-wellfounded iterations of the perfect set forcing* (1999): projection-keeping maps,
  their fusion and their Ramsey property for countable partially ordered index sets, and the canonical
  form of continuous reductions if the index set is finitely cut, for instance well-ordered
  (`Toolkit.Foundations.Topology.ProjectionKeeping` and the files that begin with this name). They are
  used for a countable model of ZFC in which a coded reading principle of the iterated Sacks model holds
  (`Toolkit.Foundations.SetTheory.SacksModel`).

The Kuratowski–Ulam theorem and the G₀ dichotomy come from the Tau Ceti project; see
`Toolkit/Foundations/External/TauCeti/PORTING.md`.

## What is not formalised

Some parts of the paper on Dixmier's problem are not formalised yet, or are formalised with hypotheses;
the page `modernmath/myst/46-functional-analysis/01-dixmier-problem-spectra.md` lists them.
