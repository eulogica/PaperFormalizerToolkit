# Public source for internal rational and real codes

Steven Sabean's Boolean-Valued Analysis at commit
`b3a635d373a0391af3d37586125ad2acf23a7e13` pins Lean 4.34.1 and
Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Its exact
arithmetic source codes a ground rational as the finite ordinal of
`Encodable.encode q`, proves injectivity for the canonical names,
and supplies a set-coded Kuratowski strict-order graph. Its real
syntax is a bounded membership formula with free parameters for the
cut, the rational carrier, and that order graph.
[Rational codes and order](https://github.com/SteveWmoc/boolean-valued-analysis/blob/b3a635d373a0391af3d37586125ad2acf23a7e13/BooleanValuedAnalysis/SetTheory/InternalArithmetic.lean#L85) ·
[Upper-cut formula](https://github.com/SteveWmoc/boolean-valued-analysis/blob/b3a635d373a0391af3d37586125ad2acf23a7e13/BooleanValuedAnalysis/SetTheory/InternalRealSyntax.lean#L144).

The same library has an upper-cut carrier in its separated
Boolean-valued universe and a ZFC transfer theorem from its explicit
syntactic consequence relation under the library's `Small` hypothesis.
[Separated internal reals](https://github.com/SteveWmoc/boolean-valued-analysis/blob/b3a635d373a0391af3d37586125ad2acf23a7e13/BooleanValuedAnalysis/SetTheory/InternalReal.lean#L260) ·
[ZFC transfer](https://github.com/SteveWmoc/boolean-valued-analysis/blob/b3a635d373a0391af3d37586125ad2acf23a7e13/BooleanValuedAnalysis/SetTheory/ZFC/Transfer.lean#L85).

For the Dixmier certificate, the useful starting point is the bounded
formula over a supplied represented rational carrier and order relation.
The canonical names in this source use ground Lean rationals and
`PSet` semantics. Applying the construction in the paper requires a
bridge to its membership-language interpretation and proof that the
rational and real operations are the intended represented ones. Complex
scalars, the positive rational norm radii, and their cofinality and basis
properties remain separate. The toolchain pin differs from the
certificate's Lean 4.33.0. The files were read at the exact commit and
were neither compiled nor imported into the certificate here.
