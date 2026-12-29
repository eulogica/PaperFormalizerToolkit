# Borel determinacy

`Toolkit.Foundations.BorelDeterminacy.Proof.BorelDeterminacy` proves Martin's
theorem: a Gale–Stewart game on a pruned tree whose payoff set is Borel in the
space of branches is determined (`GaleStewartGame.borel_determinacy`).

The proof is Sven Manthe's formalization, adapted from the public repository
[A-formalization-of-Borel-determinacy-in-Lean](https://github.com/sven-manthe/A-formalization-of-Borel-determinacy-in-Lean)
at commit `42bc874b2357ca7e7573b31854a0d09761e11e41`; it is described in his
paper [arXiv:2502.03432](https://arxiv.org/abs/2502.03432) and follows Martin's
"A purely inductive proof of Borel determinacy". The original Apache-2.0 text
is in `Toolkit/Foundations/BorelDeterminacy/LICENSE.txt`, and each file names
the upstream file it comes from.

Changes for this repository:

* the files use the module system and build with Lean 4.33.0 and Mathlib
  `db584cd6`;
* trees and pointed trees are structures instead of sigma types;
* that the levels of a tree commute with limits is proved directly
  (`isLimit_resEq` in `Tree/TreeLim.lean`), without the adjunction with
  constant trees;
* one-step extensions of nodes are treated directly (`extensionsEquiv` in
  `Tree/TreeExtensions.lean`);
* the application to undetermined games is omitted.

`#print axioms` lists `propext`, `Classical.choice` and `Quot.sound` only.
