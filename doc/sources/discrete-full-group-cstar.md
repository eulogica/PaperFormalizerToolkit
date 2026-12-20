# Discrete full group C*-algebras

`Toolkit.Foundations.Operator.DiscreteFullGroupCStar` defines the maximal
discrete group C*-algebra through the bounded product of the chosen
universe's unitary representations. It proves the universal lifting
property, separability for countable groups, and the universal property
for the countably generated free group.

The construction and the countable-adjoin proof were adapted from the
public SauersML/group-approximation repository at commit
`b4cbab68177c23556f0db49f8a45a431729f6e23`. The source artifacts are
[MaximalGroupCStar.lean](https://github.com/SauersML/group-approximation/blob/b4cbab68177c23556f0db49f8a45a431729f6e23/GroupApproximation/Analysis/MaximalGroupCStar.lean)
and [CStarCountableAdjoinSeparable.lean](https://github.com/SauersML/group-approximation/blob/b4cbab68177c23556f0db49f8a45a431729f6e23/GroupApproximation/Analysis/CStarCountableAdjoinSeparable.lean).
The original Apache-2.0 text accompanies the Toolkit source.

The separate paper audit `ToolkitDiscreteFullGroupCStarAxiomAudit.lean`
checks the maximal lift, countable star-adjoin separability, maximal
carrier separability and the free-group lift. Under Lean 4.33.0 and
Mathlib `db584cd6`, each uses exactly `propext`, `Classical.choice` and
`Quot.sound`. The checked standalone source SHA-256 is
`07B09520B809868D46BBFCA55F1C573C80B3A7879163C8138DD34E67305CC95B`.
The paper's surjectivity application has a separate Murphy source premise.
