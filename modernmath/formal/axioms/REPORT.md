# Axioms of the linked declarations, as Lean reports them

Written by `modernmath/tools/axiom_compare.py` from the output of `modernmath/tools/axiom-check.ps1` in `formal/axioms/output/`. Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are not listed.

| page | linked | checked | with `sorryAx` | other axioms used | not named on the page | "no axioms" notes contradicted | assumed as hypotheses |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `03-mathematical-logic/01-complexity-classes-polish-subgroups` | 158 | 158 | 0 | 16 | 0 | 0 | 0 |
| `22-topological-groups/01-universal-valued-abelian-groups` | 77 | 0 | 0 | 0 | 0 | 0 | 0 |
| `22-topological-groups/02-ranks-moore-groups` | 122 | 0 | 0 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/01-dixmier-problem-spectra` | 105 | 100 | 0 | 46 | 0 | 0 | 0 |
| `46-functional-analysis/02-liminary-c-star-algebras` | 115 | 107 | 0 | 3 | 0 | 0 | 4 |

## `03-mathematical-logic/01-complexity-classes-polish-subgroups`

No problems.

Axioms beyond the standard ones, with the number of linked declarations that depend on each:

* `Papers.ComplexityPolishSubgroups20261115.Literature.friedmanBoundedness`: 13
* `Papers.ComplexityPolishSubgroups20261115.Literature.gaoPermOrbitSigmaCollapse`: 13
* `Papers.ComplexityPolishSubgroups20261115.Literature.gaoPolishBorelAction`: 13
* `Papers.ComplexityPolishSubgroups20261115.Literature.gaoVaughtTransformBound`: 34
* `Papers.ComplexityPolishSubgroups20261115.Literature.hjorth2006CofinalNotPi`: 2
* `Papers.ComplexityPolishSubgroups20261115.Literature.jamesAbstractBidualIsometry`: 13
* `Papers.ComplexityPolishSubgroups20261115.Literature.jamesCanonicalBasis`: 13
* `Papers.ComplexityPolishSubgroups20261115.Literature.jamesCanonicalImageMaximal`: 13
* `Papers.ComplexityPolishSubgroups20261115.Literature.kechrisAutomaticContinuity`: 76
* `Papers.ComplexityPolishSubgroups20261115.Literature.kechrisWadgeCompleteness`: 3
* `Papers.ComplexityPolishSubgroups20261115.Literature.ostrovskiiPublishedAdjacentStages`: 15
* `Papers.ComplexityPolishSubgroups20261115.Literature.saintRaymondCanonicalFamily`: 20
* `Papers.ComplexityPolishSubgroups20261115.Literature.saintRaymondFrechetLeastFamily`: 2
* `Papers.ComplexityPolishSubgroups20261115.Literature.saintRaymondPublishedMultiplicativeSystem`: 5
* `Papers.ComplexityPolishSubgroups20261115.Literature.saintRaymondScalarClassification`: 18
* `Papers.ComplexityPolishSubgroups20261115.Literature.soleckiFirstStage`: 65

## `22-topological-groups/01-universal-valued-abelian-groups`

Not checked by Lean:

* `Papers.NiemiecUniversalGroups260925151v1.dyadicRoots` (cor:uvg-dyadic-roots): no output
* `Papers.NiemiecUniversalGroups260925151v1.niemiecExoticWhirlyAndExtremelyAmenable` (cor:uvg-extremely-amenable-exotic): no output
* `Papers.NiemiecUniversalGroups260925151v1.niemiecWhirlyAndExtremelyAmenable` (cor:uvg-extremely-amenable-levy): no output
* `Papers.NiemiecUniversalGroups260925151v1.urysohnMonotheticLevyStronglyExotic` (cor:uvg-urysohn): no output
* `Papers.NiemiecUniversalGroups260925151v1.AdmissibleValues` (def:uvg-admissible): no output
* `Papers.NiemiecUniversalGroups260925151v1.QValued` (def:uvg-admissible): no output
* `Papers.NiemiecUniversalGroups260925151v1.AlmostIsometry` (def:uvg-almost-isometry): no output
* `Papers.NiemiecUniversalGroups260925151v1.BoundedExponent` (def:uvg-bounded-exponent): no output
* `Papers.NiemiecUniversalGroups260925151v1.ClassOZero` (def:uvg-class-o-zero): no output
* `Papers.NiemiecUniversalGroups260925151v1.ValuedGroupClassZero` (def:uvg-classes): no output
* `Papers.NiemiecUniversalGroups260925151v1.ValuedGroupClassPositive` (def:uvg-classes): no output
* `Papers.NiemiecUniversalGroups260925151v1.SeparableValuedAbelian` (def:uvg-classes): no output
* `Papers.NiemiecUniversalGroups260925151v1.InValuedClass` (def:uvg-classes): no output
* `Papers.NiemiecUniversalGroups260925151v1.codedEmbeddingConditions` (def:uvg-coded-conditions): no output
* `Papers.NiemiecUniversalGroups260925151v1.formalExpressions` (def:uvg-codes): no output
* `Papers.NiemiecUniversalGroups260925151v1.evaluateCode` (def:uvg-codes): no output
* `Papers.NiemiecUniversalGroups260925151v1.evaluatedCodeFunction` (def:uvg-codes): no output
* `Papers.NiemiecUniversalGroups260925151v1.valuedCompletion` (def:uvg-completion): no output
* `Papers.NiemiecUniversalGroups260925151v1.concentrationFunction` (def:uvg-concentration-function): no output
* `Papers.NiemiecUniversalGroups260925151v1.Exotic` (def:uvg-exotic): no output
* `Papers.NiemiecUniversalGroups260925151v1.exponentCondition` (def:uvg-exponent-condition): no output
* `Papers.NiemiecUniversalGroups260925151v1.Amenable` (def:uvg-extremely-amenable): no output
* `Papers.NiemiecUniversalGroups260925151v1.ExtremelyAmenable` (def:uvg-extremely-amenable): no output
* `Papers.NiemiecUniversalGroups260925151v1.FiniteAbelianClass` (def:uvg-finite-classes): no output
* `Papers.NiemiecUniversalGroups260925151v1.gammaDirectSum` (def:uvg-gamma): no output
* `Papers.NiemiecUniversalGroups260925151v1.gammaFraisse` (def:uvg-gamma): no output
* `Papers.NiemiecUniversalGroups260925151v1.submeasureGroup` (def:uvg-l-zero): no output
* `Papers.NiemiecUniversalGroups260925151v1.LevyGroup` (def:uvg-levy-group): no output
* `Papers.NiemiecUniversalGroups260925151v1.LevySequence` (def:uvg-levy-sequence): no output
* `Papers.NiemiecUniversalGroups260925151v1.Monothetic` (def:uvg-monothetic): no output
* `Papers.NiemiecUniversalGroups260925151v1.topologicalGenerators` (def:uvg-monothetic): no output
* `Papers.NiemiecUniversalGroups260925151v1.rootGroup` (def:uvg-niemiec-group): no output
* `Papers.NiemiecUniversalGroups260925151v1.pruferMultiplicity` (def:uvg-prufer-multiplicity): no output
* `Papers.NiemiecUniversalGroups260925151v1.invariantValues` (def:uvg-space-of-values): no output
* `Papers.NiemiecUniversalGroups260925151v1.invariantValueTopology` (def:uvg-space-of-values): no output
* `Papers.NiemiecUniversalGroups260925151v1.StronglyExotic` (def:uvg-strongly-exotic): no output
* `Papers.NiemiecUniversalGroups260925151v1.BooleanSubmeasure` (def:uvg-submeasure): no output
* `Papers.NiemiecUniversalGroups260925151v1.NonzeroPathologicalSubmeasure` (def:uvg-submeasure): no output
* `Papers.NiemiecUniversalGroups260925151v1.UrysohnSpecification` (def:uvg-urysohn): no output
* `Papers.NiemiecUniversalGroups260925151v1.urysohnSpaces` (def:uvg-urysohn): no output
* `Papers.NiemiecUniversalGroups260925151v1.Value` (def:uvg-value): no output
* `Papers.NiemiecUniversalGroups260925151v1.Semivalue` (def:uvg-value): no output
* `Papers.NiemiecUniversalGroups260925151v1.valueMetric` (def:uvg-value): no output
* `Papers.NiemiecUniversalGroups260925151v1.WhirlyAmenable` (def:uvg-whirly-amenable): no output
* `Papers.NiemiecUniversalGroups260925151v1.valuedAmalgamation` (lem:uvg-amalgamation): no output
* `Papers.NiemiecUniversalGroups260925151v1.amenable_of_denseFiniteOrder` (lem:uvg-dense-torsion-amenable): no output
* `Papers.NiemiecUniversalGroups260925151v1.exactHalvesAnchor` (lem:uvg-exact-halves): no output
* `Papers.NiemiecUniversalGroups260925151v1.gammaExponentHypothesesAnchor` (lem:uvg-gamma-criterion): no output
* `Papers.NiemiecUniversalGroups260925151v1.gamma_relativeExtension` (lem:uvg-gamma-properties): no output
* `Papers.NiemiecUniversalGroups260925151v1.gamma_countable` (lem:uvg-gamma-properties): no output
* `Papers.NiemiecUniversalGroups260925151v1.gamma_locallyFinite` (lem:uvg-gamma-properties): no output
* `Papers.NiemiecUniversalGroups260925151v1.gamma_isAddTorsion` (lem:uvg-gamma-properties): no output
* `Papers.NiemiecUniversalGroups260925151v1.gamma_annihilates` (lem:uvg-gamma-properties): no output
* `Papers.NiemiecUniversalGroups260925151v1.invariantValues_polish` (lem:uvg-space-of-values-polish): no output
* `Papers.NiemiecUniversalGroups260925151v1.invariantValues_nonempty` (lem:uvg-space-of-values-polish): no output
* `Papers.NiemiecUniversalGroups260925151v1.torsion_classOZero` (lem:uvg-torsion-class-o-zero): no output
* `Papers.NiemiecUniversalGroups260925151v1.finiteValue_inClassZero` (lem:uvg-torsion-class-o-zero): no output
* `Papers.NiemiecUniversalGroups260925151v1.finiteExponent_classOZero` (lem:uvg-torsion-class-o-zero): no output
* `Papers.NiemiecUniversalGroups260925151v1.LevyWhirlyExtremeImplications` (lem:uvg-whirly-extremely-amenable): no output
* `Papers.NiemiecUniversalGroups260925151v1.niemiecApproximateCharacterization` (prop:uvg-approximate-criterion): no output
* `Papers.NiemiecUniversalGroups260925151v1.propertiesOfSubmeasureGroup` (prop:uvg-l-zero-properties): no output
* `Papers.NiemiecUniversalGroups260925151v1.genericBoundedCompletionExtremelyAmenable` (thm:uvg-bounded-criterion): no output
* `Papers.NiemiecUniversalGroups260925151v1.ExoticWhirlyImplications` (thm:uvg-exotic-implications): no output
* `Papers.NiemiecUniversalGroups260925151v1.niemiecExtensionProperty` (thm:uvg-extension-property): no output
* `Papers.NiemiecUniversalGroups260925151v1.niemiecExtremelyAmenable` (thm:uvg-extremely-amenable): no output
* `Papers.NiemiecUniversalGroups260925151v1.genericCompletionIsNiemiec` (thm:uvg-generic-completion): no output
* `Papers.NiemiecUniversalGroups260925151v1.niemiecGenericallyMonothetic` (thm:uvg-generically-monothetic): no output
* `Papers.NiemiecUniversalGroups260925151v1.pathologicalSubmeasureExists` (thm:uvg-herer-christensen): no output
* `Papers.NiemiecUniversalGroups260925151v1.niemiecLevy` (thm:uvg-levy): no output
* `Papers.NiemiecUniversalGroups260925151v1.LevyWhirlyExtremeImplications` (thm:uvg-levy-whirly): no output
* `Papers.NiemiecUniversalGroups260925151v1.genericExtremeAmenabilityCriterion` (thm:uvg-melleray-tsankov): no output
* `Papers.NiemiecUniversalGroups260925151v1.niemiecCharacterization` (thm:uvg-niemiec-characterisation): no output
* `Papers.NiemiecUniversalGroups260925151v1.UniversalGroupSpecification` (thm:uvg-niemiec-characterisation): no output
* `Papers.NiemiecUniversalGroups260925151v1.niemiecUrysohnIsometry` (thm:uvg-niemiec-urysohn): no output
* `Papers.NiemiecUniversalGroups260925151v1.submeasureGroupStrongExoticity` (thm:uvg-schneider-solecki): no output
* `Papers.NiemiecUniversalGroups260925151v1.niemiecStronglyExotic` (thm:uvg-strongly-exotic): no output
* `Papers.NiemiecUniversalGroups260925151v1.DiscreteProductConcentration` (thm:uvg-talagrand): no output


## `22-topological-groups/02-ranks-moore-groups`

Not checked by Lean:

* `Papers.PedersenFellMooreRanks.fellRank_eq_omega_mul_add_one` (cor:fmr-fell-rank-form): no output
* `Papers.PedersenFellMooreRanks.groupFellRank_finite_form` (cor:fmr-fell-rank-moore-form): no output
* `Papers.PedersenFellMooreRanks.localConstancyLocus` (def:fmr-derivatives): no output
* `Papers.PedersenFellMooreRanks.weightDerivative` (def:fmr-derivatives): no output
* `Papers.PedersenFellMooreRanks.weightStratum` (def:fmr-derivatives): no output
* `Papers.PedersenFellMooreRanks.infiniteDihedralGroup` (def:fmr-dihedral): no output
* `Papers.PedersenFellMooreRanks.fellConstraintFCSubgroup` (def:fmr-fc-subgroup): no output
* `Papers.PedersenFellMooreRanks.pointFellRank` (def:fmr-fell-rank): no output
* `Papers.PedersenFellMooreRanks.algebraFellRank` (def:fmr-fell-rank): no output
* `Papers.PedersenFellMooreRanks.fellRankData` (def:fmr-fell-rank): no output
* `Papers.PedersenFellMooreRanks.FellSpace` (def:fmr-fell-space): no output
* `Papers.PedersenFellMooreRanks.firstFamilyParameters` (def:fmr-first-family): no output
* `Papers.PedersenFellMooreRanks.firstFamilyAction` (def:fmr-first-family): no output
* `Papers.PedersenFellMooreRanks.firstFamilyGroup` (def:fmr-first-family): no output
* `Papers.PedersenFellMooreRanks.firstFamilyStabilizerKernel` (def:fmr-first-family-codimension): no output
* `Papers.PedersenFellMooreRanks.firstFamilyCodimension` (def:fmr-first-family-codimension): no output
* `Papers.PedersenFellMooreRanks.gammaGroup` (def:fmr-gamma): no output
* `Papers.PedersenFellMooreRanks.GroupAlgebra` (def:fmr-group-cstar-algebra): no output
* `Papers.PedersenFellMooreRanks.groupAlgebraIdentification` (def:fmr-group-cstar-algebra): no output
* `Papers.PedersenFellMooreRanks.groupPedersenData` (def:fmr-group-ranks): no output
* `Papers.PedersenFellMooreRanks.groupFellRank` (def:fmr-group-ranks): no output
* `Papers.PedersenFellMooreRanks.liesOver` (def:fmr-lies-over): no output
* `Papers.PedersenFellMooreRanks.semidirectDualData` (def:fmr-lies-over): no output
* `Papers.PedersenFellMooreRanks.semidirectStabilizer` (def:fmr-lies-over): no output
* `Papers.PedersenFellMooreRanks.linearDualAction` (def:fmr-linear-dual-action): no output
* `Papers.PedersenFellMooreRanks.littleGroupInduction` (def:fmr-little-group): no output
* `Papers.PedersenFellMooreRanks.orderRankData` (def:fmr-order-rank): no output
* `Papers.PedersenFellMooreRanks.algebraPedersenData` (def:fmr-pedersen-rank): no output
* `Papers.PedersenFellMooreRanks.pedersenWeight` (def:fmr-pedersen-weight): no output
* `Papers.PedersenFellMooreRanks.positiveElementWeight` (def:fmr-positive-element-weight): no output
* `Papers.PedersenFellMooreRanks.PositiveLocalSection` (def:fmr-positive-local-section): no output
* `Papers.PedersenFellMooreRanks.localSectionOrderRank` (def:fmr-positive-local-section): no output
* `Papers.PedersenFellMooreRanks.PreliminarySpace` (def:fmr-preliminary-space): no output
* `Papers.PedersenFellMooreRanks.secondFamilyGroup` (def:fmr-second-family): no output
* `Papers.PedersenFellMooreRanks.distinguishedRepresentation` (def:fmr-tau): no output
* `Papers.PedersenFellMooreRanks.IsTypeIAlgebra` (def:fmr-type-i-preliminary): no output
* `Papers.PedersenFellMooreRanks.IsPreliminaryAlgebra` (def:fmr-type-i-preliminary): no output
* `Papers.PedersenFellMooreRanks.IsMooreGroup` (def:fmr-type-i-preliminary): no output
* `Papers.PedersenFellMooreRanks.IsTypeIGroup` (def:fmr-type-i-preliminary): no output
* `Papers.PedersenFellMooreRanks.GroupUnitaryRepresentation` (def:fmr-unitary-dual): no output
* `Papers.PedersenFellMooreRanks.UnitaryDual` (def:fmr-unitary-dual): no output
* `Papers.PedersenFellMooreRanks.AlgebraDual` (def:fmr-unitary-dual): no output
* `Papers.PedersenFellMooreRanks.weakContainmentData` (def:fmr-weak-containment): no output
* `Papers.PedersenFellMooreRanks.Weight` (def:fmr-weight): no output
* `Papers.PedersenFellMooreRanks.weightSupportData` (def:fmr-weight): no output
* `Papers.PedersenFellMooreRanks.CitedClaims.archboldKaniuthMultiplicityStatement` (lem:fmr-archbold-kaniuth): no output
* `Papers.PedersenFellMooreRanks.coefficientKernelWeakContainmentStatement` (lem:fmr-coefficient-kernel): no output
* `Papers.PedersenFellMooreRanks.compactIrreducible_finiteDimensional` (lem:fmr-compact-groups): no output
* `Papers.PedersenFellMooreRanks.compactFullDualDiscreteStatement` (lem:fmr-compact-groups): no output
* `Papers.PedersenFellMooreRanks.compactDual_discrete` (lem:fmr-compact-groups): no output
* `Papers.PedersenFellMooreRanks.preliminary_derivative_exhausts` (lem:fmr-derivative-exhaustion): no output
* `Papers.PedersenFellMooreRanks.preliminary_stratum_polish` (lem:fmr-derivative-exhaustion): no output
* `Papers.PedersenFellMooreRanks.disjointOpen_order_bound` (lem:fmr-disjoint-open): no output
* `Papers.PedersenFellMooreRanks.fcSubgroup_open_finiteIndex_of_isMoore` (lem:fmr-fc-subgroup-open): no output
* `Papers.PedersenFellMooreRanks.fellDerivativeHomogeneousLocalFormStatement` (lem:fmr-fell-homogeneous): no output
* `Papers.PedersenFellMooreRanks.fellRank_eq_inf_pointSectionRank` (lem:fmr-fell-rank-at-point): no output
* `Papers.PedersenFellMooreRanks.finiteWeight_rank_bounds` (lem:fmr-finite-weight): no output
* `Papers.PedersenFellMooreRanks.firstFamily_stabilizer_le_vectorGroup` (lem:fmr-first-family-stabiliser): no output
* `Papers.PedersenFellMooreRanks.mooreFrobeniusMultiplicityBound` (lem:fmr-frobenius-bound): no output
* `Papers.PedersenFellMooreRanks.CitedClaims.blackadarFullGroupCStarRepresentationStatement` (lem:fmr-group-cstar-representations): no output
* `Papers.PedersenFellMooreRanks.CitedClaims.murphyHereditaryDualStatement` (lem:fmr-hereditary-dual): no output
* `Papers.PedersenFellMooreRanks.CitedClaims.blackadarHereditaryGeneratedStatement` (lem:fmr-hereditary-generated): no output
* `Papers.PedersenFellMooreRanks.CitedClaims.blackadarHereditaryIdealCorrespondenceStatement` (lem:fmr-hereditary-ideals): no output
* `Papers.PedersenFellMooreRanks.CitedClaims.murphyHereditaryRepresentationStatement` (lem:fmr-hereditary-representation): no output
* `Papers.PedersenFellMooreRanks.sectionSubalgebra_weightedDual` (lem:fmr-hereditary-section): no output
* `Papers.PedersenFellMooreRanks.blackadarClosedIdealHullKernelStatement` (lem:fmr-ideals-open-sets): no output
* `Papers.PedersenFellMooreRanks.exists_convergent_liesOver_lifts` (lem:fmr-lifting-limits): no output
* `Papers.PedersenFellMooreRanks.liesOver_clusterPoints` (lem:fmr-limits-lie-over): no output
* `Papers.PedersenFellMooreRanks.littleGroup_multiplicity` (lem:fmr-little-group-multiplicity): no output
* `Papers.PedersenFellMooreRanks.polish_of_locallyConstant` (lem:fmr-locally-constant-polish): no output
* `Papers.PedersenFellMooreRanks.CitedClaims.mooreFiniteIndexStatement` (lem:fmr-moore-finite-index): no output
* `Papers.PedersenFellMooreRanks.moore_openFiniteIndex_iff_source` (lem:fmr-moore-finite-index): no output
* `Papers.PedersenFellMooreRanks.mooreInverseLimitStructureStatement` (lem:fmr-moore-structure): no output
* `Papers.PedersenFellMooreRanks.exists_open_rank_eq_pointRank` (lem:fmr-neighbourhood-realises): no output
* `Papers.PedersenFellMooreRanks.openRestriction` (lem:fmr-open-restriction): no output
* `Papers.PedersenFellMooreRanks.CitedClaims.lee_openSubgroupCStarEmbedding_exists` (lem:fmr-open-subgroup-embedding): no output
* `Papers.PedersenFellMooreRanks.blackadarQuotientPositiveLift` (lem:fmr-positive-lift): no output
* `Papers.PedersenFellMooreRanks.blackadar_finiteIrreducibles_are_liminal` (lem:fmr-preliminary-liminal): no output
* `Papers.PedersenFellMooreRanks.primitiveDualFellSpaceStatement` (lem:fmr-primitive-dual-fell): no output
* `Papers.PedersenFellMooreRanks.productDualIdentification` (lem:fmr-product-duals): no output
* `Papers.PedersenFellMooreRanks.choi_productGroupAlgebra_exists` (lem:fmr-product-duals): no output
* `Papers.PedersenFellMooreRanks.choi_productDual_exists` (lem:fmr-product-duals): no output
* `Papers.PedersenFellMooreRanks.fellRank_product` (lem:fmr-product-fell): no output
* `Papers.PedersenFellMooreRanks.pedersenPointOrder_product` (lem:fmr-product-pedersen): no output
* `Papers.PedersenFellMooreRanks.fellRank_le_omega_sectionOrder_add_one` (lem:fmr-rank-one-reduction): no output
* `Papers.PedersenFellMooreRanks.spaceRank_le_omega_order` (lem:fmr-rank-order-bounds): no output
* `Papers.PedersenFellMooreRanks.restrictionWeakContainment_isClosed` (lem:fmr-restriction-closed): no output
* `Papers.PedersenFellMooreRanks.restrictionWeakContainment_preserved_by_family` (lem:fmr-restriction-weak-containment): no output
* `Papers.PedersenFellMooreRanks.semidirectGroup_moore` (lem:fmr-semidirect-moore): no output
* `Papers.PedersenFellMooreRanks.strictlyPositiveInIdeal_exists` (lem:fmr-strictly-positive): no output
* `Papers.PedersenFellMooreRanks.typeIKernelCharacterizationStatement` (lem:fmr-type-i-kernels): no output
* `Papers.PedersenFellMooreRanks.unitaryStrongOperatorTopology_eq_weakOperatorTopology` (lem:fmr-unitary-topologies): no output
* `Papers.PedersenFellMooreRanks.upperMultiplicityOfPureState_eq_of_unitary` (lem:fmr-upper-multiplicity-states): no output
* `Papers.PedersenFellMooreRanks.naturalAlgebraDimension_weight_inequality` (lem:fmr-weight-inequalities): no output
* `Papers.PedersenFellMooreRanks.positiveElementWeight_weight_inequality` (lem:fmr-weight-inequalities): no output
* `Papers.PedersenFellMooreRanks.compactGroup_pedersenRank_le_omega` (prop:fmr-compact-ranks): no output
* `Papers.PedersenFellMooreRanks.compactGroup_fellRank` (prop:fmr-compact-ranks): no output
* `Papers.PedersenFellMooreRanks.dihedral_pedersen_length_rank` (prop:fmr-dihedral-ranks): no output
* `Papers.PedersenFellMooreRanks.dihedral_rankPair` (prop:fmr-dihedral-ranks): no output
* `Papers.PedersenFellMooreRanks.fellRank_le_pedersenRank` (prop:fmr-fell-below-pedersen): no output
* `Papers.PedersenFellMooreRanks.pedersenRank_lower_bound_of_fellRank` (prop:fmr-fell-constraint): no output
* `Papers.PedersenFellMooreRanks.withDihedralFactors_pedersenRank` (prop:fmr-fell-rank-one-products): no output
* `Papers.PedersenFellMooreRanks.withDihedralFactors_fellRank` (prop:fmr-fell-rank-one-products): no output
* `Papers.PedersenFellMooreRanks.rankPairRealizableByProducts_su2` (prop:fmr-fell-rank-one-products): no output
* `Papers.PedersenFellMooreRanks.firstFamily_fellRank` (prop:fmr-first-family-fell): no output
* `Papers.PedersenFellMooreRanks.firstFamily_pedersenRank` (prop:fmr-first-family-pedersen): no output
* `Papers.PedersenFellMooreRanks.gamma_rankPair` (prop:fmr-gamma-ranks): no output
* `Papers.PedersenFellMooreRanks.fellRank_bound_of_upperMultiplicity` (prop:fmr-multiplicity-fell-bound): no output
* `Papers.PedersenFellMooreRanks.firstFamily_times_su2_ranks` (prop:fmr-remaining-pairs): no output
* `Papers.PedersenFellMooreRanks.secondFamily_dihedral_times_su2_ranks` (prop:fmr-remaining-pairs): no output
* `Papers.PedersenFellMooreRanks.secondFamily_dihedral_times_gamma_ranks` (prop:fmr-remaining-pairs): no output
* `Papers.PedersenFellMooreRanks.secondFamily_ranks` (prop:fmr-second-family): no output
* `Papers.PedersenFellMooreRanks.su2_rankPair` (prop:fmr-su2-ranks): no output
* `Papers.PedersenFellMooreRanks.classification` (thm:fmr-classification): no output
* `Papers.PedersenFellMooreRanks.pahorFullC0Statement` (thm:fmr-pahor): no output
* `Papers.PedersenFellMooreRanks.pahorStatement` (thm:fmr-pahor): no output
* `Papers.PedersenFellMooreRanks.pedersenLength_lt_omega` (thm:fmr-pedersen-length-bound): no output
* `Papers.PedersenFellMooreRanks.pedersenRank_lt_omega_sq` (thm:fmr-pedersen-rank-bound): no output
* `Papers.PedersenFellMooreRanks.CitedClaims.robertsonStatement` (thm:fmr-robertson): no output
* `Toolkit.Tricks.Topology.isMoore_iff_exists_characteristic_finiteIndex` (thm:fmr-robertson): no output
* `Papers.PedersenFellMooreRanks.upperMultiplicityCharacterization` (thm:fmr-upper-multiplicity): no output
* `Papers.PedersenFellMooreRanks.archboldSomersetSpielberg_theorem_2_5_upperMultiplicity_rank_characterization` (thm:fmr-upper-multiplicity): no output


## `46-functional-analysis/01-dixmier-problem-spectra`

Not checked by Lean:

* `Toolkit.Tricks.Analysis.Normed.IrreducibleRepresentation` (def:dsp-spectrum): no output
* `Toolkit.Foundations.Operator.Schatten.powers_stormer_lemma_4_1` (thm:dsp-powers-stormer): no output
* `Toolkit.Foundations.Operator.Schatten.palmer_theorem_9_1_32` (thm:dsp-schatten-ideals): no output
* `Toolkit.Foundations.Operator.Schatten.palmer_theorem_9_1_35` (thm:dsp-schatten-ideals): no output
* `Toolkit.Foundations.Operator.Schatten.palmer_theorem_9_1_39` (thm:dsp-schatten-ideals): no output

Axioms beyond the standard ones, with the number of linked declarations that depend on each:

* `Papers.DixmierSpectra260926319v2.Certificate.CollapseS2BorelGraphSelector.kechris1995_corollary_15_2_lusin_souslin`: 16
* `Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredCountableDensityBridge.murphy_3_1_6_starHom_range_closed`: 2
* `Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredCountableDensityBridge.murphy_4_1_12_irreducible_iff_strongOperatorDense`: 16
* `Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredCountableDensityBridge.murphy_4_3_3_3_kaplansky_unitBall_strongDense`: 2
* `Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredSourceBallLift.murphy_3_1_4_closedIdeal_quotient_cstar`: 2
* `Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredSourceBallLift.murphy_3_1_5_injective_starAlgHom_isometric`: 2
* `Papers.DixmierSpectra260926319v2.Certificate.araExelKatsura2013_corollary_5_3_exact_regular_crossedProduct`: 3
* `Papers.DixmierSpectra260926319v2.Certificate.archboldSpielberg1994_corollary_theorem_1_simple_reducedPointCrossedProduct`: 3
* `Papers.DixmierSpectra260926319v2.Certificate.beckerKechris1996_corollary_5_1_6`: 8
* `Papers.DixmierSpectra260926319v2.Certificate.beckerKechris1996_theorem_5_1_3_b`: 8
* `Papers.DixmierSpectra260926319v2.Certificate.beckerKechris1996_theorem_5_2_1`: 5
* `Papers.DixmierSpectra260926319v2.Certificate.bhv2008_example_1_7_4_i_SL3Z`: 8
* `Papers.DixmierSpectra260926319v2.Certificate.bhv2008_proposition_1_2_1_discrete`: 6
* `Papers.DixmierSpectra260926319v2.Certificate.bhv2008_theorem_1_1_6_amenable_propertyT_finite`: 3
* `Papers.DixmierSpectra260926319v2.Certificate.brownOzawa2008_exercise_4_1_4_invariantProbabilityExpectation`: 3
* `Papers.DixmierSpectra260926319v2.Certificate.brownOzawa2008_theorem_3_8_7_CE_Kirchberg`: 3
* `Papers.DixmierSpectra260926319v2.Certificate.derezinskiGerard_theorem_6_29_intertwiner_space`: 9
* `Papers.DixmierSpectra260926319v2.Certificate.derezinskiGerard_theorem_6_36_gns_uniqueness`: 13
* `Papers.DixmierSpectra260926319v2.Certificate.doughertyJacksonKechris1994_proposition_1_8`: 2
* `Papers.DixmierSpectra260926319v2.Certificate.farah2011_proposition_3_car_reduction_of_nonsmooth`: 3
* `Papers.DixmierSpectra260926319v2.Certificate.farah_proposition_7_pure_state_equivalence_closed_cover`: 4
* `Papers.DixmierSpectra260926319v2.Certificate.glimm1961_theorem_1_a2_a5`: 3
* `Papers.DixmierSpectra260926319v2.Certificate.glimm1961_theorem_2_a1_a3`: 3
* `Papers.DixmierSpectra260926319v2.Certificate.glimmKadison_corollary_7_unitary_transitivity`: 6
* `Papers.DixmierSpectra260926319v2.Certificate.glimmKadison_corollary_8_pure_state_conjugacy`: 4
* `Papers.DixmierSpectra260926319v2.Certificate.guentnerHigsonWeinberger2005_theorem_6_exact_reduced_linear_group`: 3
* `Papers.DixmierSpectra260926319v2.Certificate.kechris1995_example_9B_4_strongUnitaryPolish`: 8
* `Papers.DixmierSpectra260926319v2.Certificate.kechris1995_example_9B_6_strongUnitaryPolish`: 8
* `Papers.DixmierSpectra260926319v2.Certificate.kechris1995_theorem_16_1_comeager_sections`: 8
* `Papers.DixmierSpectra260926319v2.Certificate.kechris1995_theorem_18_10_lusin_novikov`: 8
* `Papers.DixmierSpectra260926319v2.Certificate.kechris1995_theorem_8_41_kuratowski_ulam`: 8
* `Papers.DixmierSpectra260926319v2.Certificate.kechrisCBER_theorem_2_3_feldmanMoore`: 5
* `Papers.DixmierSpectra260926319v2.Certificate.kechrisCBER_theorem_5_10`: 2
* `Papers.DixmierSpectra260926319v2.Certificate.kechrisMacdonald2016_lemma_3_8`: 8
* `Papers.DixmierSpectra260926319v2.Certificate.kirchbergWassermann1999_theorem_5_2_exact_regular_action_sequences`: 3
* `Papers.DixmierSpectra260926319v2.Certificate.lance1973_theorem_4_2_reduced_nuclear_iff_amenable`: 3
* `Papers.DixmierSpectra260926319v2.Certificate.murphy1990_theorem_6_1_3_simple_of_dense_full_matrix_stages`: 3
* `Papers.DixmierSpectra260926319v2.Certificate.murphy1990_theorem_6_3_11_nuclear_of_dense_full_matrix_stages`: 3
* `Papers.DixmierSpectra260926319v2.Certificate.murphy1990_theorem_6_4_15_commutative_nuclear`: 3
* `Papers.DixmierSpectra260926319v2.Certificate.murphy1990_theorem_6_4_18_exists_least_cstar_tensor_norm`: 9
* `Papers.DixmierSpectra260926319v2.Certificate.murphy1990_theorem_6_5_1_minimal_tensor_map_contractive`: 8
* `Papers.DixmierSpectra260926319v2.Certificate.murphy1990_theorem_6_5_2_exact_of_nuclear`: 4
* `Toolkit.Foundations.Operator.Schatten.palmer_theorem_9_1_32`: 8
* `Toolkit.Foundations.Operator.Schatten.palmer_theorem_9_1_35`: 8
* `Toolkit.Foundations.Operator.Schatten.palmer_theorem_9_1_39`: 5
* `Toolkit.Foundations.Operator.Schatten.powers_stormer_lemma_4_1`: 7

## `46-functional-analysis/02-liminary-c-star-algebras`

Not checked by Lean:

* `Toolkit.Foundations.Operator.IsCompactOperator.star` (lem:lim-adjoint-compact): no output
* `Toolkit.Foundations.Operator.finiteDimensional_closure_range_of_isCompactOperator_mul_eq` (lem:lim-compact-fixed-range): no output
* `Toolkit.Foundations.Operator.isCompactOperator_mem_of_rankOne_mem` (lem:lim-compacts-from-rank-one): no output
* `Toolkit.Foundations.Algebra.Module.End.isSimpleRing_of_finiteDimensional` (lem:lim-matrix-simple): no output
* `Toolkit.Foundations.Topology.OnePoint.secondCountableTopology` (lem:lim-one-point-second-countable): no output
* `Toolkit.Foundations.Operator.norm_add_eq_max_of_star_mul_eq_zero` (lem:lim-orthogonal-norm): no output
* `Toolkit.Foundations.Operator.IsSelfAdjoint.closure_range_mul_self` (lem:lim-range-square): no output
* `Toolkit.Foundations.Operator.isCompactOperator_rankOne` (lem:lim-rank-one-compact): no output

Links "assumed, not proved" whose declaration rests on no axiom, so that the cited result enters as a hypothesis (the page should say so):

* `Papers.LiminaryCharacterization20261113.FellHomogeneousLocalTriviality` (thm:lim-fell-local-triviality)
* `Papers.LiminaryCharacterization20261113.PrimitiveSpectrumBaire` (thm:lim-prim-baire)
* `Papers.LiminaryCharacterization20261113.HidaKoszmiderScatteredCriterion` (thm:lim-scattered-criterion)
* `Papers.LiminaryCharacterization20261113.ArchboldSomersetTraceEstimate` (thm:lim-trace-estimate)

Axioms beyond the standard ones, with the number of linked declarations that depend on each:

* `Papers.LiminaryCharacterization20261113.blackadar_full_hereditary_representation_induction`: 17
* `Papers.LiminaryCharacterization20261113.blackadar_primitive_spectrum_baire`: 21
* `Papers.LiminaryCharacterization20261113.blackadar_separable_dense_sandwich_exists`: 22
