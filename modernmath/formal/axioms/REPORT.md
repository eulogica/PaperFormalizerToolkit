# Axioms of the linked declarations, as Lean reports them

Written by `modernmath/tools/axiom_compare.py` from the output of `modernmath/tools/axiom-check.ps1` in `formal/axioms/output/`. Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are not listed.

```
commit: 6f9bef5cf468745e4a2de31e6e73b8d4e6c6edf2
lean: Lean (version 4.33.0, x86_64-w64-windows-gnu, commit d8b18978322de05a8f3dba51ef03cf5461676c17, Release)
date: 2026-12-27 19:02 UTC
minutes: 19

groups:
  ComplexityPolishSubgroups20261115 : 158 of 158 printed together (lean exit code 0)
  DixmierSpectra260926319v2 : 97 of 97 printed together (lean exit code 0)
  LiminaryCharacterization20261113 : 107 of 107 printed together (lean exit code 0)
  NiemiecUniversalGroups260925151v1 : 76 of 76 printed together (lean exit code 0)
  PedersenFellMooreRanks : 121 of 121 printed together (lean exit code 0)
  Toolkit : 14 of 14 printed together (lean exit code 0)

failures:
  axiom_compare.py did not run to the end (exit code 1)
```

| page | linked | checked | with `sorryAx` | other axioms used | not named on the page | "no axioms" notes contradicted | proofs from their own statement | assumed as hypotheses |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `03-mathematical-logic/01-complexity-classes-polish-subgroups` | 158 | 158 | 0 | 16 | 0 | 0 | 0 | 0 |
| `22-topological-groups/01-universal-valued-abelian-groups` | 77 | 77 | 0 | 0 | 0 | 0 | 0 | 13 |
| `22-topological-groups/02-ranks-moore-groups` | 122 | 122 | 0 | 31 | 0 | 0 | 0 | 10 |
| `46-functional-analysis/01-dixmier-problem-spectra` | 105 | 105 | 0 | 46 | 0 | 0 | 0 | 0 |
| `46-functional-analysis/02-liminary-c-star-algebras` | 115 | 115 | 0 | 3 | 0 | 0 | 0 | 4 |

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

Links "assumed, not proved" whose declaration rests on no axiom, so that the cited result enters as a hypothesis (the page should say so):

* `Papers.NiemiecUniversalGroups260925151v1.valuedAmalgamation` (lem:uvg-amalgamation)
* `Papers.NiemiecUniversalGroups260925151v1.LevyWhirlyExtremeImplications` (lem:uvg-whirly-extremely-amenable)
* `Papers.NiemiecUniversalGroups260925151v1.niemiecApproximateCharacterization` (prop:uvg-approximate-criterion)
* `Papers.NiemiecUniversalGroups260925151v1.ExoticWhirlyImplications` (thm:uvg-exotic-implications)
* `Papers.NiemiecUniversalGroups260925151v1.niemiecExtensionProperty` (thm:uvg-extension-property)
* `Papers.NiemiecUniversalGroups260925151v1.pathologicalSubmeasureExists` (thm:uvg-herer-christensen)
* `Papers.NiemiecUniversalGroups260925151v1.LevyWhirlyExtremeImplications` (thm:uvg-levy-whirly)
* `Papers.NiemiecUniversalGroups260925151v1.genericExtremeAmenabilityCriterion` (thm:uvg-melleray-tsankov)
* `Papers.NiemiecUniversalGroups260925151v1.niemiecCharacterization` (thm:uvg-niemiec-characterisation)
* `Papers.NiemiecUniversalGroups260925151v1.UniversalGroupSpecification` (thm:uvg-niemiec-characterisation)
* `Papers.NiemiecUniversalGroups260925151v1.niemiecUrysohnIsometry` (thm:uvg-niemiec-urysohn)
* `Papers.NiemiecUniversalGroups260925151v1.submeasureGroupStrongExoticity` (thm:uvg-schneider-solecki)
* `Papers.NiemiecUniversalGroups260925151v1.DiscreteProductConcentration` (thm:uvg-talagrand)


## `22-topological-groups/02-ranks-moore-groups`

Links "assumed, not proved" whose declaration rests on no axiom, so that the cited result enters as a hypothesis (the page should say so):

* `Papers.PedersenFellMooreRanks.CitedClaims.murphyHereditaryDualStatement` (lem:fmr-hereditary-dual)
* `Papers.PedersenFellMooreRanks.CitedClaims.blackadarHereditaryGeneratedStatement` (lem:fmr-hereditary-generated)
* `Papers.PedersenFellMooreRanks.CitedClaims.blackadarHereditaryIdealCorrespondenceStatement` (lem:fmr-hereditary-ideals)
* `Papers.PedersenFellMooreRanks.CitedClaims.murphyHereditaryRepresentationStatement` (lem:fmr-hereditary-representation)
* `Papers.PedersenFellMooreRanks.CitedClaims.mooreFiniteIndexStatement` (lem:fmr-moore-finite-index)
* `Papers.PedersenFellMooreRanks.mooreInverseLimitStructureStatement` (lem:fmr-moore-structure)
* `Papers.PedersenFellMooreRanks.primitiveDualFellSpaceStatement` (lem:fmr-primitive-dual-fell)
* `Papers.PedersenFellMooreRanks.typeIKernelCharacterizationStatement` (lem:fmr-type-i-kernels)
* `Papers.PedersenFellMooreRanks.CitedClaims.robertsonStatement` (thm:fmr-robertson)
* `Papers.PedersenFellMooreRanks.upperMultiplicityCharacterization` (thm:fmr-upper-multiplicity)

Axioms beyond the standard ones, with the number of linked declarations that depend on each:

* `Papers.PedersenFellMooreRanks.ClosedStarIdeal.quotientCStarStructure`: 17
* `Papers.PedersenFellMooreRanks.ClosedStarIdeal.quotientMap`: 17
* `Papers.PedersenFellMooreRanks.ClosedStarIdeal.quotientMap_spec`: 17
* `Papers.PedersenFellMooreRanks.archboldKaniuthMultiplicityStatement`: 7
* `Papers.PedersenFellMooreRanks.archboldSomersetSpielberg_theorem_2_5_upperMultiplicity_rank_characterization`: 9
* `Papers.PedersenFellMooreRanks.blackadarClosedIdealHullKernelStatement`: 17
* `Papers.PedersenFellMooreRanks.blackadarFullGroupCStarAnalytic_source`: 23
* `Papers.PedersenFellMooreRanks.blackadarHereditaryGeneratedStatement`: 16
* `Papers.PedersenFellMooreRanks.blackadarHereditaryIdealCorrespondenceStatement`: 16
* `Papers.PedersenFellMooreRanks.blackadar_finiteIrreducibles_are_liminal`: 21
* `Papers.PedersenFellMooreRanks.blackadar_full_group_representation_classes_equiv_exists`: 23
* `Papers.PedersenFellMooreRanks.blackadar_haarL1_group_algebra_exists`: 43
* `Papers.PedersenFellMooreRanks.blackadar_integrated_form_nondegenerate`: 40
* `Papers.PedersenFellMooreRanks.blackadar_integrated_l1_form_exists`: 43
* `Papers.PedersenFellMooreRanks.choi_productDual_exists`: 11
* `Papers.PedersenFellMooreRanks.choi_productGroupAlgebra_exists`: 9
* `Papers.PedersenFellMooreRanks.compactDual_discrete`: 10
* `Papers.PedersenFellMooreRanks.fellHomogeneousLocalFormStatement`: 15
* `Papers.PedersenFellMooreRanks.lee_openSubgroupCStarEmbedding_exists`: 1
* `Papers.PedersenFellMooreRanks.mooreFiniteAbelianSemidirectProduct_source`: 15
* `Papers.PedersenFellMooreRanks.moore_openFiniteIndex_iff_source`: 7
* `Papers.PedersenFellMooreRanks.murphyHereditaryDualStatement`: 16
* `Papers.PedersenFellMooreRanks.murphyHereditaryRepresentationStatement`: 16
* `Papers.PedersenFellMooreRanks.naturalAlgebraDimension_weight_inequality`: 22
* `Papers.PedersenFellMooreRanks.pahor_full_c0_source`: 6
* `Papers.PedersenFellMooreRanks.pedersenStrictlyPositiveInNonzeroIdealStatement`: 18
* `Papers.PedersenFellMooreRanks.positiveElementWeight_weight_inequality`: 19
* `Papers.PedersenFellMooreRanks.restrictionWeakContainment_preserved_by_family`: 7
* `Papers.PedersenFellMooreRanks.robertsonStatement`: 19
* `Papers.PedersenFellMooreRanks.separableCStarDualTopology_source`: 26
* `Papers.PedersenFellMooreRanks.upperMultiplicityOfPureState_eq_of_unitary`: 8

## `46-functional-analysis/01-dixmier-problem-spectra`

No problems.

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
* `Toolkit.Foundations.Operator.Schatten.palmer_theorem_9_1_32`: 10
* `Toolkit.Foundations.Operator.Schatten.palmer_theorem_9_1_35`: 10
* `Toolkit.Foundations.Operator.Schatten.palmer_theorem_9_1_39`: 6
* `Toolkit.Foundations.Operator.Schatten.powers_stormer_lemma_4_1`: 8

## `46-functional-analysis/02-liminary-c-star-algebras`

Links "assumed, not proved" whose declaration rests on no axiom, so that the cited result enters as a hypothesis (the page should say so):

* `Papers.LiminaryCharacterization20261113.FellHomogeneousLocalTriviality` (thm:lim-fell-local-triviality)
* `Papers.LiminaryCharacterization20261113.PrimitiveSpectrumBaire` (thm:lim-prim-baire)
* `Papers.LiminaryCharacterization20261113.HidaKoszmiderScatteredCriterion` (thm:lim-scattered-criterion)
* `Papers.LiminaryCharacterization20261113.ArchboldSomersetTraceEstimate` (thm:lim-trace-estimate)

Axioms beyond the standard ones, with the number of linked declarations that depend on each:

* `Papers.LiminaryCharacterization20261113.blackadar_full_hereditary_representation_induction`: 17
* `Papers.LiminaryCharacterization20261113.blackadar_primitive_spectrum_baire`: 21
* `Papers.LiminaryCharacterization20261113.blackadar_separable_dense_sandwich_exists`: 22
