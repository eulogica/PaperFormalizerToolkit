# FM-63 source map — atomic rank-recursion comparison

**Update, December 2026.** The results of Jech listed below are now theorems, not axioms. See [`doc/proved-source-results.md`](../proved-source-results.md) for the results that are proved and those that are still assumed. The rest of this file is an older record.

## Published premises actually used

| Lean source gate | Published source | Use in FM-63 |
| --- | --- | --- |
| `Toolkit.Foundations.SetTheory.JechRank.jech_ch6_lemma6_3_definable_rank` | Thomas Jech, *Set Theory: The Third Millennium Edition*, revised and expanded, Springer (2003), §6, Lemma 6.3, pp. 64–65. [DOI](https://doi.org/10.1007/3-540-44761-X) | Supplies the definable ordinal rank whose name-pair ordering contains every atomic dependency edge on the hereditary domain. The Lean gate is explicitly the as-used definable-rank corollary, not a rank-graph or forcing theorem. |
| `Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion.jech_ch6_theorem6_11_model_relative` | Jech, *Set Theory*, 3rd ed. (2003), §6, Theorem 6.11, printed p. 68 (scanned PDF p. 73). | Supplies existence/uniqueness of the model-coded recursion graph on the set-sized pair domain. FM-63 uses its uniqueness to compare the broad-rank graph with the exact-dependency graph. |

These are distinct published results with separate names. The model-relative interface is the only Jech 6.11 interface consumed by this module; the Toolkit external recursion gate is an alternative interface to the same theorem, not an additional source result.

## Results represented, not yet used as source axioms

Jech’s *Set Theory*, §14, equations (14.15)–(14.16), printed p. 209, defines the Boolean-name rank and atomic membership/equality recursion on rank pairs. Corazza, “Forcing with Non-wellfounded Models,” *Australasian Journal of Logic* 5 (2007), §2, printed pp. 27–28, describes the internal atomic valuation by the same rank-pair recursion ([published article](https://ojs.victoria.ac.nz/ajl/article/download/1784/1635/15319)). The Toolkit’s selected atomic valuation and rank-comparison proof represent this construction, but do not assert that the source rank and Toolkit’s decreasing certificate rank coincide.

The corresponding derivations remain flagged for exact statement-level review against Jech Lemmas 14.15–14.17 and Corazza Theorems 12–13. If a checked proof reproduces one of those arguments, replace the reproduced proof in the paper certificate with one separately named, precisely source-matched axiom per distinct published result. FM-62’s locality lemma itself has no corresponding literature premise.

## Scope

The proved comparison is on a represented hereditary set of internal names and its coded pair domain. It does not create a model-coded graph on the proper class of all names, construct generic extensions, prove quotient truth, or supply the full Sacks iteration. Thus it does not clear PaperFormalizer’s F2 architecture flag.
