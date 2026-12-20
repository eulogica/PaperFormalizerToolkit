# Hilbert word-space foundations for the Dixmier spectra certificate

The four Toolkit modules give the Hilbert-space word-operator part of Fock induction and vacuum compression in §9 of the paper. Their proofs use Mathlib's Hilbert sums, adjoints, and continuous linear maps. Check 141 verified their endpoint declarations with the three standard Lean axioms.

| Toolkit module | Verified result |
| --- | --- |
| `L2Embedding` | Extension by zero along an injection is a linear isometry. Its adjoint restricts the coordinates. |
| `HilbertWordCreation` | Prefixing a letter gives a creation isometry. The common kernel of all creation adjoints is the empty-word summand. |
| `HilbertWordDecomposition` | The vacuum and nonempty-word inclusions are orthogonal, and their two projections sum to the identity. |
| `HilbertWordIntertwiner` | Creation-and-annihilation intertwiners act at every word by their vacuum compression, and every such pointwise operator intertwines the two families. |

Check 142 built the complete Toolkit with all four modules exported. The index adds 39 declarations and retains the previous 361. Proof audit: `{workspace}/output/dixmier-spectra-2609.26319v2-audit/DixmierZFEndpoint-kernel-check-141.log:139` · Toolkit build: `{workspace}/output/dixmier-spectra-2609.26319v2-audit/DixmierZFEndpoint-kernel-check-142.log` · [Toolkit index](<../toolkit_index.json>).

The full application uses the correspondence and Toeplitz identification of Kumjian's Proposition 2.1, the tensor-power identification in Remark 2.2, and the structural result in Theorem 2.8. The exact and nuclear applications cite Katsura's Theorems 7.1 and 7.2 respectively. These five results have separately recorded proof uses in the paper ledger. [Kumjian](https://msp.org/pjm/2004/217-2/pjm-v217-n2-p06-p.pdf) · [Katsura](https://doi.org/10.1016/j.jfa.2004.03.010) · Formalization map: `{workspace}/output/dixmier-spectra-2609.26319v2-audit/formalization-map.md`.


## Coefficient action and naturality

Checks 146, 148 and 149 verify five additional reusable modules.

| Toolkit module | Verified result |
| --- | --- |
| `L2ProductIndex` | A nested square-summable Hilbert sum is linearly isometric to the sum over the product index. |
| `HilbertSumOperators` | Amplification to a Hilbert sum preserves composition and adjoints. It sends linear isometric equivalences to linear isometric equivalences. |
| `HilbertWordLeadingRepresentation` | A coefficient representation acts on the first letter of each nonempty word. |
| `HilbertWordCoefficientRepresentation` | The word representation combines the leading-letter action with the original coefficient representation on the vacuum. |
| `HilbertWordCoefficientNaturality` | Across two Hilbert spaces, intertwiners for coefficient operators, creations and adjoints correspond to intertwiners for the original representations by vacuum compression. |

The endpoint audit uses only Lean's three standard axioms. The modules are exported in the updated foundations source. Check 152 rebuilt the Toolkit. The index now has 431 declarations in 33 modules, including these five modules and every previously indexed entry. The comparison with the manuscript's correspondence Fock module still requires Kumjian's named source results and the Lean construction of the Toeplitz representation. Amplification audit: `{workspace}/output/dixmier-spectra-2609.26319v2-audit/DixmierZFEndpoint-kernel-check-146.log:91` · Coefficient audit: `{workspace}/output/dixmier-spectra-2609.26319v2-audit/DixmierZFEndpoint-kernel-check-148.log:385` · Intertwiner audit: `{workspace}/output/dixmier-spectra-2609.26319v2-audit/DixmierZFEndpoint-kernel-check-149.log:302`.



## Completed Hilbert C*-module columns

Check 152 verified the finite-column norm and inner product, including the formula in the opposite coefficient algebra. It also verified the completed C*-module structure and the norm of a single standard column. These three modules are exported in check 153. The search index refresh follows the new Toolkit build. Finite columns: `{workspace}/output/dixmier-spectra-2609.26319v2-audit/DixmierZFEndpoint-kernel-check-152.log:590` · Completion: `{workspace}/output/dixmier-spectra-2609.26319v2-audit/DixmierZFEndpoint-kernel-check-152.log:638` · Standard columns: `{workspace}/output/dixmier-spectra-2609.26319v2-audit/DixmierZFEndpoint-kernel-check-152.log:652`.

