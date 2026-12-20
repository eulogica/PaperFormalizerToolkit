# Paper-owned TauCeti SU(2) proof port

Upstream: https://github.com/TauCetiProject/TauCeti at commit
a6027b1d24fcb935c53bd5b50d11b40991cda418, Apache 2.0.
Original copyright notices and LICENSE are preserved.
PORTING.json records upstream SHA-256 hashes, retained original line blocks, extracted
declarations, final saved-file hashes, and the extra subrepresentation snippet.

The source uses upstream Lean 4.36.0-rc2 / Mathlib
1b1ccf4b088b32fa3f23f2de1127433254a81e1e. This paper-owned port retains the Toolkit pins:
Lean 4.33.0 / Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.
It is not a Toolkit library promotion.

The port contains 31 narrowly extracted upstream modules and one new paper bridge.
Unneeded character, exhaustion, representative-ring, centralizer, and real prescribed-direction
operator-factorization results were omitted. The symmetric-power irreducibility statement is
retained for every degree, including degree zero. The carrier is the actual special unitary
matrix group, definitionally equal to the paper's SpecialUnitaryTwo.

Pinned-version compatibility edits:

- The general symmetric-power finite-module instance uses CommRing/AddCommGroup in this older
  Mathlib, whose PiTensorProduct finite-instance has those requirements. This helper change
  preserves the complex SU(2) theorem and does not change any paper hypothesis.
- The count of a value in List.ofFn is proved explicitly via finite-range multiset counts.
- MonoidHom.ofClass is replaced by the existing algebra-homomorphism conversion.
- The matrix-topology import and subrepresentation top/bottom/nontrivial-lattice helpers are
  made explicit.
- Old-version names for if reduction and continuous-map coercion are used.
- Unused Eigenspace tail and unused scope/simp arguments are removed.
- Generic irreducibility transport installs the source irreducibility hypothesis as a local
  class instance.

Verified commands (from the existing Toolkit):

    lake build Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.RepresentationTheory.SU2.PaperBridge
    lake env lean TrustProbe.lean

The final build passes, 3499 jobs. All newly ported modules are warning-clean; replayed warnings
in pre-existing imported paper modules are retained in the log.
The trust probe prints the exact statements and axioms of the algebraic irreducibility,
continuous model, finite-dimensional Haar unitarization, paper irreducibility bridge, dimension,
and unbounded-dimension results. All nine audited declarations use only propext,
Classical.choice, and Quot.sound; none uses sorryAx or a custom mathematical axiom.

PaperBridge proves actual strongly continuous unitary irreducible representations on finite
complex Hilbert spaces of dimension d+1, for every natural d. The raw weight basis is not
assumed unitary: Haar averaging and positive-definite coordinate conjugation supply unitarity.
This does not assert all compact irreducibles are finite dimensional, discreteness of the
paper's full-C*-kernel dual topology, or the final SU(2) rank value. Those remain separate
proof/source obligations.

Independent mathematical review is pending.
