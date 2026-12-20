module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalOmegaOrdinal

/-!
# Successor bounds for internal natural numbers

Internal ordinal transitivity and Foundation give successor
injectivity and preserve membership when both endpoints are
replaced by their represented successors.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory ForcingSemantics

/-- Equal successors have the same predecessor when the first predecessor is a model natural. -/
theorem zfcModel_internalNaturalSuccessor_injective (Z : ZFCModel)
    {omega a b sa sb : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (ha : Z.1.mem a omega)
    (hSA : Z.1.IsSuccessor a sa) (hSB : Z.1.IsSuccessor b sb) (hEq : sa = sb) : a = b := by
  have haSA : Z.1.mem a sa := (hSA a).mpr (Or.inr rfl)
  have hbSB : Z.1.mem b sb := (hSB b).mpr (Or.inr rfl)
  rcases (hSB a).mp (hEq ▸ haSA) with hab | hab
  · rcases (hSA b).mp (hEq.symm ▸ hbSB) with hba | hba
    · have hOrdinal := (zfcModel_internalOmega_member_ordinal_subset Z hOmega ha).1
      exact (zfcModel_internalMem_irrefl Z a (hOrdinal.1 b hba a hab)).elim
    · exact hba.symm
  · exact hab

/-- The successor of an index in a model natural belongs to the successor of that natural. -/
theorem zfcModel_internalNaturalSuccessor_mem_successor (Z : ZFCModel)
    {omega i j n s : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hn : Z.1.mem n omega) (hi : Z.1.mem i n)
    (hNext : Z.1.IsSuccessor i j) (hDomain : Z.1.IsSuccessor n s) : Z.1.mem j s := by
  have hiOmega := zfcModel_internalOmega_mem_downward Z hOmega hn hi
  obtain ⟨next, hNext', hNextOmega⟩ := hOmega.1.2 i hiOmega
  have hEq : next = j := Z.2.extensionality next j fun x => (hNext' x).trans (hNext x).symm
  have hjOmega : Z.1.mem j omega := hEq ▸ hNextOmega
  have hOrdinalJ := (zfcModel_internalOmega_member_ordinal_subset Z hOmega hjOmega).1
  have hOrdinalN := (zfcModel_internalOmega_member_ordinal_subset Z hOmega hn).1
  rcases zfcModel_membershipOrdinal_compare Z hOrdinalJ hOrdinalN with hJN | hjn | hnj
  · exact (hDomain j).mpr (Or.inr hJN)
  · exact (hDomain j).mpr (Or.inl hjn)
  · rcases (hNext n).mp hnj with hni | hNI
    · exact (zfcModel_internalMem_irrefl Z n (hOrdinalN.1 i hi n hni)).elim
    · exact (zfcModel_internalMem_irrefl Z n (hNI.symm ▸ hi)).elim

end Papers.DixmierSpectra260926319v2.Certificate
