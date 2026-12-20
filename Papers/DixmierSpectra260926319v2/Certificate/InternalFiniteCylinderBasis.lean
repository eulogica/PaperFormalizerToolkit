module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalCountableBasisBorel

/-!
# Finite intersections of represented evaluation cylinders

A finite sequence is a function graph whose domain is a member of the
model's omega. Separation gives its intersection relative to the carrier
and the family of all such intersections. A second Power Set and Separation
construct the represented unions of these basic sets.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion

/-- Membership in every value of the sequence, with intersection relative to `x`. -/
def IsInternalSequenceIntersection (M : MembershipModel) (n x graph intersection : M.Carrier) :
    Prop :=
  ∀ y : M.Carrier, M.mem y intersection ↔ M.mem y x ∧
    ∀ i : M.Carrier, M.mem i n → ∀ a : M.Carrier, InternalFunctionValue M graph i a → M.mem y a

/-- Intersections of represented sequences whose lengths belong to `omega`. -/
def IsInternalFiniteCylinderBasisMember (M : MembershipModel)
    (omega x cylinders b : M.Carrier) : Prop :=
  ∃ n : M.Carrier, M.mem n omega ∧ ∃ graph : M.Carrier,
    IsInternalSequenceIn M n cylinders graph ∧ IsInternalSequenceIntersection M n x graph b

def IsInternalFiniteCylinderBasis (M : MembershipModel)
    (omega x cylinders basis : M.Carrier) : Prop :=
  ∀ b : M.Carrier, M.mem b basis ↔ IsInternalFiniteCylinderBasisMember M omega x cylinders b

/-- An open is a subset of `x` covered by basic sets contained in it. -/
def IsInternalOpenFromBasis (M : MembershipModel) (x basis u : M.Carrier) : Prop :=
  InternalSubset M u x ∧ ∀ y : M.Carrier, M.mem y u →
    ∃ b : M.Carrier, M.mem b basis ∧ InternalSubset M b u ∧ M.mem y b

def IsInternalOpensFromBasis (M : MembershipModel) (x basis opens : M.Carrier) : Prop :=
  ∀ u : M.Carrier, M.mem u opens ↔ IsInternalOpenFromBasis M x basis u

private noncomputable def cylinderSequenceFormula {α : Type*}
    (n cylinders graph : α) : MembershipLanguage.Formula α :=
  functionAt n graph ⊓ allOne fun i k => allOne fun j a =>
    (valueAt (j (i graph)) (j k) a).imp (memAt a (j (i cylinders)))

private theorem cylinderSequenceFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (n cylinders graph : α) :
    (cylinderSequenceFormula n cylinders graph).Realize v ↔
      IsInternalSequenceIn M (v n) (v cylinders) (v graph) := by
  simp only [cylinderSequenceFormula, Formula.realize_inf, realize_functionAt M, realize_allOne M,
    Formula.realize_imp, realize_valueAt M, realize_memAt M, Sum.elim_inl, Sum.elim_inr,
    IsInternalSequenceIn]

private noncomputable def sequenceIntersectionBody {α : Type*}
    (n graph y : α) : MembershipLanguage.Formula α :=
  allOne fun i k => (memAt k (i n)).imp
    (allOne fun j a => (valueAt (j (i graph)) (j k) a).imp (memAt (j (i y)) a))

private theorem sequenceIntersectionBody_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (n graph y : α) :
    (sequenceIntersectionBody n graph y).Realize v ↔
      ∀ i : M.Carrier, M.mem i (v n) → ∀ a : M.Carrier,
        InternalFunctionValue M (v graph) i a → M.mem (v y) a := by
  simp only [sequenceIntersectionBody, realize_allOne M, Formula.realize_imp, realize_memAt M,
    realize_valueAt M, Sum.elim_inl, Sum.elim_inr]

@[no_expose] noncomputable def internalSequenceIntersectionFormula {α : Type*}
    (n x graph intersection : α) : MembershipLanguage.Formula α :=
  allOne fun i y => (memAt y (i intersection)).iff
    (memAt y (i x) ⊓ sequenceIntersectionBody (i n) (i graph) y)

theorem internalSequenceIntersectionFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (n x graph intersection : α) :
    (internalSequenceIntersectionFormula n x graph intersection).Realize v ↔
      IsInternalSequenceIntersection M (v n) (v x) (v graph) (v intersection) := by
  simp only [internalSequenceIntersectionFormula, realize_allOne M, Formula.realize_iff,
    Formula.realize_inf, realize_memAt M, sequenceIntersectionBody_realizes M,
    Sum.elim_inl, Sum.elim_inr, IsInternalSequenceIntersection]

@[no_expose] noncomputable def internalFiniteCylinderBasisMemberFormula {α : Type*}
    (omega x cylinders b : α) : MembershipLanguage.Formula α :=
  exOne fun i n => memAt n (i omega) ⊓
    exOne fun j graph => cylinderSequenceFormula (j n) (j (i cylinders)) graph ⊓
      internalSequenceIntersectionFormula (j n) (j (i x)) graph (j (i b))

theorem internalFiniteCylinderBasisMemberFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega x cylinders b : α) :
    (internalFiniteCylinderBasisMemberFormula omega x cylinders b).Realize v ↔
      IsInternalFiniteCylinderBasisMember M (v omega) (v x) (v cylinders) (v b) := by
  simp only [internalFiniteCylinderBasisMemberFormula, realize_exOne M, Formula.realize_inf,
    realize_memAt M, cylinderSequenceFormula_realizes M,
    internalSequenceIntersectionFormula_realizes M, Sum.elim_inl, Sum.elim_inr,
    IsInternalFiniteCylinderBasisMember]

/-- Separation inside the carrier forms the intersection of any represented sequence. -/
theorem zfcModel_internalSequenceIntersection (Z : ZFCModel) (n x graph : Z.1.Carrier) :
    ∃ b, IsInternalSequenceIntersection Z.1 n x graph b := by
  let formula : MembershipLanguage.Formula (Fin 3) := sequenceIntersectionBody 0 1 2
  obtain ⟨b, hb⟩ := zfcModel_separateMembershipFormula Z formula ![n, graph] x
  refine ⟨b, fun y => ?_⟩
  have hTruth : formula.Realize (Fin.snoc ![n, graph] y) ↔
      ∀ i : Z.1.Carrier, Z.1.mem i n → ∀ a : Z.1.Carrier,
        InternalFunctionValue Z.1 graph i a → Z.1.mem y a :=
    sequenceIntersectionBody_realizes Z.1 (Fin.snoc ![n, graph] y) 0 1 2
  exact (hb y).trans (and_congr Iff.rfl hTruth)

theorem internalSequenceIntersection_empty_index (M : MembershipModel)
    {n x graph b : M.Carrier} (hn : M.IsEmptySet n)
    (hb : IsInternalSequenceIntersection M n x graph b) (y : M.Carrier) :
    M.mem y b ↔ M.mem y x := by
  exact (hb y).trans ⟨And.left, fun hy => ⟨hy, fun i hi => (hn i hi).elim⟩⟩

/-- Power Set and Separation collect precisely the represented finite intersections. -/
theorem zfcModel_internalFiniteCylinderBasis (Z : ZFCModel) (omega x cylinders : Z.1.Carrier) :
    ∃ basis, IsInternalFiniteCylinderBasis Z.1 omega x cylinders basis := by
  let formula : MembershipLanguage.Formula (Fin 4) :=
    internalFiniteCylinderBasisMemberFormula 0 1 2 3
  obtain ⟨p, hp⟩ := Z.2.power_set x
  obtain ⟨basis, hBasis⟩ := zfcModel_separateMembershipFormula Z formula ![omega, x, cylinders] p
  refine ⟨basis, fun b => ?_⟩
  have hTruth : formula.Realize (Fin.snoc ![omega, x, cylinders] b) ↔
      IsInternalFiniteCylinderBasisMember Z.1 omega x cylinders b :=
    internalFiniteCylinderBasisMemberFormula_realizes Z.1
      (Fin.snoc ![omega, x, cylinders] b) 0 1 2 3
  constructor
  · intro hb
    exact hTruth.mp ((hBasis b).mp hb).2
  · intro hb
    have hSubset : InternalSubset Z.1 b x := by
      obtain ⟨_, _, _, _, hIntersection⟩ := hb
      exact fun y hy => ((hIntersection y).mp hy).1
    exact (hBasis b).mpr ⟨(hp b).mpr hSubset, hTruth.mpr hb⟩

/-- When `omega` is the model's natural-number set, the empty intersection is a basis member. -/
theorem internalFiniteCylinderBasis_mem_carrier (M : MembershipModel)
    {omega x cylinders basis : M.Carrier} (hOmega : IsInternalOmega M omega)
    (hBasis : IsInternalFiniteCylinderBasis M omega x cylinders basis) : M.mem x basis := by
  obtain ⟨zero, hZero, hZeroMem⟩ := hOmega.1.1
  have hSequence : IsInternalSequenceIn M zero cylinders zero := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro entry hEntry
      exact (hZero entry hEntry).elim
    · intro i hi
      exact (hZero i hi).elim
    · intro _ _ _ entry _ hEntry _ _ _
      exact (hZero entry hEntry).elim
    · rintro _ _ ⟨entry, hEntry, _⟩
      exact (hZero entry hEntry).elim
  exact (hBasis x).mpr ⟨zero, hZeroMem, zero, hSequence, fun y =>
    ⟨fun hy => ⟨hy, fun i hi => (hZero i hi).elim⟩, And.left⟩⟩

@[no_expose] noncomputable def internalOpenFromBasisFormula {α : Type*}
    (x basis u : α) : MembershipLanguage.Formula α :=
  internalSubsetFormula u x ⊓ allOne fun i y => (memAt y (i u)).imp
    (exOne fun j b => memAt b (j (i basis)) ⊓
      (internalSubsetFormula b (j (i u)) ⊓ memAt (j y) b))

theorem internalOpenFromBasisFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (x basis u : α) :
    (internalOpenFromBasisFormula x basis u).Realize v ↔
      IsInternalOpenFromBasis M (v x) (v basis) (v u) := by
  simp only [internalOpenFromBasisFormula, Formula.realize_inf, internalSubsetFormula_realizes M,
    realize_allOne M, Formula.realize_imp, realize_memAt M, realize_exOne M,
    Sum.elim_inl, Sum.elim_inr, IsInternalOpenFromBasis]

/-- Power Set and Separation produce the collection of represented opens from the basis. -/
theorem zfcModel_internalOpensFromBasis (Z : ZFCModel) (x basis : Z.1.Carrier) :
    ∃ opens, IsInternalOpensFromBasis Z.1 x basis opens := by
  let formula : MembershipLanguage.Formula (Fin 3) := internalOpenFromBasisFormula 0 1 2
  obtain ⟨p, hp⟩ := Z.2.power_set x
  obtain ⟨opens, hOpens⟩ := zfcModel_separateMembershipFormula Z formula ![x, basis] p
  refine ⟨opens, fun u => ?_⟩
  have hTruth : formula.Realize (Fin.snoc ![x, basis] u) ↔ IsInternalOpenFromBasis Z.1 x basis u :=
    internalOpenFromBasisFormula_realizes Z.1 (Fin.snoc ![x, basis] u) 0 1 2
  exact ⟨fun h => hTruth.mp ((hOpens u).mp h).2,
    fun h => (hOpens u).mpr ⟨(hp u).mpr h.1, hTruth.mpr h⟩⟩

/-- The basic sets contained in an open form a represented family whose union is that open. -/
theorem zfcModel_internalOpenFromBasis_union (Z : ZFCModel) {x basis u : Z.1.Carrier}
    (hu : IsInternalOpenFromBasis Z.1 x basis u) :
    ∃ covered, (∀ b : Z.1.Carrier, Z.1.mem b covered ↔
      Z.1.mem b basis ∧ InternalSubset Z.1 b u) ∧ Z.1.IsUnionSet covered u := by
  let formula : MembershipLanguage.Formula (Fin 2) := internalSubsetFormula 1 0
  obtain ⟨covered, hCovered⟩ := zfcModel_separateMembershipFormula Z formula ![u] basis
  have hMem (b : Z.1.Carrier) : Z.1.mem b covered ↔ Z.1.mem b basis ∧ InternalSubset Z.1 b u :=
    (hCovered b).trans (and_congr Iff.rfl
      (internalSubsetFormula_realizes Z.1 (Fin.snoc ![u] b) 1 0))
  refine ⟨covered, hMem, fun y => ?_⟩
  constructor
  · intro hy
    obtain ⟨b, hb, hSub, hyb⟩ := hu.2 y hy
    exact ⟨b, (hMem b).mpr ⟨hb, hSub⟩, hyb⟩
  · rintro ⟨b, hb, hyb⟩
    exact ((hMem b).mp hb).2 y hyb

/-- A union of any represented subfamily of the basis is open. -/
theorem internalOpenFromBasis_of_union (M : MembershipModel) {x basis covered u : M.Carrier}
    (hBasis : ∀ b : M.Carrier, M.mem b basis → InternalSubset M b x)
    (hCovered : InternalSubset M covered basis) (hUnion : M.IsUnionSet covered u) :
    IsInternalOpenFromBasis M x basis u := by
  constructor
  · intro y hy
    obtain ⟨b, hb, hyb⟩ := (hUnion y).mp hy
    exact hBasis b (hCovered b hb) y hyb
  · intro y hy
    obtain ⟨b, hb, hyb⟩ := (hUnion y).mp hy
    exact ⟨b, hCovered b hb, fun z hz => (hUnion z).mpr ⟨b, hb, hz⟩, hyb⟩

/-- The finite-intersection and open carriers satisfy the internal basis-cover interface. -/
theorem zfcModel_internalFiniteCylinderBasisCover (Z : ZFCModel)
    (omega x cylinders : Z.1.Carrier) :
    ∃ basis opens, IsInternalFiniteCylinderBasis Z.1 omega x cylinders basis ∧
      IsInternalOpensFromBasis Z.1 x basis opens ∧ IsInternalBasisCover Z.1 x opens basis := by
  obtain ⟨basis, hBasis⟩ := zfcModel_internalFiniteCylinderBasis Z omega x cylinders
  obtain ⟨opens, hOpens⟩ := zfcModel_internalOpensFromBasis Z x basis
  refine ⟨basis, opens, hBasis, hOpens, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨n, _, graph, _, hInt⟩ := (hBasis b).mp hb
    exact (hOpens b).mpr ⟨fun y hy => ((hInt y).mp hy).1,
      fun y hy => ⟨b, hb, fun _ hz => hz, hy⟩⟩
  · intro u hu
    exact ((hOpens u).mp hu).1
  · intro u hu
    exact ((hOpens u).mp hu).2

end Papers.DixmierSpectra260926319v2.Certificate
