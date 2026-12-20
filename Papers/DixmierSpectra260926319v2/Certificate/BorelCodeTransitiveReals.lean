module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeMembershipArithmeticAtoms

/-!
# The reals of a transitive carrier

An internal function from omega to omega is exactly the graph of an
external Baire real that belongs to the carrier. This gives the domain
of a real quantifier in the literal membership language.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open FirstOrder

universe u w
variable {carrier : Set ZFSet.{u}} {α : Type w}

/-- The reals whose full set graphs belong to the carrier. -/
abbrev ContainedBaire (carrier : Set ZFSet.{u}) :=
  {b : ℕ → ℕ // unarySetGraph b ∈ carrier}

/-- Every entry lies over omega, the graph is total on omega, and its
outputs are unique. All quantifiers here range over the model. -/
def IsOmegaFunctionGraph (M : MembershipModel) (omega graph : M.Carrier) : Prop :=
  (∀ entry, M.mem entry graph →
    ∃ x y, M.mem x omega ∧ M.mem y omega ∧ IsKuratowskiPair M x y entry) ∧
  (∀ x, M.mem x omega →
    ∃ y, M.mem y omega ∧ ReadsUnaryNumberGraph M graph x y) ∧
  (∀ x y z, ReadsUnaryNumberGraph M graph x y →
    ReadsUnaryNumberGraph M graph x z → y = z)

theorem readsUnaryNumberGraph_iff_pair_mem (hTrans : IsTransitiveCarrier carrier)
    (graph x y : carrier) :
    ReadsUnaryNumberGraph (setMembershipModel carrier) graph x y ↔
      ZFSet.pair x.val y.val ∈ graph.val := by
  constructor
  · rintro ⟨entry, hEntry, hPair⟩
    change entry.val ∈ graph.val at hEntry
    rwa [(model_kuratowskiPair_iff hTrans x y entry).mp hPair] at hEntry
  · intro h
    let entry : carrier := ⟨ZFSet.pair x.val y.val, hTrans graph.property h⟩
    exact ⟨entry, h, (model_kuratowskiPair_iff hTrans x y entry).mpr rfl⟩

theorem isOmegaFunctionGraph_iff (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) (graph : carrier) :
    IsOmegaFunctionGraph (setMembershipModel carrier)
        (standardOmegaOfTransitive carrier hTrans hOmega).omega graph ↔
      ∃ b : ℕ → ℕ, graph.val = unarySetGraph b := by
  let M := setMembershipModel carrier
  let N := standardOmegaOfTransitive carrier hTrans hOmega
  constructor
  · rintro ⟨hOn, hTotal, hUnique⟩
    have hRead (n : ℕ) : ∃ j : ℕ,
        ReadsUnaryNumberGraph M graph (N.numeral n) (N.numeral j) := by
      obtain ⟨y, hy, hRead⟩ := hTotal (N.numeral n) (N.numeral_mem n)
      obtain ⟨j, rfl⟩ := N.covers_omega y hy
      exact ⟨j, hRead⟩
    let f (n : ℕ) := (hRead n).choose
    have hGet (n : ℕ) : ReadsUnaryNumberGraph M graph (N.numeral n) (N.numeral (f n)) :=
      (hRead n).choose_spec
    refine ⟨f, ZFSet.ext fun e => ?_⟩
    constructor
    · intro he
      let entry : carrier := ⟨e, hTrans graph.property he⟩
      obtain ⟨x, y, hx, hy, hp⟩ := hOn entry he
      obtain ⟨i, rfl⟩ := N.covers_omega x hx
      obtain ⟨j, rfl⟩ := N.covers_omega y hy
      have hValue : f i = j :=
        N.numeral_injective (hUnique _ _ _ (hGet i) ⟨entry, he, hp⟩)
      have hEntry := (model_kuratowskiPair_iff hTrans (N.numeral i) (N.numeral j) entry).mp hp
      change e = ZFSet.pair (setNumeral i) (setNumeral j) at hEntry
      rw [hEntry]
      exact (mem_unarySetGraph_iff f i j).mpr hValue
    · intro he
      rw [unarySetGraph, ZFSet.mem_range] at he
      obtain ⟨i, rfl⟩ := he
      exact (readsUnaryNumberGraph_iff_pair_mem hTrans graph _ _).mp (hGet i)
  · rintro ⟨f, hf⟩
    refine ⟨?_, ?_, ?_⟩
    · intro entry he
      change entry.val ∈ graph.val at he
      rw [hf, unarySetGraph, ZFSet.mem_range] at he
      obtain ⟨i, hi⟩ := he
      refine ⟨N.numeral i, N.numeral (f i), N.numeral_mem i, N.numeral_mem (f i), ?_⟩
      exact (model_kuratowskiPair_iff hTrans _ _ _).mpr hi.symm
    · intro x hx
      obtain ⟨i, rfl⟩ := N.covers_omega x hx
      refine ⟨N.numeral (f i), N.numeral_mem (f i),
        (readsUnaryNumberGraph_iff_pair_mem hTrans graph _ _).mpr ?_⟩
      rw [hf]
      exact (mem_unarySetGraph_iff f i (f i)).mpr rfl
    · intro x y z hy hz
      have readEntry (v : carrier) (h : ReadsUnaryNumberGraph M graph x v) :
          ∃ i : ℕ, setNumeral i = x.val ∧ setNumeral (f i) = v.val := by
        have hPair := (readsUnaryNumberGraph_iff_pair_mem hTrans graph x v).mp h
        rw [hf, unarySetGraph, ZFSet.mem_range] at hPair
        obtain ⟨i, hi⟩ := hPair
        exact ⟨i, ZFSet.pair_inj.mp hi⟩
      obtain ⟨i, hi, hy⟩ := readEntry y hy
      obtain ⟨j, hj, hz⟩ := readEntry z hz
      have hij := setNumeral_injective (hi.trans hj.symm)
      subst j
      exact Subtype.ext (hy.symm.trans hz)

/-- The membership formula defining the graph of a Baire real. -/
noncomputable def omegaFunctionGraphAt (omega graph : α) : MemFormula α :=
  (Language.Formula.iAlls (Fin 1) ((memAt (.inr 0) (.inl graph)).imp
    (Language.Formula.iExs (Fin 2)
      (memAt (.inr 0) (.inl (.inl omega)) ⊓
        (memAt (.inr 1) (.inl (.inl omega)) ⊓ orderedPairAt (.inr 0) (.inr 1) (.inl (.inr 0))))))) ⊓
  ((Language.Formula.iAlls (Fin 1) ((memAt (.inr 0) (.inl omega)).imp
    (Language.Formula.iExs (Fin 1)
      (memAt (.inr 0) (.inl (.inl omega)) ⊓
        unaryGraphAt (.inl (.inl graph)) (.inl (.inr 0)) (.inr 0))))) ⊓
  (Language.Formula.iAlls (Fin 3)
    ((unaryGraphAt (.inl graph) (.inr 0) (.inr 1)).imp
      ((unaryGraphAt (.inl graph) (.inr 0) (.inr 2)).imp (equalAt (.inr 1) (.inr 2))))))

theorem omegaFunctionGraphAt_realizes (M : MembershipModel.{u})
    (v : α → M.Carrier) (omega graph : α) :
    (omegaFunctionGraphAt omega graph).Realize v ↔ IsOmegaFunctionGraph M (v omega) (v graph) := by
  simp only [omegaFunctionGraphAt, Language.Formula.realize_iAlls, Language.Formula.realize_iExs,
    Language.Formula.realize_imp, Language.Formula.realize_inf, memAt_realizes M, equalAt_realizes M,
    orderedPairAt_realizes M, unaryGraphAt_realizes M, Sum.elim_inl, Sum.elim_inr,
    IsOmegaFunctionGraph]
  constructor
  · rintro ⟨hOn, hTotal, hUnique⟩
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨values, h⟩ := hOn (fun _ => e) he
      exact ⟨values 0, values 1, h⟩
    · intro x hx
      obtain ⟨values, h⟩ := hTotal (fun _ => x) hx
      exact ⟨values 0, h⟩
    · intro x y z hy hz
      exact hUnique ![x, y, z] hy hz
  · rintro ⟨hOn, hTotal, hUnique⟩
    refine ⟨?_, ?_, ?_⟩
    · intro entries he
      obtain ⟨x, y, h⟩ := hOn (entries 0) he
      exact ⟨![x, y], h⟩
    · intro inputs hi
      obtain ⟨y, h⟩ := hTotal (inputs 0) hi
      exact ⟨fun _ => y, h⟩
    · intro values hy hz
      exact hUnique (values 0) (values 1) (values 2) hy hz

/-- Relativize a universally quantified set variable to the model's
functions from omega to omega. -/
noncomputable def forallBaireGraph (omega : α) (body : MemFormula (α ⊕ Fin 1)) : MemFormula α :=
  Language.Formula.iAlls (Fin 1) ((omegaFunctionGraphAt (.inl omega) (.inr 0)).imp body)

theorem forallBaireGraph_realizes (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) (v : α → carrier) {omega : α}
    (hParam : v omega = (standardOmegaOfTransitive carrier hTrans hOmega).omega)
    (body : MemFormula (α ⊕ Fin 1)) :
    letI : MembershipLanguage.Structure carrier :=
      (setMembershipModel carrier).instMembershipLanguageStructure
    (forallBaireGraph omega body).Realize v ↔
      ∀ b : ContainedBaire carrier,
        body.Realize (Sum.elim v (fun _ : Fin 1 => ⟨unarySetGraph b.val, b.property⟩)) := by
  letI : MembershipLanguage.Structure carrier :=
    (setMembershipModel carrier).instMembershipLanguageStructure
  let guard : MemFormula (α ⊕ Fin 1) := omegaFunctionGraphAt (.inl omega) (.inr 0)
  have hAll : (forallBaireGraph omega body).Realize v ↔
      ∀ values : Fin 1 → carrier, (guard.imp body).Realize (Sum.elim v values) :=
    Language.Formula.realize_iAlls (φ := guard.imp body) (v := v)
  have hGuard (values : Fin 1 → carrier) : guard.Realize (Sum.elim v values) ↔
      IsOmegaFunctionGraph (setMembershipModel carrier)
        (standardOmegaOfTransitive carrier hTrans hOmega).omega (values 0) := by
    refine (omegaFunctionGraphAt_realizes (setMembershipModel carrier) (Sum.elim v values)
      (.inl omega) (.inr 0)).trans ?_
    change IsOmegaFunctionGraph (setMembershipModel carrier) (v omega) (values 0) ↔ _
    rw [hParam]
  have hBody (values : Fin 1 → carrier) :
      (guard.imp body).Realize (Sum.elim v values) ↔
        (IsOmegaFunctionGraph (setMembershipModel carrier)
          (standardOmegaOfTransitive carrier hTrans hOmega).omega (values 0) →
            body.Realize (Sum.elim v values)) :=
    (Language.Formula.realize_imp (φ := guard) (ψ := body) (v := Sum.elim v values)).trans
      (imp_congr (hGuard values) Iff.rfl)
  refine hAll.trans ?_
  constructor
  · intro h b
    let g : carrier := ⟨unarySetGraph b.val, b.property⟩
    exact (hBody (fun _ => g)).mp (h (fun _ => g))
      ((isOmegaFunctionGraph_iff hTrans hOmega g).mpr ⟨b.val, rfl⟩)
  · intro h values
    apply (hBody values).mpr
    intro hGraph
    obtain ⟨b, hb⟩ := (isOmegaFunctionGraph_iff hTrans hOmega (values 0)).mp hGraph
    let real : ContainedBaire carrier := ⟨b, hb ▸ (values 0).property⟩
    have hValues : values = fun _ : Fin 1 => (⟨unarySetGraph real.val, real.property⟩ : carrier) := by
      funext i
      rw [Subsingleton.elim i 0]
      exact Subtype.ext hb
    rw [hValues]
    exact h real

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
