module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeQuotientUpwardAbsoluteness
public import Papers.DixmierSpectra260926319v2.Certificate.RelativeConstructibleSetFamily
public import Mathlib.Computability.PartrecCode

/-!
# A relative model with the real and arithmetic graphs of the witness formula

The oracle contains the actual graph sets, each tagged by a natural
number. The finite tuple of presentation reals and both classes of
primitive recursive operations use disjoint parts of the tag type.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Papers.DixmierSpectra260926319v2.ModelTheory

universe u
variable {k : ℕ}

abbrev PrimitiveUnaryGraphIndex := {f : ℕ → ℕ // Primrec f}
abbrev PrimitiveBinaryGraphIndex := {f : ℕ → ℕ → ℕ // Primrec₂ f}

abbrev ArithmeticGraphIndex (k : ℕ) :=
  Fin k ⊕ (PrimitiveUnaryGraphIndex ⊕ PrimitiveBinaryGraphIndex)

private def CodesFunction (f : ℕ → ℕ) (n : ℕ) : Prop :=
  Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) = PFun.lift f

private theorem exists_functionCode (f : ℕ → ℕ) (hf : Primrec f) :
    ∃ n, CodesFunction f n := by
  obtain ⟨code, hCode⟩ :=
    Nat.Partrec.Code.exists_code.mp (Nat.Partrec.of_primrec (Primrec.nat_iff.mp hf))
  exact ⟨Encodable.encode code, by simpa only [CodesFunction, Denumerable.ofNat_encode] using hCode⟩

private noncomputable def leastFunctionCode (f : ℕ → ℕ) (hf : Primrec f) : ℕ := by
  classical
  exact Nat.find (exists_functionCode f hf)

private theorem leastFunctionCode_spec (f : ℕ → ℕ) (hf : Primrec f) :
    CodesFunction f (leastFunctionCode f hf) := by
  classical
  exact Nat.find_spec (exists_functionCode f hf)

private theorem eq_of_leastFunctionCode_eq {f g : ℕ → ℕ} {hf : Primrec f} {hg : Primrec g}
    (h : leastFunctionCode f hf = leastFunctionCode g hg) : f = g := by
  have hF := leastFunctionCode_spec f hf
  have hG := leastFunctionCode_spec g hg
  rw [h] at hF
  unfold CodesFunction at hF hG
  exact PFun.lift_injective (hF.symm.trans hG)

private def unpairArguments (f : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  f (Nat.unpair n).1 (Nat.unpair n).2

private theorem primrec_unpairArguments {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec (unpairArguments f) :=
  (show Primrec (Function.uncurry f) from hf).comp Primrec.unpair

private theorem unpairArguments_injective : Function.Injective unpairArguments := by
  intro f g h
  funext m n
  simpa only [unpairArguments, Nat.unpair_pair] using congrFun h (Nat.pair m n)

/-- Tags for the finite tuple of real graphs and all arithmetic graphs. -/
@[no_expose]
noncomputable def arithmeticGraphTag (k : ℕ) : ArithmeticGraphIndex k → ℕ
  | .inl i => Nat.pair 0 i.val
  | .inr (.inl f) => Nat.pair 1 (leastFunctionCode f.val f.property)
  | .inr (.inr f) =>
      Nat.pair 2 (leastFunctionCode (unpairArguments f.val) (primrec_unpairArguments f.property))

theorem arithmeticGraphTag_injective (k : ℕ) : Function.Injective (arithmeticGraphTag k) := by
  intro x y h
  rcases x with i | f | f <;> rcases y with j | g | g
  all_goals simp only [arithmeticGraphTag] at h
  all_goals have hTag := Nat.pair_eq_pair.mp h
  · exact congrArg Sum.inl (Fin.ext hTag.2)
  · exact ((by decide : (0 : ℕ) ≠ 1) hTag.1).elim
  · exact ((by decide : (0 : ℕ) ≠ 2) hTag.1).elim
  · exact ((by decide : (1 : ℕ) ≠ 0) hTag.1).elim
  · have hfg : f = g := Subtype.ext (eq_of_leastFunctionCode_eq hTag.2)
    rw [hfg]
  · exact ((by decide : (1 : ℕ) ≠ 2) hTag.1).elim
  · exact ((by decide : (2 : ℕ) ≠ 0) hTag.1).elim
  · exact ((by decide : (2 : ℕ) ≠ 1) hTag.1).elim
  · have hfg : f = g :=
      Subtype.ext (unpairArguments_injective (eq_of_leastFunctionCode_eq hTag.2))
    rw [hfg]

noncomputable def arithmeticGraphFamily (reals : Fin k → ℕ → ℕ) :
    ArithmeticGraphIndex k → ZFSet.{u}
  | .inl i => unarySetGraph (reals i)
  | .inr (.inl f) => unarySetGraph f.val
  | .inr (.inr f) => binarySetGraph f.val

/-- One relative constructible oracle for all required graph parameters. -/
noncomputable def arithmeticGraphOracle (reals : Fin k → ℕ → ℕ) : ZFSet.{u} :=
  taggedSetFamily (arithmeticGraphTag k) (arithmeticGraphFamily reals)

noncomputable def arithmeticGraphCarrier (reals : Fin k → ℕ → ℕ) : Set ZFSet.{u} :=
  relativeConstructibleClass (arithmeticGraphOracle reals)

theorem arithmeticGraphCarrier_contains (reals : Fin k → ℕ → ℕ) :
    ContainsArithmeticGraphs (arithmeticGraphCarrier.{u} reals) reals := by
  let a := arithmeticGraphOracle.{u} reals
  have hTrans := relativeConstructibleClass_isTransitive a
  have hOmega := omega_mem_relativeConstructibleClass a
  have hZFC := (jech_theorem_13_22_i_relative_inner_model a).1
  have hNum (n : ℕ) : setNumeral.{u} n ∈ relativeConstructibleClass a :=
    hTrans hOmega ((mem_setOmega_iff _).mpr ⟨n, rfl⟩)
  have hPair {x y : ZFSet.{u}} (hx : x ∈ relativeConstructibleClass a)
      (hy : y ∈ relativeConstructibleClass a) :
      ZFSet.pair x y ∈ relativeConstructibleClass a :=
    pair_mem_transitiveZFC hTrans hZFC hx hy
  have hUnary (f : ℕ → ℕ) (x : ZFSet.{u}) (hx : x ∈ unarySetGraph f) :
      x ∈ relativeConstructibleClass a := by
    rw [unarySetGraph, ZFSet.mem_range] at hx
    obtain ⟨n, rfl⟩ := hx
    exact hPair (hNum n) (hNum (f n))
  have hEntries (i : ArithmeticGraphIndex k) (z : ZFSet.{u})
      (hz : z ∈ arithmeticGraphFamily reals i) : z ∈ relativeConstructibleClass a := by
    rcases i with j | f | f
    · exact hUnary (reals j) z hz
    · exact hUnary f.val z hz
    · change z ∈ binarySetGraph f.val at hz
      rw [binarySetGraph, ZFSet.mem_range] at hz
      obtain ⟨⟨m, n⟩, rfl⟩ := hz
      exact hPair (hPair (hNum m) (hNum n)) (hNum (f.val m n))
  have hFamily (i : ArithmeticGraphIndex k) :
      arithmeticGraphFamily.{u} reals i ∈ arithmeticGraphCarrier reals :=
    setFamily_mem_relativeConstructibleClass (arithmeticGraphTag k)
      (arithmeticGraphTag_injective k) (arithmeticGraphFamily reals) hEntries i
  exact ⟨fun i => hFamily (.inl i),
    fun f hf => hFamily (.inr (.inl ⟨f, hf⟩)),
    fun f hf => hFamily (.inr (.inr ⟨f, hf⟩))⟩

/-- When the internal formula is true in the graph oracle's carrier,
the existing upward transfer yields an ambient coded witness. -/
theorem mem_quotientWitnessPresentationSet_of_arithmeticGraphCarrier (reals : PresentationReals)
    (hInternal : letI : MembershipLanguage.Structure (arithmeticGraphCarrier.{u} reals) :=
        (setMembershipModel (arithmeticGraphCarrier.{u} reals)).instMembershipLanguageStructure
      internalQuotientWitnessExistenceFormula.Realize
        (setArithmeticParameters (carrier := arithmeticGraphCarrier.{u} reals)
          (relativeConstructibleClass_isTransitive (arithmeticGraphOracle reals))
          (omega_mem_relativeConstructibleClass (arithmeticGraphOracle reals))
          (arithmeticGraphCarrier_contains reals))) :
    reals ∈ quotientWitnessPresentationSet :=
  mem_quotientWitnessPresentationSet_of_internal
    (relativeConstructibleClass_isTransitive (arithmeticGraphOracle reals))
    (omega_mem_relativeConstructibleClass (arithmeticGraphOracle reals))
    (jech_theorem_13_22_i_relative_inner_model (arithmeticGraphOracle reals)).1
    reals (arithmeticGraphCarrier_contains reals) hInternal

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
