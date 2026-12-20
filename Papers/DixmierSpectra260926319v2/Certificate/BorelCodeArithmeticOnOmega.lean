module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeArithmeticQuotientCounterexamples
public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeTransitiveNumberGraphs

/-!
# The number matrix on the members of omega

Natural quantifiers range over the members of the designated omega.
An isomorphism with the arithmetic structure on the naturals proves
agreement of all number formulas. For transitive carriers the symbol
interpretations agree with the contained set graphs of the operations.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open FirstOrder
open Papers.DixmierSpectra260926319v2.ModelTheory

universe u v w

variable {M : MembershipModel.{u}} {ρ : Type v}

/-- The expanded arithmetic structure on the members of the model's omega. -/
noncomputable def arithmeticOnOmega (N : StandardOmega M) (reals : ρ → ℕ → ℕ) :
    (language ρ).Structure N.Numbers where
  funMap f args := N.numberEquiv ((natStructure reals).funMap f (N.numberEquiv.symm ∘ args))
  RelMap
    | .less, args => M.mem (args 0).val (args 1).val

/-- The standard natural-number equivalence preserves all symbols of
the expanded arithmetic language. -/
noncomputable def arithmeticOmegaEquiv (N : StandardOmega M) (reals : ρ → ℕ → ℕ) :
    letI := natStructure reals
    letI := arithmeticOnOmega N reals
    ℕ ≃[language ρ] N.Numbers := by
  letI := natStructure reals
  letI := arithmeticOnOmega N reals
  refine { toEquiv := N.numberEquiv, map_fun' := ?_, map_rel' := ?_ }
  · intro n symbol args
    change N.numberEquiv ((natStructure reals).funMap symbol args) =
      N.numberEquiv ((natStructure reals).funMap symbol
        (fun i => N.numberEquiv.symm (N.numberEquiv (args i))))
    simp only [Equiv.symm_apply_apply]
  · intro n symbol args
    cases symbol
    exact N.numeral_mem_iff (args 0) (args 1)

def HoldsOnOmega (N : StandardOmega M) (reals : ρ → ℕ → ℕ) {n : ℕ}
    (φ : Formula ρ n) (xs : Fin n → N.Numbers) : Prop :=
  letI := arithmeticOnOmega N reals
  φ.Realize Empty.elim xs

/-- An arithmetic formula gives the same answer under the encoded
natural assignment on omega. -/
theorem holdsOnOmega_iff (N : StandardOmega M) (reals : ρ → ℕ → ℕ) {n : ℕ}
    (φ : Formula ρ n) (xs : Fin n → ℕ) :
    HoldsOnOmega N reals φ (N.numberEquiv ∘ xs) ↔ Holds reals φ xs := by
  letI := natStructure reals
  letI := arithmeticOnOmega N reals
  let g := arithmeticOmegaEquiv N reals
  have hv : g ∘ (Empty.elim : Empty → ℕ) = (Empty.elim : Empty → N.Numbers) :=
    funext fun e => e.elim
  change φ.Realize (Empty.elim : Empty → N.Numbers) (g ∘ xs) ↔
    φ.Realize (Empty.elim : Empty → ℕ) xs
  rw [← hv]
  exact FirstOrder.Language.StrongHomClass.realize_boundedFormula g φ

/-- The packed matrix has the same truth value on a standard omega
for the specified real parameters. -/
theorem packedQuotientWitness_holdsOnOmega_iff (N : StandardOmega M)
    (codes : QuotientReal → ℕ → ℕ) (counterexample : ℕ → ℕ) :
    HoldsOnOmega N (Sum.elim codes (fun _ : Unit => counterexample))
      packedQuotientWitnessFormula Fin.elim0 ↔
      Holds (Sum.elim codes (fun _ : Unit => counterexample))
        packedQuotientWitnessFormula Fin.elim0 := by
  have hEmpty : N.numberEquiv ∘ (Fin.elim0 : Fin 0 → ℕ) =
      (Fin.elim0 : Fin 0 → N.Numbers) := Subsingleton.elim _ _
  rw [← hEmpty]
  exact holdsOnOmega_iff N _ packedQuotientWitnessFormula Fin.elim0

/-- Equal graphs for the named reals give the same number-formula
truth in two structures with standard natural-number sorts. -/
theorem holdsOnOmega_agrees_of_equal_real_graphs {M' : MembershipModel.{w}}
    (N : StandardOmega M) (N' : StandardOmega M')
    (reals reals' : ρ → ℕ → ℕ)
    (hGraphs : ∀ r, unarySetGraph.{u} (reals r) = unarySetGraph.{u} (reals' r))
    {n : ℕ} (φ : Formula ρ n) (xs : Fin n → ℕ) :
    HoldsOnOmega N reals φ (N.numberEquiv ∘ xs) ↔
      HoldsOnOmega N' reals' φ (N'.numberEquiv ∘ xs) := by
  have he : reals = reals' := funext fun r => unarySetGraph_injective (hGraphs r)
  subst reals'
  rw [holdsOnOmega_iff, holdsOnOmega_iff]

/-- The actual graphs supplied in the transitive carrier for the
real parameters and primitive-recursive operations of the language. -/
structure ContainsArithmeticGraphs (carrier : Set ZFSet.{u}) (reals : ρ → ℕ → ℕ) : Prop where
  real_mem : ∀ r, unarySetGraph (reals r) ∈ carrier
  unary_mem : ∀ f : ℕ → ℕ, Primrec f → unarySetGraph f ∈ carrier
  binary_mem : ∀ f : ℕ → ℕ → ℕ, Primrec₂ f → binarySetGraph f ∈ carrier

variable {carrier : Set ZFSet.{u}}

/-- Evaluate a symbol by its displayed numeral or by reading its
contained graph in the membership structure. -/
def ReadsArithmeticSymbol (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) {reals : ρ → ℕ → ℕ}
    (graphs : ContainsArithmeticGraphs carrier reals) {arity : ℕ}
    (symbol : FunctionSymbol ρ arity) (args : Fin arity → ℕ) (result : ℕ) : Prop :=
  let N := standardOmegaOfTransitive carrier hTrans hOmega
  let M := setMembershipModel carrier
  match symbol, args with
  | .numeral n, _ => N.numeral n = N.numeral result
  | .unary f hf, xs => ReadsUnaryNumberGraph M ⟨unarySetGraph f, graphs.unary_mem f hf⟩
      (N.numeral (xs 0)) (N.numeral result)
  | .binary f hf, xs => ReadsBinaryNumberGraph M ⟨binarySetGraph f, graphs.binary_mem f hf⟩
      (N.numeral (xs 0)) (N.numeral (xs 1)) (N.numeral result)
  | .read r, xs => ReadsUnaryNumberGraph M ⟨unarySetGraph (reals r), graphs.real_mem r⟩
      (N.numeral (xs 0)) (N.numeral result)

theorem readsArithmeticSymbol_iff (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) {reals : ρ → ℕ → ℕ}
    (graphs : ContainsArithmeticGraphs carrier reals) {arity : ℕ}
    (symbol : FunctionSymbol ρ arity) (args : Fin arity → ℕ) (result : ℕ) :
    ReadsArithmeticSymbol hTrans hOmega graphs symbol args result ↔
      (natStructure reals).funMap symbol args = result := by
  cases symbol with
  | numeral n =>
      exact (standardOmegaOfTransitive carrier hTrans hOmega).numeral_injective.eq_iff
  | unary f hf =>
      exact readsUnarySetGraph_iff hTrans hOmega f (graphs.unary_mem f hf) (args 0) result
  | binary f hf =>
      exact readsBinarySetGraph_iff hTrans hOmega f (graphs.binary_mem f hf) (args 0) (args 1) result
  | read r =>
      exact readsUnarySetGraph_iff hTrans hOmega (reals r) (graphs.real_mem r) (args 0) result

/-- The arithmetic interpretation on omega agrees with the member
graphs at every tuple of arguments. -/
theorem readsArithmeticSymbol_iff_funMap (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) {reals : ρ → ℕ → ℕ}
    (graphs : ContainsArithmeticGraphs carrier reals) {arity : ℕ}
    (symbol : FunctionSymbol ρ arity) (args : Fin arity → ℕ) (result : ℕ) :
    let N := standardOmegaOfTransitive carrier hTrans hOmega
    ReadsArithmeticSymbol hTrans hOmega graphs symbol args result ↔
      (arithmeticOnOmega N reals).funMap symbol (N.numberEquiv ∘ args) = N.numberEquiv result := by
  let N := standardOmegaOfTransitive carrier hTrans hOmega
  let value : (Fin arity → ℕ) → ℕ := (natStructure reals).funMap symbol
  change ReadsArithmeticSymbol hTrans hOmega graphs symbol args result ↔
    N.numberEquiv (value (N.numberEquiv.symm ∘ (N.numberEquiv ∘ args))) = N.numberEquiv result
  have hArgs : N.numberEquiv.symm ∘ (N.numberEquiv ∘ args) = args :=
    funext fun i => N.numberEquiv.symm_apply_apply (args i)
  have hValue := congrArg (fun xs => N.numberEquiv (value xs)) hArgs
  have hRead : ReadsArithmeticSymbol hTrans hOmega graphs symbol args result ↔ value args = result :=
    readsArithmeticSymbol_iff hTrans hOmega graphs symbol args result
  constructor
  · intro h
    exact hValue.trans (congrArg N.numberEquiv (hRead.mp h))
  · intro h
    exact hRead.mpr (N.numberEquiv.injective (hValue.symm.trans h))

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
