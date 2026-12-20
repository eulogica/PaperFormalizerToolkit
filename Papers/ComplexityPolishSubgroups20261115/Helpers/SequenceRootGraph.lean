module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRowModel
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceLengthBVRows

/-!
# Actual closed root graphs over the recursive stage

This supporting construction is parameterized by a genuine injective continuous
row homomorphism; the l1/BV instantiations are separate obligations. No target
Polishness is a premise. Every graph equation is literal equality of root entries.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Topology TopologicalSpace
open scoped OnePoint

variable (s : CofinalSystem) {G E : Type*} [NormedCommGroup G] [NormedCommGroup E]
  {α : CountableOrdinal} (hα : α.val ≠ 0) (ρ : E →* (ℕ → G))

def rootActiveNode : s.ActiveNode α α.val :=
  ⟨s.root α, by simpa only [s.level_root] using hα, by simp only [s.level_root, le_refl]⟩

abbrev RootGraphModel := s.compatibleSubgroup (G := G) (α := α) (γ := α.val) × E

def RootGraphCompatible (z : s.RootGraphModel (G := G) (E := E) (α := α)) : Prop :=
  ∀ n : ℕ, z.1.val.2 (s.rootActiveNode hα) n = ρ z.2 n

noncomputable def rootGraphSubgroup :
    Subgroup (s.RootGraphModel (G := G) (E := E) (α := α)) where
  carrier := {z | s.RootGraphCompatible hα ρ z}
  one_mem' := by intro n; change (1 : G) = ρ 1 n; simp
  mul_mem' := by
    intro z w hz hw n
    change z.1.val.2 (s.rootActiveNode hα) n * w.1.val.2 (s.rootActiveNode hα) n =
      ρ (z.2 * w.2) n
    rw [hz n, hw n, map_mul]
    rfl
  inv_mem' := by
    intro z hz n
    change (z.1.val.2 (s.rootActiveNode hα) n)⁻¹ = ρ z.2⁻¹ n
    rw [hz n, map_inv]
    rfl

theorem isClosed_rootGraphCompatible (hρ : ∀ n : ℕ, Continuous (fun e : E ↦ ρ e n)) :
    IsClosed {z : s.RootGraphModel (G := G) (E := E) (α := α) |
      s.RootGraphCompatible hα ρ z} := by
  simp only [RootGraphCompatible, Set.ofPred_forall]
  refine isClosed_iInter fun n ↦ ?_
  exact isClosed_eq
    ((continuous_eval_const (n : OnePoint ℕ)).comp
      ((continuous_apply (s.rootActiveNode hα)).comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))))
    ((hρ n).comp continuous_snd)

def rootGraphProjection : s.rootGraphSubgroup hα ρ →* s.Ambient α G where
  toFun z := z.val.1.val.1
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_rootGraphProjection : Continuous (s.rootGraphProjection hα ρ) :=
  continuous_fst.comp (continuous_subtype_val.comp
    (continuous_fst.comp continuous_subtype_val))

theorem rootGraphProjection_injective (hi : Function.Injective ρ) :
    Function.Injective (s.rootGraphProjection hα ρ) := by
  intro z w h
  have hstage : z.val.1 = w.val.1 := s.leafProjection_injective h
  apply Subtype.ext
  refine Prod.ext hstage ?_
  apply hi
  funext n
  exact (z.property n).symm.trans
    ((congrArg (fun v : s.compatibleSubgroup (G := G) (α := α) (γ := α.val) ↦
      v.val.2 (s.rootActiveNode hα) (n : OnePoint ℕ)) hstage).trans (w.property n))

theorem range_rootGraphProjection :
    Set.range (s.rootGraphProjection hα ρ) =
      {x : s.Ambient α G | x ∈ s.stageCarrier α.val ∧ s.rootRow x hα ∈ Set.range ρ} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨s.leafProjection_mem_stage z.val.1, z.val.2, ?_⟩
    have hrow := s.row_eq_modelRow z.val.1.val z.val.1.property (s.rootActiveNode hα)
    funext n
    exact (z.property n).symm.trans (congrFun hrow n).symm
  · rintro ⟨hx, e, he⟩
    let c := s.stageToCompatible (γ := α.val) ⟨x, hx⟩
    refine ⟨⟨(c, e), ?_⟩, rfl⟩
    intro n
    change s.rootRow x hα n = ρ e n
    exact (congrFun he n).symm

theorem rootGraphComplete [CompleteSpace G] [CompleteSpace E]
    (hρ : ∀ n : ℕ, Continuous (fun e : E ↦ ρ e n)) :
    CompleteSpace (s.rootGraphSubgroup hα ρ) :=
  (s.isClosed_rootGraphCompatible hα ρ hρ).completeSpace_coe

theorem rootGraphPolish [CompleteSpace G] [SeparableSpace G]
    [CompleteSpace E] [SeparableSpace E]
    (hρ : ∀ n : ℕ, Continuous (fun e : E ↦ ρ e n)) :
    PolishSpace (s.rootGraphSubgroup hα ρ) :=
  (s.isClosed_rootGraphCompatible hα ρ hρ).polishSpace

noncomputable def rootGraphPolishSubgroup [CompleteSpace G] [SeparableSpace G]
    [CompleteSpace E] [SeparableSpace E]
    (hρ : ∀ n : ℕ, Continuous (fun e : E ↦ ρ e n)) (hi : Function.Injective ρ) :
    PolishSubgroup (s.Ambient α G) := by
  have := s.rootGraphPolish hα ρ hρ
  exact PolishSubgroup.ofContinuousInjectiveHom (s.rootGraphProjection hα ρ)
    (s.continuous_rootGraphProjection hα ρ) (s.rootGraphProjection_injective hα ρ hi)

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
