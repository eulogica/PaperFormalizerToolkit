module

public import Papers.DixmierSpectra260926319v2.Certificate.DiscreteFullGroupCStar

/-!
# Functoriality of the paper's full group C*-algebra

Precomposition pulls a representation coordinate back along a group
homomorphism. Reindexing the bounded family this way gives the induced map
of the maximal group completions in the same universe. This construction
also applies when the target completion is above the universe of the
coefficient representations.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.DiscreteFullGroupCStar

open scoped CStarAlgebra ENNReal

universe u

variable {G H K : Type u} [Group G] [Group H] [Group K]

/-- Pull back a unitary representation along a group homomorphism. -/
def CStarUnitaryRepresentation.pullback
    (R : CStarUnitaryRepresentation H) (f : G →* H) : CStarUnitaryRepresentation G where
  carrier := R.carrier
  instCStarAlgebra := R.instCStarAlgebra
  instNontrivial := R.instNontrivial
  hom := R.hom.comp f

/-- Reindex the bounded ambient product by pullback of representations. -/
def maximalGroupCStarAmbientMap (f : G →* H) :
    MaximalGroupCStarAmbient G →⋆ₐ[ℂ] MaximalGroupCStarAmbient H where
  toFun a := ⟨fun R => a (R.pullback f), memℓp_infty ⟨‖a‖, by
    rintro _ ⟨R, rfl⟩
    exact lp.norm_apply_le_norm (p := ∞) (by simp) a (R.pullback f)⟩⟩
  map_one' := lp.ext (funext fun _ => rfl)
  map_mul' _ _ := lp.ext (funext fun _ => rfl)
  map_zero' := lp.ext (funext fun _ => rfl)
  map_add' _ _ := lp.ext (funext fun _ => rfl)
  commutes' _ := lp.ext (funext fun _ => rfl)
  map_star' _ := lp.ext (funext fun _ => rfl)

theorem maximalGroupCStarAmbientMap_representation (f : G →* H) (g : G) :
    maximalGroupCStarAmbientMap f (maximalGroupCStarAmbientRepresentation G g).val =
      (maximalGroupCStarAmbientRepresentation H (f g)).val :=
  lp.ext (funext fun _ => rfl)

theorem maximalGroupCStarAmbientMap_mem (f : G →* H) (a : MaximalGroupCStar G) :
    maximalGroupCStarAmbientMap f a.val ∈ maximalGroupCStarSubalgebra H := by
  let φ := maximalGroupCStarAmbientMap f
  let S := StarAlgebra.adjoin ℂ
    (Set.range fun g : G => (maximalGroupCStarAmbientRepresentation G g).val)
  let T := StarAlgebra.adjoin ℂ
    (Set.range fun h : H => (maximalGroupCStarAmbientRepresentation H h).val)
  have hMap : S.map φ ≤ T := by
    unfold S T
    rw [StarAlgHom.map_adjoin]
    apply StarAlgebra.adjoin_le
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    apply StarAlgebra.subset_adjoin ℂ _
    exact ⟨f g, (maximalGroupCStarAmbientMap_representation f g).symm⟩
  have hClosure : S.topologicalClosure.map φ ≤ T.topologicalClosure :=
    (S.map_topologicalClosure_le φ (map_continuous φ)).trans
      (StarSubalgebra.topologicalClosure_mono hMap)
  exact hClosure ⟨a.val, a.property, rfl⟩

/-- The map induced by a group homomorphism on the same-universe maximal
group C*-algebras. -/
def maximalGroupCStarMap (f : G →* H) : MaximalGroupCStar G →⋆ₐ[ℂ] MaximalGroupCStar H :=
  ((maximalGroupCStarAmbientMap f).comp (maximalGroupCStarSubalgebra G).subtype).codRestrict
    (maximalGroupCStarSubalgebra H) (maximalGroupCStarAmbientMap_mem f)

@[simp]
theorem maximalGroupCStarMap_generator (f : G →* H) (g : G) :
    maximalGroupCStarMap f (maximalGroupCStarGenerator G g) =
      maximalGroupCStarGenerator H (f g) :=
  Subtype.ext (maximalGroupCStarAmbientMap_representation f g)

/-- Continuous star-algebra homomorphisms out of the full group algebra
are determined by the canonical generators. -/
theorem maximalGroupCStar_hom_ext
    {D : Type*} [CStarAlgebra D] {f g : MaximalGroupCStar G →⋆ₐ[ℂ] D}
    (h : ∀ x : G, f (maximalGroupCStarGenerator G x) = g (maximalGroupCStarGenerator G x)) :
    f = g := by
  apply StarAlgHom.ext_topologicalClosure
    (R := ℂ) (A := MaximalGroupCStarAmbient G) (B := D)
    (map_continuous f) (map_continuous g)
  apply StarAlgHom.ext_adjoin
  intro x hx
  obtain ⟨a, ha⟩ := hx
  have hx' : x =
      ⟨(maximalGroupCStarAmbientRepresentation G a : MaximalGroupCStarAmbient G),
        StarAlgebra.subset_adjoin ℂ _ ⟨a, rfl⟩⟩ := Subtype.ext ha.symm
  rw [hx']
  exact h a

theorem maximalGroupCStarMap_comp (f : G →* H) (g : H →* K) :
    maximalGroupCStarMap (g.comp f) = (maximalGroupCStarMap g).comp (maximalGroupCStarMap f) := by
  apply maximalGroupCStar_hom_ext
  intro a
  simp only [maximalGroupCStarMap_generator, StarAlgHom.comp_apply, MonoidHom.comp_apply]

@[simp]
theorem maximalGroupCStarMap_id :
    maximalGroupCStarMap (MonoidHom.id G) = StarAlgHom.id ℂ (MaximalGroupCStar G) := by
  apply maximalGroupCStar_hom_ext
  intro a
  simp

theorem maximalGroupCStarMap_leftInverse (f : G →* H) (g : H →* G)
    (h : Function.LeftInverse g f) :
    Function.LeftInverse (maximalGroupCStarMap g) (maximalGroupCStarMap f) := by
  have hfg : g.comp f = MonoidHom.id G := MonoidHom.ext h
  have hm : (maximalGroupCStarMap g).comp (maximalGroupCStarMap f) =
      StarAlgHom.id ℂ (MaximalGroupCStar G) := by
    rw [← maximalGroupCStarMap_comp, hfg, maximalGroupCStarMap_id]
  intro a
  exact congrArg (fun F : MaximalGroupCStar G →⋆ₐ[ℂ] MaximalGroupCStar G => F a) hm

/-- Embed the rank-two free group by the first two canonical generators. -/
def freeGroupRankTwoInclusion : FreeGroup (Fin 2) →* FreeGroup ℕ :=
  FreeGroup.map Fin.val

/-- Keep the first two generators and send every other generator to the identity. -/
def freeGroupRankTwoRetraction : FreeGroup ℕ →* FreeGroup (Fin 2) :=
  FreeGroup.lift fun n => if h : n < 2 then FreeGroup.of ⟨n, h⟩ else 1

theorem freeGroupRankTwo_leftInverse :
    Function.LeftInverse freeGroupRankTwoRetraction freeGroupRankTwoInclusion := by
  have h : freeGroupRankTwoRetraction.comp freeGroupRankTwoInclusion =
      MonoidHom.id (FreeGroup (Fin 2)) := by
    apply FreeGroup.ext_hom
    intro i
    change freeGroupRankTwoRetraction (freeGroupRankTwoInclusion (FreeGroup.of i)) =
      FreeGroup.of i
    rw [freeGroupRankTwoInclusion, FreeGroup.map.of, freeGroupRankTwoRetraction,
      FreeGroup.lift_apply_of, dif_pos i.isLt]
  intro x
  exact congrArg (fun φ : FreeGroup (Fin 2) →* FreeGroup (Fin 2) => φ x) h

/-- The rank-two full group C*-algebra in the paper's product model. -/
abbrev FreeRankTwoCStar : Type (u + 1) :=
  MaximalGroupCStar (ULift.{u} (FreeGroup (Fin 2)))

def uliftGroupHom {A B : Type} [Group A] [Group B] (f : A →* B) :
    ULift.{u} A →* ULift.{u} B :=
  (MulEquiv.ulift : ULift.{u} B ≃* B).symm.toMonoidHom.comp
    (f.comp (MulEquiv.ulift : ULift.{u} A ≃* A).toMonoidHom)

/-- The first two canonical generators induce a map into the paper's
countable free-group C*-algebra. -/
def freeRankTwoCStarInclusion : FreeRankTwoCStar.{u} →⋆ₐ[ℂ] FreeCStar.{u} :=
  maximalGroupCStarMap (uliftGroupHom freeGroupRankTwoInclusion)

def freeRankTwoCStarRetraction : FreeCStar.{u} →⋆ₐ[ℂ] FreeRankTwoCStar.{u} :=
  maximalGroupCStarMap (uliftGroupHom freeGroupRankTwoRetraction)

theorem freeRankTwoCStar_leftInverse :
    Function.LeftInverse freeRankTwoCStarRetraction.{u} freeRankTwoCStarInclusion.{u} := by
  apply maximalGroupCStarMap_leftInverse
  intro x
  exact ULift.ext _ _ (freeGroupRankTwo_leftInverse x.down)

theorem freeRankTwoCStar_injective : Function.Injective freeRankTwoCStarInclusion.{u} :=
  freeRankTwoCStar_leftInverse.injective

#print axioms maximalGroupCStarMap_leftInverse
#print axioms freeRankTwoCStar_injective

end Papers.DixmierSpectra260926319v2.Certificate.DiscreteFullGroupCStar
