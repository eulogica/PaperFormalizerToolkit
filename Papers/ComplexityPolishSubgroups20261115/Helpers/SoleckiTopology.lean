module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.Solecki

/-!
# Vocabulary for the literal first Solecki construction

The set formula is defined for arbitrary subgroup topologies. For compatible Polish
subgroups the topology and its full translated neighborhood basis are inherited from
the preserved, checked constructor. No topology or regularity premise is added.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter
open scoped Topology

-- @env: S1
variable {G : Type*} [Group G] [TopologicalSpace G]
  -- @realizes G(ambient group with its specified topology)

/-- The two-sided ambient-closure formula, without a Polishness prerequisite.
The inverse translations spell membership in the two translated closures. -/
-- @node: def:first-solecki-construction
def soleckiFirst (H : Subgroup G) (tH : TopologicalSpace H) : Set G :=
  {g | ∀ V : Set H, @IsOpen H tH V → (1 : H) ∈ V →
    ∃ a b : H,
      (a : G)⁻¹ * g ∈ closure ((fun h : H ↦ (h : G)) '' V) ∧
      g * (b : G)⁻¹ ∈ closure ((fun h : H ↦ (h : G)) '' V)}
  -- @realizes s_\alpha^H(G)(first-stage two-sided translated closure carrier)
  -- @realizes V(intrinsically open identity neighborhoods)

variable [IsTopologicalGroup G] [PolishSpace G]

/-- The set formula is literally the carrier used by the checked source constructor. -/
lemma soleckiFirst_eq_firstCarrier (H : PolishSubgroup G) :
    soleckiFirst H.subgroup H.topology = Solecki.firstCarrier H := rfl

/-- The intrinsic topology of the actual first Solecki Polish subgroup. -/
-- @node: def:solecki-stage-topology
@[instance_reducible]
noncomputable def soleckiFirstTopology (H : PolishSubgroup G) :
    TopologicalSpace (soleckiFirstPolishSubgroup H).subgroup :=
  (soleckiFirstPolishSubgroup H).topology
  -- @realizes H(source Polish subgroup with its intrinsic compatible topology)
  -- @realizes s_\alpha^H(G)(canonical intrinsic first-stage topology)

/-- The full neighborhood basis at every point, inherited from the checked constructor. -/
lemma soleckiFirstTopology_hasBasis (H : PolishSubgroup G)
    (x : (soleckiFirstPolishSubgroup H).subgroup) : -- @realizes x(point of the actual stage)
    (@nhds _ (soleckiFirstTopology H) x).HasBasis
      (fun W : Set H.subgroup ↦ @IsOpen _ H.topology W ∧ (1 : H.subgroup) ∈ W)
      -- @realizes W(intrinsic open identity neighborhood giving the translated basis)
      (fun W ↦ {y : (soleckiFirstPolishSubgroup H).subgroup |
        (y : G) ∈ Solecki.translatedAmbientClosure H W (x : G)}) :=
  soleckiFirstPolishSubgroup_hasBasis H x

end Papers.ComplexityPolishSubgroups20261115
