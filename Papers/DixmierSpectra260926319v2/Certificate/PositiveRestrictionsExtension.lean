module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Papers.DixmierSpectra260926319v2.Certificate.PositiveRestrictionsLeastIndex

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.PositiveRestrictions

open MeasureTheory

variable {G X β : Type*} [Group G] [MulAction G X]
  [MeasurableSpace X] [MeasurableSpace β]

/-- A countable group has an enumeration whose zeroth term is the identity. -/
noncomputable def enumerationWithIdentity [Countable G] : ℕ → G := by
  classical
  have : Encodable G := Encodable.ofCountable G
  exact fun n => if n = 0 then 1 else (Encodable.decode (n - 1)).getD 1

theorem enumerationWithIdentity_zero [Countable G] :
    enumerationWithIdentity (G := G) 0 = 1 := by
  simp [enumerationWithIdentity]

theorem enumerationWithIdentity_surjective [Countable G] :
    Function.Surjective (enumerationWithIdentity (G := G)) := by
  classical
  letI : Encodable G := Encodable.ofCountable G
  intro g
  refine ⟨Encodable.encode g + 1, ?_⟩
  simp [enumerationWithIdentity]

/-- The saturation of `S` by the enumerated group action. -/
def orbitSaturation (enum : ℕ → G) (S : Set X) : Set X :=
  {x | ∃ n, enum n • x ∈ S}

/-- The usual forward group saturation `⋃ g, g • S`. -/
def groupOrbitSaturation (S : Set X) : Set X :=
  {x | ∃ g : G, ∃ s : X, s ∈ S ∧ g • s = x}

/-- A representative in the saturation, with its witness retained. -/
abbrev OrbitSaturation (enum : ℕ → G) (S : Set X) :=
  {x : X // x ∈ orbitSaturation enum S}

theorem measurableSet_orbitSaturation (enum : ℕ → G) (S : Set X)
    (hS : MeasurableSet S)
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) :
    MeasurableSet (orbitSaturation enum S) := by
  unfold orbitSaturation
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro n
  exact hS.preimage (hact (enum n))

theorem orbitSaturation_eq_groupPreimage (enum : ℕ → G) (S : Set X)
    (h_enum : Function.Surjective enum) (x : X) :
    x ∈ orbitSaturation enum S ↔ ∃ g : G, g • x ∈ S := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨enum n, hn⟩
  · rintro ⟨g, hg⟩
    obtain ⟨n, rfl⟩ := h_enum g
    exact ⟨n, hg⟩

theorem orbitSaturation_eq_groupOrbitSaturation (enum : ℕ → G) (S : Set X)
    (h_enum : Function.Surjective enum) :
    orbitSaturation enum S = groupOrbitSaturation (G := G) S := by
  ext x
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨(enum n)⁻¹, enum n • x, hn, by simp⟩
  · rintro ⟨g, s, hs, hx⟩
    obtain ⟨n, hn⟩ := h_enum g⁻¹
    refine ⟨n, ?_⟩
    rw [hn, ← hx]
    simpa [mul_smul] using hs

theorem orbitSaturation_smul_mem (enum : ℕ → G) (S : Set X)
    (h_enum : Function.Surjective enum) (g : G) {x : X}
    (hx : x ∈ orbitSaturation enum S) : g • x ∈ orbitSaturation enum S := by
  rcases hx with ⟨n, hn⟩
  obtain ⟨m, hm⟩ := h_enum (enum n * g⁻¹)
  refine ⟨m, ?_⟩
  rw [hm]
  simpa [mul_smul] using hn

theorem orbitSaturation_smul_iff (enum : ℕ → G) (S : Set X)
    (h_enum : Function.Surjective enum) (g : G) (x : X) :
    x ∈ orbitSaturation enum S ↔ g • x ∈ orbitSaturation enum S := by
  constructor
  · exact orbitSaturation_smul_mem enum S h_enum g
  · intro hx
    have h := orbitSaturation_smul_mem enum S h_enum g⁻¹ hx
    simpa using h

/-- The least index whose group translate returns to `S`. -/
noncomputable def returnIndex (enum : ℕ → G) (S : Set X)
    (x : OrbitSaturation enum S) : ℕ :=
  leastIndex (fun n x => enum n • x ∈ S) x

theorem returnIndex_spec (enum : ℕ → G) (S : Set X)
    (x : OrbitSaturation enum S) :
    enum (returnIndex enum S x) • (x : X) ∈ S := by
  exact leastIndex_spec _ x

theorem returnIndex_min (enum : ℕ → G) (S : Set X)
    (x : OrbitSaturation enum S) {m : ℕ} (hm : enum m • (x : X) ∈ S) :
    returnIndex enum S x ≤ m := by
  exact leastIndex_min _ x hm

theorem measurable_returnIndex (enum : ℕ → G) (S : Set X)
    (hS : MeasurableSet S)
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) :
    Measurable (returnIndex enum S) := by
  apply measurable_leastIndex
  intro n
  exact hS.preimage (hact (enum n))

/-- The locus on which a fixed translate is the first return. -/
def returnBranch (enum : ℕ → G) (S : Set X) (n : ℕ) :
    Set (OrbitSaturation enum S) :=
  {x | returnIndex enum S x = n}

theorem measurableSet_returnBranch (enum : ℕ → G) (S : Set X)
    (hS : MeasurableSet S)
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) (n : ℕ) :
    MeasurableSet (returnBranch enum S n) := by
  change MeasurableSet ((returnIndex enum S) ⁻¹' {n})
  exact (MeasurableSet.singleton n).preimage (measurable_returnIndex enum S hS hact)

/-- On a return branch, evaluate `f` at the selected representative in `S`. -/
def returnBranchMap (enum : ℕ → G) (S : Set X) (f : S → β) (n : ℕ) :
    returnBranch enum S n → β := fun x =>
  f ⟨enum n • (x : OrbitSaturation enum S), by
    have h := returnIndex_spec enum S x.1
    rw [x.property] at h
    exact h⟩

theorem measurable_returnBranchMap (enum : ℕ → G) (S : Set X) (f : S → β)
    (hf : Measurable f)
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) (n : ℕ) :
    Measurable (returnBranchMap enum S f n) := by
  let toS : returnBranch enum S n → S := fun x =>
    ⟨enum n • (x : OrbitSaturation enum S), by
      have h := returnIndex_spec enum S x.1
      rw [x.property] at h
      exact h⟩
  have htoS : Measurable toS :=
    Measurable.subtype_mk ((hact (enum n)).comp
      (measurable_subtype_coe.comp measurable_subtype_coe))
  change Measurable (f ∘ toS)
  exact hf.comp htoS

theorem returnBranchMap_agree (enum : ℕ → G) (S : Set X) (f : S → β) :
    ∀ (i j : ℕ) (x : OrbitSaturation enum S)
      (hxi : x ∈ returnBranch enum S i) (hxj : x ∈ returnBranch enum S j),
      returnBranchMap enum S f i ⟨x, hxi⟩ = returnBranchMap enum S f j ⟨x, hxj⟩ := by
  intro i j x hxi hxj
  have hij : i = j := by
    change returnIndex enum S x = i at hxi
    change returnIndex enum S x = j at hxj
    exact hxi.symm.trans hxj
  subst j
  simp only [returnBranchMap]
  apply congrArg f
  apply Subtype.ext
  change enum i • (x : X) = enum (returnIndex enum S x) • (x : X)
  exact congrArg (fun k : ℕ => enum k • (x : X)) hij

theorem returnBranches_cover (enum : ℕ → G) (S : Set X) :
    (⋃ n, returnBranch enum S n) = Set.univ := by
  ext x
  constructor
  · intro _
    trivial
  · intro _
    exact Set.mem_iUnion.mpr ⟨returnIndex enum S x, rfl⟩

/-- Extend a measurable map on `S` to its enumerated orbit saturation by least return. -/
noncomputable def orbitHomExtension (enum : ℕ → G) (S : Set X) (f : S → β) :
    OrbitSaturation enum S → β :=
  Set.liftCover (returnBranch enum S) (returnBranchMap enum S f)
    (returnBranchMap_agree enum S f) (returnBranches_cover enum S)

theorem measurable_orbitHomExtension (enum : ℕ → G) (S : Set X) (f : S → β)
    (hf : Measurable f) (hS : MeasurableSet S)
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) :
    Measurable (orbitHomExtension enum S f) := by
  exact measurable_liftCover (returnBranch enum S)
    (measurableSet_returnBranch enum S hS hact)
    (returnBranchMap enum S f)
    (fun n => measurable_returnBranchMap enum S f hf hact n)
    (returnBranchMap_agree enum S f)
    (returnBranches_cover enum S)

/-- The selected point of `S` in the orbit of a saturated point. -/
noncomputable def selectedRepresentative (enum : ℕ → G) (S : Set X)
    (x : OrbitSaturation enum S) : S :=
  ⟨enum (returnIndex enum S x) • (x : X), returnIndex_spec enum S x⟩

theorem orbitHomExtension_eq_selectedRepresentative
    (enum : ℕ → G) (S : Set X) (f : S → β)
    (x : OrbitSaturation enum S) :
    orbitHomExtension enum S f x = f (selectedRepresentative enum S x) := by
  unfold orbitHomExtension selectedRepresentative
  rw [Set.liftCover_of_mem (i := returnIndex enum S x) (x := x) (by
    change returnIndex enum S x = returnIndex enum S x
    rfl)]
  rfl

theorem orbitHomExtension_agrees_on_S (enum : ℕ → G) (S : Set X) (f : S → β)
    (h0 : enum 0 = 1) (x : S) :
    orbitHomExtension enum S f ⟨(x : X), ⟨0, by simpa [h0] using x.property⟩⟩ = f x := by
  let y : OrbitSaturation enum S := ⟨(x : X), ⟨0, by simpa [h0] using x.property⟩⟩
  have h0mem : enum 0 • (x : X) ∈ S := by simpa [h0] using x.property
  have hidx : returnIndex enum S y = 0 := Nat.eq_zero_of_le_zero (returnIndex_min enum S y h0mem)
  rw [orbitHomExtension_eq_selectedRepresentative]
  apply congrArg f
  apply Subtype.ext
  change enum (returnIndex enum S y) • (x : X) = (x : X)
  rw [hidx, h0]
  simp

theorem orbitHomExtension_preserves_orbits
    (enum : ℕ → G) (S : Set X) (f : S → β)
    (T : β → β → Prop)
    (hhom : ∀ x y : S, (∃ g : G, g • (x : X) = (y : X)) → T (f x) (f y))
    (x y : OrbitSaturation enum S)
    (hxy : ∃ g : G, g • (x : X) = (y : X)) :
    T (orbitHomExtension enum S f x) (orbitHomExtension enum S f y) := by
  rw [orbitHomExtension_eq_selectedRepresentative, orbitHomExtension_eq_selectedRepresentative]
  rcases hxy with ⟨g, hxy⟩
  let i := returnIndex enum S x
  let j := returnIndex enum S y
  have hselected : ∃ h : G,
      h • ((selectedRepresentative enum S x : S) : X) =
        ((selectedRepresentative enum S y : S) : X) := by
    refine ⟨enum j * g * (enum i)⁻¹, ?_⟩
    change (enum j * g * (enum i)⁻¹) • (enum i • (x : X)) = enum j • (y : X)
    calc
      (enum j * g * (enum i)⁻¹) • (enum i • (x : X))
          = enum j • (g • ((enum i)⁻¹ • (enum i • (x : X)))) := by simp [mul_smul]
      _ = enum j • (g • (x : X)) := by rw [inv_smul_smul]
      _ = enum j • (y : X) := by rw [hxy]
  exact hhom (selectedRepresentative enum S x) (selectedRepresentative enum S y) hselected

/-- The paper's least-return extension, with the countable group enumeration supplied locally. -/
theorem exists_countable_orbitHomExtension [Countable G]
    (S : Set X) (f : S → β) (hf : Measurable f) (hS : MeasurableSet S)
    (hact : ∀ g : G, Measurable (fun x : X => g • x))
    (T : β → β → Prop)
    (hhom : ∀ x y : S, (∃ g : G, g • (x : X) = (y : X)) → T (f x) (f y)) :
    ∃ F : OrbitSaturation (enumerationWithIdentity (G := G)) S → β,
      Measurable F ∧
      (∀ x : S, ∃ hx : (x : X) ∈ orbitSaturation (enumerationWithIdentity (G := G)) S,
        F ⟨x, hx⟩ = f x) ∧
      (∀ (x y : OrbitSaturation (enumerationWithIdentity (G := G)) S),
        (∃ g : G, g • (x : X) = (y : X)) → T (F x) (F y)) := by
  let enum := enumerationWithIdentity (G := G)
  refine ⟨orbitHomExtension enum S f, measurable_orbitHomExtension enum S f hf hS hact,
    ?_, ?_⟩
  · intro x
    refine ⟨⟨0, ?_⟩, orbitHomExtension_agrees_on_S enum S f enumerationWithIdentity_zero x⟩
    simpa [enum, enumerationWithIdentity_zero] using x.property
  · intro x y hxy
    exact orbitHomExtension_preserves_orbits enum S f T hhom x y hxy

end Papers.DixmierSpectra260926319v2.Certificate.PositiveRestrictions

end
