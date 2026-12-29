module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.FiniteExtensionProperty
public import Mathlib.Order.Ideal

/-! Isometric partial homomorphisms between normed groups, and the back-and-forth method. -/

@[expose] public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology

section Graph

variable {G : Type u} {G' : Type v} [NormedAddCommGroup G] [NormedAddCommGroup G']

/-- A subgroup of the product of two normed groups is an [isometric graph](goal) if the two
coordinates of each of its elements have the same norm. Such a subgroup is the graph of an
isometric homomorphism between a subgroup of the first group and a subgroup of the second one. -/
def IsoGraph (Γ : AddSubgroup (G × G')) : Prop := ∀ z ∈ Γ, ‖z.1‖ = ‖z.2‖

/-- [The second coordinate of an element of an isometric graph is determined by the first
one](goal). -/
lemma IsoGraph.snd_eq {Γ : AddSubgroup (G × G')} (hΓ : IsoGraph Γ) {x : G} {y y' : G'}
    (h : (x, y) ∈ Γ) (h' : (x, y') ∈ Γ) : y = y' := by
  have h1 := hΓ _ (Γ.sub_mem h h')
  rw [Prod.mk_sub_mk, sub_self, norm_zero] at h1
  exact sub_eq_zero.mp (norm_eq_zero.mp h1.symm)

/-- [The first coordinate of an element of an isometric graph is determined by the second
one](goal). -/
lemma IsoGraph.fst_eq {Γ : AddSubgroup (G × G')} (hΓ : IsoGraph Γ) {x x' : G} {y : G'}
    (h : (x, y) ∈ Γ) (h' : (x', y) ∈ Γ) : x = x' := by
  have h1 := hΓ _ (Γ.sub_mem h h')
  rw [Prod.mk_sub_mk, sub_self, norm_zero] at h1
  exact sub_eq_zero.mp (norm_eq_zero.mp h1)

/-- [The closure of an isometric graph is an isometric graph](goal). -/
lemma IsoGraph.topologicalClosure {Γ : AddSubgroup (G × G')} (hΓ : IsoGraph Γ) :
    IsoGraph Γ.topologicalClosure := by
  intro z hz
  have hcl : IsClosed {z : G × G' | ‖z.1‖ = ‖z.2‖} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  exact closure_minimal (fun z hz ↦ hΓ z hz) hcl hz

/-- [Exchanging the coordinates of an isometric graph gives an isometric graph](goal). -/
lemma IsoGraph.swap {Γ : AddSubgroup (G × G')} (hΓ : IsoGraph Γ) :
    IsoGraph (Γ.map (AddEquiv.prodComm : G × G' ≃+ G' × G).toAddMonoidHom) := by
  rintro _ ⟨z, hz, rfl⟩
  exact (hΓ z hz).symm

/-- [An isometric graph with a dense first projection](hyp:hΓ,hd) and a complete second group
[defines an isometric homomorphism on the whole first group](goal), whose graph lies in the
closure of the given one. -/
theorem IsoGraph.exists_hom [CompleteSpace G'] {Γ : AddSubgroup (G × G')} (hΓ : IsoGraph Γ)
    (hd : Dense (Prod.fst '' (Γ : Set (G × G')))) :
    ∃ Φ : G →+ G', (∀ x, ‖Φ x‖ = ‖x‖) ∧ (∀ z ∈ Γ, Φ z.1 = z.2) ∧
      ∀ x, (x, Φ x) ∈ Γ.topologicalClosure := by
  have hcl := hΓ.topologicalClosure
  have hex (x : G) : ∃ y, (x, y) ∈ Γ.topologicalClosure := by
    obtain ⟨s, hs, hsx⟩ := mem_closure_iff_seq_limit.mp (hd x)
    choose z hz hzs using hs
    have hc : CauchySeq fun n ↦ (z n).2 := by
      have h1 : CauchySeq fun n ↦ (z n).1 := by
        simp only [hzs]
        exact hsx.cauchySeq
      rw [Metric.cauchySeq_iff] at h1 ⊢
      intro ε hε
      obtain ⟨n₀, hn₀⟩ := h1 ε hε
      refine ⟨n₀, fun m hm n hn ↦ ?_⟩
      have h2 := hn₀ m hm n hn
      rw [dist_eq_norm] at h2 ⊢
      rwa [← Prod.snd_sub, ← hΓ _ (Γ.sub_mem (hz m) (hz n)), Prod.fst_sub]
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨y, mem_closure_of_tendsto (f := z) (b := atTop) ?_ (.of_forall hz)⟩
    refine Tendsto.prodMk_nhds ?_ hy
    simp only [hzs]
    exact hsx
  choose Φ hΦ using hex
  refine ⟨AddMonoidHom.mk' Φ fun x y ↦ ?_, fun x ↦ (hcl _ (hΦ x)).symm, fun z hz ↦ ?_, hΦ⟩
  · exact hcl.snd_eq (hΦ (x + y)) (Γ.topologicalClosure.add_mem (hΦ x) (hΦ y))
  · exact hcl.snd_eq (hΦ z.1) (Γ.le_topologicalClosure hz)

/-- [An isometric graph with dense projections](hyp:hΓ,hd,hd') between complete groups [defines an
isometric isomorphism](goal). -/
theorem IsoGraph.exists_equiv [CompleteSpace G] [CompleteSpace G'] {Γ : AddSubgroup (G × G')}
    (hΓ : IsoGraph Γ) (hd : Dense (Prod.fst '' (Γ : Set (G × G'))))
    (hd' : Dense (Prod.snd '' (Γ : Set (G × G')))) :
    ∃ e : G ≃+ G', Isometry e ∧ ∀ z ∈ Γ, e z.1 = z.2 := by
  obtain ⟨Φ, hΦ, hΦΓ, hΦcl⟩ := hΓ.exists_hom hd
  have hiso : Isometry Φ := AddMonoidHomClass.isometry_of_norm Φ hΦ
  have hsurj : Function.Surjective Φ := by
    have hr : IsClosed (Set.range Φ) := hiso.isClosedEmbedding.isClosed_range
    have hdr : Dense (Set.range Φ) := hd'.mono (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z.1, hΦΓ z hz⟩)
    exact Set.range_eq_univ.mp (hr.closure_eq ▸ hdr.closure_eq)
  exact ⟨AddEquiv.ofBijective Φ ⟨hiso.injective, hsurj⟩, hiso, hΦΓ⟩

/-- Let [every isometric graph of a certain kind](hyp:hC) [be contained in one of the same kind that
meets any given set of a countable family](hyp:hext). [Each graph of this kind is contained in an
isometric graph that meets all sets of the family](goal). -/
theorem exists_isoGraph_meeting (C : AddSubgroup (G × G') → Prop)
    (hC : ∀ Γ, C Γ → IsoGraph Γ) {ι : Type*} [Countable ι] (S : ι → Set (G × G'))
    (hext : ∀ Γ, C Γ → ∀ i, ∃ Γ', C Γ' ∧ Γ ≤ Γ' ∧ ∃ z ∈ Γ', z ∈ S i)
    (Γ₀ : AddSubgroup (G × G')) (h₀ : C Γ₀) :
    ∃ Γ : AddSubgroup (G × G'), IsoGraph Γ ∧ Γ₀ ≤ Γ ∧ ∀ i, ∃ z ∈ Γ, z ∈ S i := by
  have : Encodable ι := Encodable.ofCountable ι
  let 𝒟 (i : ι) : Order.Cofinal {Γ // C Γ} :=
    { carrier := {Γ | ∃ z ∈ Γ.val, z ∈ S i}
      isCofinal := fun Γ ↦ by
        obtain ⟨Γ', h1, h2, h3⟩ := hext Γ.val Γ.property i
        exact ⟨⟨Γ', h1⟩, h3, h2⟩ }
  let s := Order.sequenceOfCofinals ⟨Γ₀, h₀⟩ 𝒟
  have hs : Monotone s := Order.sequenceOfCofinals.monotone _ 𝒟
  have hdir : Directed (· ≤ ·) fun n ↦ (s n).val :=
    (show Monotone fun n ↦ (s n).val from fun m n h ↦ hs h).directed_le
  refine ⟨⨆ n, (s n).val, fun z hz ↦ ?_, le_iSup (fun n ↦ (s n).val) 0, fun i ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (AddSubgroup.mem_iSup_of_directed hdir).mp hz
    exact hC _ (s n).property z hn
  · obtain ⟨z, hz, hzS⟩ := Order.sequenceOfCofinals.encode_mem ⟨Γ₀, h₀⟩ 𝒟 i
    exact ⟨z, (AddSubgroup.mem_iSup_of_directed hdir).mpr ⟨_, hz⟩, hzS⟩

end Graph

section Finite

variable {r : ℝ≥0∞} {N : ℕ} {G G' : Type u} [NormedAddCommGroup G] [NormedAddCommGroup G']

/-- [A finite isometric graph](hyp:hΓ) can be enlarged so that [a given element of finite
order](hyp:ha) belongs to its first projection, if the second group has [the finite extension
property](hyp:hG'), [and stays finite](goal). -/
lemma IsoGraph.exists_forth (hG : InNormedClass r N G) (hG' : HasFiniteExtension r N G')
    {Γ : AddSubgroup (G × G')} (hΓ : IsoGraph Γ) [Finite Γ] {a : G} (ha : IsOfFinAddOrder a) :
    ∃ Γ' : AddSubgroup (G × G'), (IsoGraph Γ' ∧ Finite Γ') ∧ Γ ≤ Γ' ∧ ∃ z ∈ Γ', z.1 = a := by
  have : Finite (AddSubgroup.zmultiples a) := ha.finite_zmultiples
  obtain ⟨D, _, _, j, f, b, hD, hj, hf, hb⟩ := exists_finite_receiver hG
    ((AddMonoidHom.fst G G').comp Γ.subtype) (AddSubgroup.zmultiples a).subtype
  obtain ⟨ψ, hψ, hψf⟩ := hG' D hD Γ f ((AddMonoidHom.snd G G').comp Γ.subtype) fun z ↦ by
    rw [← hj, hf]
    exact hΓ _ z.property
  refine ⟨(j.prod ψ).range, ⟨?_, ?_⟩, fun z hz ↦ ⟨f ⟨z, hz⟩, ?_⟩,
    (j.prod ψ) (b ⟨a, AddSubgroup.mem_zmultiples a⟩), ⟨_, rfl⟩, hb _⟩
  · rintro _ ⟨d, rfl⟩
    exact (hj d).trans (hψ d).symm
  · exact Finite.of_surjective _ (j.prod ψ).rangeRestrict_surjective
  · exact Prod.ext (hf ⟨z, hz⟩) (hψf ⟨z, hz⟩)

/-- [A group of the class](hyp:hG) [with dense elements of finite order](hyp:ht) [contains a dense
sequence of elements of finite order](goal). -/
lemma exists_dense_torsion_seq (hG : InNormedClass r N G)
    (ht : Dense {x : G | IsOfFinAddOrder x}) :
    ∃ a : ℕ → G, (∀ n, IsOfFinAddOrder (a n)) ∧ DenseRange a := by
  have := hG.separable
  have : SecondCountableTopology G := UniformSpace.secondCountable_of_separable G
  have : Nonempty {x : G // IsOfFinAddOrder x} := ⟨⟨0, IsOfFinAddOrder.zero⟩⟩
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq {x : G // IsOfFinAddOrder x}
  exact ⟨fun n ↦ a n, fun n ↦ (a n).property,
    ht.denseRange_val.comp ha continuous_subtype_val⟩

/-- Let two complete groups [of the class](hyp:hG,hG') [with dense elements of finite
order](hyp:ht,ht') have [the finite extension property](hyp:hE,hE'). [Every finite isometric
graph](hyp:hΓ) between them [extends to an isometric isomorphism](goal). -/
theorem IsoGraph.exists_equiv_of_finite [CompleteSpace G] [CompleteSpace G']
    (hG : InNormedClass r N G) (hG' : InNormedClass r N G')
    (ht : Dense {x : G | IsOfFinAddOrder x}) (ht' : Dense {x : G' | IsOfFinAddOrder x})
    (hE : HasFiniteExtension r N G) (hE' : HasFiniteExtension r N G')
    {Γ : AddSubgroup (G × G')} (hΓ : IsoGraph Γ) (hfin : Finite Γ) :
    ∃ e : G ≃+ G', Isometry e ∧ ∀ z ∈ Γ, e z.1 = z.2 := by
  obtain ⟨a, ha, had⟩ := exists_dense_torsion_seq hG ht
  obtain ⟨b, hb, hbd⟩ := exists_dense_torsion_seq hG' ht'
  let S : ℕ ⊕ ℕ → Set (G × G') := Sum.elim (fun n ↦ {z | z.1 = a n}) fun n ↦ {z | z.2 = b n}
  obtain ⟨Λ, hΛ, hΓΛ, hS⟩ := exists_isoGraph_meeting (fun Γ ↦ IsoGraph Γ ∧ Finite Γ)
    (fun _ h ↦ h.1) S (fun Γ hΓ i ↦ by
      have := hΓ.2
      rcases i with n | n
      · exact hΓ.1.exists_forth hG hE' (ha n)
      · let σ : G × G' ≃+ G' × G := AddEquiv.prodComm
        have : Finite (Γ.map σ.toAddMonoidHom) := Set.Finite.image σ hΓ.2
        obtain ⟨Γ', ⟨h1, h2⟩, h3, z, hz, hzb⟩ := hΓ.1.swap.exists_forth hG' hE (hb n)
        let τ : G' × G ≃+ G × G' := AddEquiv.prodComm
        refine ⟨Γ'.map τ.toAddMonoidHom, ⟨h1.swap, Set.Finite.image τ h2⟩, fun w hw ↦ ?_,
          τ z, ⟨z, hz, rfl⟩, hzb⟩
        exact ⟨σ w, h3 ⟨w, hw, rfl⟩, rfl⟩) Γ ⟨hΓ, hfin⟩
  obtain ⟨e, he, heΛ⟩ := hΛ.exists_equiv
    (had.mono (by
      rintro _ ⟨n, rfl⟩
      obtain ⟨z, hz, h⟩ := hS (.inl n)
      exact ⟨z, hz, h⟩))
    (hbd.mono (by
      rintro _ ⟨n, rfl⟩
      obtain ⟨z, hz, h⟩ := hS (.inr n)
      exact ⟨z, hz, h⟩))
  exact ⟨e, he, fun z hz ↦ heΛ z (hΓΛ hz)⟩

end Finite

end Papers.NiemiecUniversalGroups260925151v1
