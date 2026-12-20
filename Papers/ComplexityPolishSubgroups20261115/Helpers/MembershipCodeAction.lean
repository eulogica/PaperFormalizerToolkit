module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.MembershipCodeIsoBorel

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures

open Set

theorem relationRankBelow_congr {R S : ℕ → ℕ → Prop} (σ : Equiv.Perm ℕ)
    (h : ∀ i j, R i j ↔ S (σ i) (σ j)) (α : Ordinal.{0}) (n : ℕ) :
    relationRankBelow R α n ↔ relationRankBelow S α (σ n) := by
  refine wellFounded_lt.induction (C := fun β ↦ ∀ n,
    relationRankBelow R β n ↔ relationRankBelow S β (σ n)) α ?_ n
  intro β ih k
  rw [relationRankBelow_eq R β k, relationRankBelow_eq S β (σ k)]
  constructor
  · rintro ⟨γ, hBelow⟩
    refine ⟨γ, ?_⟩
    intro j hj
    obtain ⟨i, rfl⟩ := σ.surjective j
    exact (ih γ.val γ.property i).mp (hBelow i ((h i k).mpr hj))
  · rintro ⟨γ, hBelow⟩
    exact ⟨γ, fun i hi ↦ (ih γ.val γ.property i).mpr (hBelow (σ i) ((h i k).mp hi))⟩

namespace MembershipCode

/-- Relabel all three coordinates with the same permutation of the naturals. -/
def relabel (σ : Equiv.Perm ℕ) (c : MembershipCode) : MembershipCode :=
  ((fun n ↦ c.1.1 (σ.symm n), σ c.root), fun m n ↦ c.2 (σ.symm m) (σ.symm n))

theorem relabeledBy_relabel (c : MembershipCode) (σ : Equiv.Perm ℕ) :
    relabeledBy c (relabel σ c) σ := by
  refine ⟨?_, rfl, ?_⟩
  · intro n
    change c.1.1 n = true ↔ c.1.1 (σ.symm (σ n)) = true
    rw [Equiv.symm_apply_apply]
  · intro m n
    change c.2 m n = true ↔ c.2 (σ.symm (σ m)) (σ.symm (σ n)) = true
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem relabeledBy.valid {c d : MembershipCode} {σ : Equiv.Perm ℕ} {α : CountableOrdinal}
    (hr : relabeledBy c d σ) (hc : c.valid α) : d.valid α := by
  obtain ⟨hDom, hRoot, hRel⟩ := hr
  refine ⟨hRoot ▸ (hDom c.root).mp hc.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b he
    obtain ⟨m, rfl⟩ := σ.surjective a
    obtain ⟨n, rfl⟩ := σ.surjective b
    obtain ⟨hm, hn⟩ := hc.2.1 m n ((hRel m n).mpr he)
    exact ⟨(hDom m).mp hm, (hDom n).mp hn⟩
  · intro a b ha hb he
    obtain ⟨m, rfl⟩ := σ.surjective a
    obtain ⟨n, rfl⟩ := σ.surjective b
    apply congrArg σ
    refine hc.2.2.1 m n ((hDom m).mpr ha) ((hDom n).mpr hb) (fun k ↦ ?_)
    exact (hRel k m).trans ((he (σ k)).trans (hRel k n).symm)
  · intro a ha
    obtain ⟨m, rfl⟩ := σ.surjective a
    exact (relationRankBelow_congr σ hRel α.val m).mp (hc.2.2.2.1 m ((hDom m).mpr ha))
  · intro a ha
    obtain ⟨m, rfl⟩ := σ.surjective a
    rw [← hRoot]
    exact (hc.2.2.2.2.1 m ((hDom m).mpr ha)).lift σ (fun i j h ↦ (hRel i j).mp h)
  · have hImg : σ '' {n | ¬c.active n} = {n | ¬d.active n} := by
      ext n
      obtain ⟨m, rfl⟩ := σ.surjective n
      constructor
      · rintro ⟨i, hi, he⟩
        have hm : i = m := σ.injective he
        exact fun h ↦ hi (hm.symm ▸ (hDom m).mpr h)
      · intro hn
        exact ⟨m, fun hm ↦ hn ((hDom m).mp hm), rfl⟩
    have hInf : {n | ¬d.active n}.Infinite := hImg ▸ hc.infinite_inactive.image σ.injective.injOn
    intro k
    obtain ⟨n, hn, hkn⟩ := Set.infinite_iff_exists_gt.mp hInf k
    exact ⟨n, hkn, hn⟩

theorem valid_relabel {c : MembershipCode} {α : CountableOrdinal} (hc : c.valid α)
    (σ : Equiv.Perm ℕ) : (relabel σ c).valid α :=
  (relabeledBy_relabel c σ).valid hc

theorem toLanguageCode_relabel (c : MembershipCode) (σ : Equiv.Perm ℕ) :
    toLanguageCode (relabel σ c) = σ • toLanguageCode c :=
  ((relabeledBy_iff_smul_toLanguageCode c (relabel σ c) σ).mp (relabeledBy_relabel c σ)).symm

end MembershipCode
end Papers.ComplexityPolishSubgroups20261115.CountableStructures
