module

public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker

/-! Finite relative embeddings into countable sums, using rational-circle characters. -/

@[expose] public section

namespace Papers.NiemiecUniversalGroups260925151v1

-- @node: finite_finsupp_relativeExtension
/-- For a finite abelian group and an abelian target group, suppose
[a homomorphism from the target group to the rational circle is injective](hyp:hj) and
[every rational-circle character of the finite group lifts through that homomorphism to
the target group](hyp:hlift). Then [any injective homomorphism from a subgroup into the
countable direct sum of the target group](hyp:hf)
[extends to an injective homomorphism from the whole finite group into that direct
sum](goal). -/
lemma finite_finsupp_relativeExtension {B D : Type*} [AddCommGroup B] [Finite B]
    [AddCommGroup D] (j : D →+ AddCircle (1 : ℚ)) (hj : Function.Injective j)
    (hlift : ∀ χ : B →+ AddCircle (1 : ℚ), ∃ ψ : B →+ D, j.comp ψ = χ)
    (A : AddSubgroup B) (f : A →+ (ℕ →₀ D)) (hf : Function.Injective f) :
    ∃ g : B →+ (ℕ →₀ D), Function.Injective g ∧ ∀ a : A, g a = f a := by
  classical
  let _ := Fintype.ofFinite B
  let _ := Fintype.ofFinite A
  let s : Finset ℕ := Finset.univ.biUnion fun a : A ↦ (f a).support
  have hs (a : A) (i : ℕ) (hi : i ∉ s) : f a i = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro h
    exact hi (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, h⟩)
  have hext (i : s) : ∃ ψ : B →+ D, ∀ a : A, ψ a = f a i := by
    obtain ⟨χ, hχ⟩ := Module.Baer.extension_property_addMonoidHom
      (Module.Baer.of_divisible (AddCircle (1 : ℚ))) A.subtype A.subtype_injective
        (j.comp ((Finsupp.applyAddHom (i : ℕ)).comp f))
    obtain ⟨ψ, hψ⟩ := hlift χ
    refine ⟨ψ, fun a ↦ hj ?_⟩
    exact (DFunLike.congr_fun hψ (a : B)).trans (DFunLike.congr_fun hχ a)
  choose ψ hψ using hext
  let e : B →+ (ℕ →₀ D) :=
    { toFun := fun b ↦ Finsupp.onFinset s
        (fun i ↦ if hi : i ∈ s then ψ ⟨i, hi⟩ b else 0)
        (by intro i hi; by_contra h; simp [h] at hi)
      map_zero' := by ext i; simp
      map_add' := by intro b c; ext i; by_cases hi : i ∈ s <;> simp [hi] }
  have he (a : A) : e a = f a := by
    ext i
    by_cases hi : i ∈ s
    · simpa [e, hi] using hψ ⟨i, hi⟩ a
    · simp [e, hi, hs a i hi]
  have he_off (b : B) (i : ℕ) (hi : i ∉ s) : e b i = 0 := by simp [e, hi]
  let Q := B ⧸ A
  let π : B →+ Q := QuotientAddGroup.mk' A
  let _ := Fintype.ofFinite Q
  have hsep (q : Q) : ∃ χ : Q →+ AddCircle (1 : ℚ), χ q = 0 → q = 0 := by
    by_cases hq : q = 0
    · exact ⟨0, fun _ ↦ hq⟩
    · obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hq
      exact ⟨χ, fun h ↦ (hχ h).elim⟩
  choose χ hχ using hsep
  choose θ hθ using fun q : Q ↦ hlift ((χ q).comp π)
  have hθA (q : Q) (a : A) : θ q a = 0 := by
    apply hj
    rw [map_zero]
    change (j.comp (θ q)) a = 0
    rw [hθ]
    change (χ q) (π a) = 0
    rw [show π a = 0 from (QuotientAddGroup.eq_zero_iff _).mpr a.property, map_zero]
  let v : B →+ (Q →₀ D) :=
    { toFun := fun b ↦ Finsupp.equivFunOnFinite.symm (fun q ↦ θ q b)
      map_zero' := by ext q; exact map_zero (θ q)
      map_add' := by intro b c; ext q; exact map_add (θ q) b c }
  have hvA (a : A) : v a = 0 := by ext q; exact hθA q a
  let m := s.sup id + 1
  let k : Q ↪ ℕ :=
    { toFun := fun q ↦ m + (Fintype.equivFin Q q).val
      inj' := fun q r h ↦ (Fintype.equivFin Q).injective
        (Fin.ext (Nat.add_left_cancel h)) }
  have hk (q : Q) : k q ∉ s := by
    intro h
    have := Finset.le_sup (f := id) h
    change s.sup id + 1 + (Fintype.equivFin Q q).val ≤ s.sup id at this
    omega
  let w : B →+ (ℕ →₀ D) := (Finsupp.embDomain.addMonoidHom k).comp v
  have hw (b : B) (q : Q) : w b (k q) = θ q b := by
    exact Finsupp.embDomain_apply_self k (v b) q
  have hwA (a : A) : w a = 0 := by simp [w, hvA a]
  let g := e + w
  have hg (a : A) : g a = f a := by simp [g, he a, hwA a]
  refine ⟨g, (injective_iff_map_eq_zero g).mpr ?_, hg⟩
  intro b hb
  have hθb : θ (π b) b = 0 := by
    have h := DFunLike.congr_fun hb (k (π b))
    simpa [g, he_off b _ (hk (π b)), hw] using h
  have hπ : π b = 0 := by
    apply hχ (π b)
    have h := DFunLike.congr_fun (hθ (π b)) b
    simpa [hθb] using h.symm
  have hbA : b ∈ A := (QuotientAddGroup.eq_zero_iff b).mp hπ
  have hf0 : f ⟨b, hbA⟩ = f 0 := by rw [← hg ⟨b, hbA⟩]; simpa using hb
  exact congrArg Subtype.val (hf hf0)

-- @node: zmodRationalCircle
/-- For [a nonzero natural modulus](hyp:N), the [homomorphism from the integers modulo
that modulus to the rational circle](goal) sends a residue class to its integer
representative divided by the modulus, taken modulo one. -/
noncomputable def zmodRationalCircle (N : ℕ) [NeZero N] :
    ZMod N →+ AddCircle (1 : ℚ) :=
  ZMod.lift N ⟨AddMonoidHom.mk' (fun z : ℤ ↦ (((z : ℚ) / N : ℚ) : AddCircle (1 : ℚ)))
    (by intro a b; simp [add_div]),
    by simp [div_self (show (N : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne N)),
      AddCircle.coe_period]⟩

-- @node: zmodRationalCircle_intCast
/-- For a nonzero natural modulus and any integer,
[the canonical rational-circle homomorphism sends that integer's residue class to the
integer divided by the modulus, taken modulo one](goal). -/
lemma zmodRationalCircle_intCast (N : ℕ) [NeZero N] (z : ℤ) :
    zmodRationalCircle N (z : ZMod N) = (((z : ℚ) / N : ℚ) : AddCircle (1 : ℚ)) := by
  simp [zmodRationalCircle]

-- @node: zmodRationalCircle_injective
/-- For every nonzero natural modulus,
[the canonical homomorphism from the integers modulo that modulus to the rational circle
is injective](goal). -/
lemma zmodRationalCircle_injective (N : ℕ) [NeZero N] :
    Function.Injective (zmodRationalCircle N) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [zmodRationalCircle_intCast, AddCircle.coe_eq_zero_iff] at hx
  obtain ⟨k, hk⟩ := hx
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hz : z = k * (N : ℤ) := by
    have h : (z : ℚ) = (k : ℚ) * (N : ℚ) := by
      simpa using (div_eq_iff hN).mp (by simpa using hk.symm)
    exact_mod_cast h
  rw [hz]
  simp

-- @node: rationalCircle_character_lift_zmod
/-- If [multiplication by a nonzero natural modulus annihilates every element of an
abelian group](hyp:hB), then [every homomorphism from that group to the rational circle
lifts to a homomorphism into the integers modulo that modulus, whose composition with
the canonical rational-circle homomorphism is the original character](goal). -/
lemma rationalCircle_character_lift_zmod (N : ℕ) [NeZero N]
    {B : Type*} [AddCommGroup B] (hB : ∀ b : B, N • b = 0)
    (χ : B →+ AddCircle (1 : ℚ)) :
    ∃ ψ : B →+ ZMod N, (zmodRationalCircle N).comp ψ = χ := by
  classical
  let j := zmodRationalCircle N
  have hrange (b : B) : χ b ∈ j.range := by
    have hb : N • χ b = 0 := by rw [← map_nsmul, hB b, map_zero]
    obtain ⟨m, hm, h⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ))
      (NeZero.pos N)).mp hb
    refine ⟨(m : ZMod N), ?_⟩
    change zmodRationalCircle N (m : ZMod N) = χ b
    have hm := zmodRationalCircle_intCast N (m : ℤ)
    simp only [Int.cast_natCast] at hm
    rw [hm]
    simpa only [mul_one] using h
  let e : ZMod N ≃+ j.range := AddMonoidHom.ofInjective (zmodRationalCircle_injective N)
  let ψ := e.symm.toAddMonoidHom.comp (χ.codRestrict j.range hrange)
  refine ⟨ψ, ?_⟩
  ext b
  exact congrArg Subtype.val (e.apply_symm_apply ⟨χ b, hrange b⟩)

end Papers.NiemiecUniversalGroups260925151v1
