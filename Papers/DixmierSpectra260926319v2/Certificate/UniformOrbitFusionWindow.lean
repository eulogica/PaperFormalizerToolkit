module

public import Papers.DixmierSpectra260926319v2.Certificate.OrbitClosureFusion
public import Mathlib.Topology.Algebra.MulAction

/-!
# A basis neighborhood for the next stage of orbit fusion

The finitely many requirements can be enforced on an open neighborhood of the
central point. A basis refinement with closure in that neighborhood then gives
all the closure and cross-avoidance conditions at once.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set Topology TopologicalSpace

variable {G X I J : Type*} [Group G] [MulAction G X] [MetricSpace X]

/-- Append a binary digit to a finite family of prefix words. -/
def orbitFusionBranch (g : I → G) (shift : G) (b : Bool × I) : G :=
  if b.1 then g b.2 * shift else g b.2

/-- The constraints on the next basis neighborhood in TeX 3679–3692. -/
structure OrbitFusionWindow
    (r : X) (U V : Set X) (g : I → G) (shift : G) (K : Set (X × X))
    (W : J → Set X) (ε : ℝ) : Prop where
  mem : r ∈ V
  closure_subset : closure V ⊆ U
  shifted_subset : MapsTo (fun x ↦ shift • x) (closure V) U
  /-- The common bound is below `ε`, so the diameter is strictly below `ε`. -/
  small : ∀ b : Bool × I, ∀ x ∈ closure V, ∀ y ∈ closure V,
    dist (orbitFusionBranch g shift b • x) (orbitFusionBranch g shift b • y) ≤ 2 * ε / 3
  avoids : ∀ s u : I,
    Disjoint (((fun x ↦ orbitFusionBranch g shift (false, s) • x) '' closure V) ×ˢ
      ((fun x ↦ orbitFusionBranch g shift (true, u) • x) '' closure V)) K
  hits : ∀ (b : Bool × I) (j : J),
    MapsTo (fun x ↦ orbitFusionBranch g shift b • x) (closure V) (W j)

/-- Given finite cross avoidance at the central point, the next basis neighborhood
can satisfy all shrinkage, avoidance, and open-hit requirements. -/
theorem exists_orbitFusionWindow
    [TopologicalSpace G] [ContinuousSMul G X] [SecondCountableTopology X] [Finite I] [Finite J]
    (r : X) {U : Set X} (hU : IsOpen U) (hr : r ∈ U) (g : I → G) (shift : G)
    (hShift : shift • r ∈ U) {K : Set (X × X)} (hK : IsClosed K)
    (hCross : ∀ s u : I, (g s • r, g u • (shift • r)) ∉ K)
    (W : J → Set X) (hW : ∀ j, IsOpen (W j))
    (hHit : ∀ (b : Bool × I) (j : J), orbitFusionBranch g shift b • r ∈ W j)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ V : countableBasis X, OrbitFusionWindow r U V.val g shift K W ε := by
  classical
  let act (b : Bool × I) (x : X) : X := orbitFusionBranch g shift b • x
  have hAct (b : Bool × I) : Continuous (act b) := continuous_const_smul _
  have hRectangles (p : I × I) :
      ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧
        act (false, p.1) r ∈ A ∧ act (true, p.2) r ∈ B ∧ A ×ˢ B ⊆ Kᶜ := by
    apply isOpen_prod_iff.1 hK.isOpen_compl
    change (act (false, p.1) r, act (true, p.2) r) ∉ K
    simpa [act, orbitFusionBranch, smul_smul] using
      hCross p.1 p.2
  choose A B hA hB hrA hrB hAvoid using hRectangles
  let prior : Set X := U ∩ (fun x ↦ shift • x) ⁻¹' U
  let balls (b : Bool × I) : Set X := act b ⁻¹' Metric.ball (act b r) (ε / 3)
  let rectangles (p : I × I) : Set X :=
    (act (false, p.1) ⁻¹' A p) ∩ (act (true, p.2) ⁻¹' B p)
  let guards (q : (Bool × I) × J) : Set X := act q.1 ⁻¹' W q.2
  let T : Set X := prior ∩ ((⋂ b, balls b) ∩ ((⋂ p, rectangles p) ∩ ⋂ q, guards q))
  have hTOpen : IsOpen T :=
    (hU.inter (hU.preimage (continuous_const_smul shift))).inter
      ((isOpen_iInter_of_finite fun b ↦ Metric.isOpen_ball.preimage (hAct b)).inter
        ((isOpen_iInter_of_finite fun p ↦
          ((hA p).preimage (hAct (false, p.1))).inter ((hB p).preimage (hAct (true, p.2)))).inter
          (isOpen_iInter_of_finite fun q ↦ (hW q.2).preimage (hAct q.1))))
  have hε3 : 0 < ε / 3 := by linarith
  have hrT : r ∈ T :=
    ⟨⟨hr, hShift⟩, Set.mem_iInter.2 (fun _ ↦ Metric.mem_ball_self hε3),
      Set.mem_iInter.2 (fun p ↦ ⟨hrA p, hrB p⟩), Set.mem_iInter.2 fun q ↦ hHit q.1 q.2⟩
  obtain ⟨O, hO, hrO, hOT, _⟩ := exists_buffered_metric_window hTOpen hrT ε hε
  obtain ⟨V, hV, hrV, hVO⟩ := (isBasis_countableBasis X).isOpen_iff.1 hO r hrO
  have hVT : closure V ⊆ T := (closure_mono hVO).trans hOT
  refine ⟨⟨V, hV⟩, ⟨hrV, fun _ hx ↦ (hVT hx).1.1, fun _ hx ↦ (hVT hx).1.2, ?_, ?_, ?_⟩⟩
  · intro b x hx y hy
    have hxBall : act b x ∈ Metric.ball (act b r) (ε / 3) := Set.mem_iInter.1 (hVT hx).2.1 b
    have hyBall : act b y ∈ Metric.ball (act b r) (ε / 3) := Set.mem_iInter.1 (hVT hy).2.1 b
    have hxDist := Metric.mem_ball.1 hxBall
    have hyDist := Metric.mem_ball.1 hyBall
    have hTriangle := dist_triangle (act b x) (act b r) (act b y)
    rw [dist_comm (act b r) (act b y)] at hTriangle
    change dist (act b x) (act b y) ≤ 2 * ε / 3
    linarith
  · intro s u
    apply Set.disjoint_left.2
    rintro p ⟨⟨x, hx, hxEq⟩, ⟨y, hy, hyEq⟩⟩
    have hxRect : x ∈ rectangles (s, u) := Set.mem_iInter.1 (hVT hx).2.2.1 (s, u)
    have hyRect : y ∈ rectangles (s, u) := Set.mem_iInter.1 (hVT hy).2.2.1 (s, u)
    have hFirst : act (false, s) x ∈ A (s, u) := hxRect.1
    have hSecond : act (true, u) y ∈ B (s, u) := hyRect.2
    exact hAvoid (s, u) ⟨hxEq ▸ hFirst, hyEq ▸ hSecond⟩
  · intro b j x hx
    exact Set.mem_iInter.1 (hVT hx).2.2.2 (b, j)

end Papers.DixmierSpectra260926319v2.Certificate

end
