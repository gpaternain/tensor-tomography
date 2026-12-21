import LocalTrace
import ShrinkBox
import FlowEvolution

namespace OnePatch.Physical.Geometry.Contour
open Recenter Set MeasureTheory Boxes Filter CoreNorm Concrete
open Laurent Laurent.Circle Frequency Topology Metric
open scoped BoundedContinuousFunction ContDiff ComplexConjugate ENat
noncomputable section
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure (Coord V)} [μ.IsAddHaarMeasure] {ν : Measure V} [ν.IsAddHaarMeasure]
  {T ρ r : ℝ} {F : Space V → ℝ × V → ℂ}
  {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
  {H : Site V → ℂ → ℂ}

/-- Only the cell construction depends on later choices of scales. -/
def CellProblem (μ : Measure (Coord V)) [μ.IsAddHaarMeasure]
    (ν : Measure V) [ν.IsAddHaarMeasure] (ht : 0 < T)
    (r : ℝ) (P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ) : Prop :=
  ∃ (n : ℕ) (c d M K₁ : ℝ),
    0 < c ∧ c ≤ 1/20000000 ∧ 0 ≤ d ∧ 1 ≤ M ∧ 8*T ≤ M ∧
    ∀ B D q σ₀ : ℝ, 0 < B → 1 ≤ D → 0 < q → q ≤ 1/100 → 0 < σ₀ →
    let δ := q*c^2/D
    Parameters c q (8*T) δ d B (graphShift (Fin n) (upperCost (Fin n) M)) →
    ∃ (a K C₁ K₂ : ℝ) (e : Fin n → V),
    0 < a ∧ a ≤ 1/100 ∧ 2*a < (r/4)^2 ∧
    Cells μ ν e (uncut ht P) a c q δ d K C₁ K₁ K₂ T 2 M σ₀


theorem SlopeData.available (g : SlopeData T ρ r F P H)
    (ivp : SmoothIVP (Site V))
    (hs : ∀ᶠ z in 𝓝 (0 : ℝ × V), ∀ᶠ x in 𝓝 (0 : Space V),
      ContDiffAt ℝ ∞ (fun y => (F y z).re) x)
    (hre : ∀ x : Space V, ∀ z, conj (F x z) = F x z)
    (hz : ∀ x ∈ ball (0 : Space V) r, x.1 < 0 → ∀ᶠ z in 𝓝 0, F x z = 0)
    {j : ℕ} {spray : Fin j → Monomial (Site V)}
    (speed : ∀ z : ℝ, ∀ᶠ x : Site V × ℝ in 𝓝 (0,z), (field spray x).1.1.1 = 1)
    (pde : RealPDE spray (ball 0 r) (tail F))
    (cells : CellProblem μ ν g.positive r P) : Available μ ν F := by
  have ht := g.positive
  have hr := g.patch
  have hsmall : T/4 < T := by linarith
  obtain ⟨U,hu,hk,huv,hu0⟩ := g.localize hsmall
  have hzero (x : Site V) (hx : x.1.1 < 0) : U x = 0 := by
    by_cases hb : x ∈ ball 0 r
    · have h₁ : x.1 ∈ ball 0 r := by
        simp only [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hb ⊢
        exact hb.1
      exact hu0 x (.inr (boundary_zero ht 2 x.2 (g.power hb) (hz x.1 h₁ hx)))
    exact hu0 x (.inl hb)
  have h₂ : ∀ x ∈ ball 0 r, ∀ z : ℂ, T/4 < ‖z‖ →
      ContDiffAt ℝ 2 (Function.uncurry H) (x,z) :=
    fun x hx z h => (g.smooth x hx z h).of_le
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have he := exterior_of_joint isOpen_ball hsmall h₂ g.holo
  have hp := RealSpray.of_transport isOpen_ball h₂ g.holo g.agree pde
  obtain ⟨n,c,d,M,K₁,hc,hc',hd,hM,htM,prepare⟩ := cells
  refine ⟨hs,n,c,d,M,K₁,T,ht,hc,hc',hd,hM,htM,?_⟩
  intro B D q σ₀ hB hD hq hq' hσ δ par
  obtain ⟨a,K,C₁,K₂,e,ha,ha',hsm,hcell⟩ := prepare B D q σ₀ hB hD hq hq' hσ par
  let O := region V a c
  have hc₂ : c ≤ 1/100 := by linarith
  have hr' : 0 < r/4 := by positivity
  have hin : O ⊆ ball (0 : Site V) (r/4) := region_small ha ha' hc hc₂ hr' hsm
  have sub : O ⊆ ball (0 : Site V) r :=
    hin.trans (ball_subset_ball (by linarith))
  let L : Site V ≃L[ℝ] Site V := (dilation ha).toContinuousLinearEquiv
  have hop : IsOpen O := L.isOpenMap _ isOpen_ball
  have h0 : (0 : Site V) ∈ O := ⟨0,mem_ball_self (by positivity),dilate_zero a⟩
  have heq : ∀ x ∈ O, ∀ θ, U x θ = H x (point T θ) := by
    intro x hx θ
    rw [huv (hin hx)]
    exact g.values (sub hx) hsmall θ
  obtain ⟨W,hw,eqn⟩ := from_real_spray ht hop hu heq
    (fun x hx => he x (sub hx)) (spray := spray) (fun x hx => hp x (sub hx))
  exact ⟨a,K,C₁,K₂,e,P,U,W,j,spray,ha,ha',
    ⟨hu,hk,fun w _ => Eventually.of_forall (hre w.1),fun _ hx => g.power (sub hx),
      fun _ hx => g.radius (sub hx) hsmall.le,fun _ hx => huv (hin hx)⟩,
    hzero,hcell.localize ha' hc₂ hr' hsm huv,g.sum,hw,eqn,
    fun z _ => boxes_of_smooth_ode spray hop h0 ivp z (speed z)⟩

end
end OnePatch.Physical.Geometry.Contour
