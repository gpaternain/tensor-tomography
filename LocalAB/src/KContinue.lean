import KTrace
import KReconstruct
import KTransport
import SISolve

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
def DegreeCellProblem (k : ℕ) (μ : Measure (Coord V)) [μ.IsAddHaarMeasure]
    (ν : Measure V) [ν.IsAddHaarMeasure] (ht : 0 < T)
    (r : ℝ) (P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ) : Prop :=
  ∃ (n : ℕ) (c d M K₁ : ℝ),
    0 < c ∧ c ≤ 1/20000000 ∧ 0 ≤ d ∧ 1 ≤ M ∧ 8*T ≤ M ∧
    ∀ B D q σ₀ : ℝ, 0 < B → 1 ≤ D → 0 < q → q ≤ 1/100 → 0 < σ₀ →
    let δ := q*c^2/D
    Parameters c q (8*T) δ d B (graphShift (Fin n) (upperCost (Fin n) M)) →
    ∃ (a K C₁ K₂ : ℝ) (e : Fin n → V),
    0 < a ∧ a ≤ 1/100 ∧ 2*a < (r/4)^2 ∧
    Cells μ ν e (degreeUncut k ht P) a c q δ d K C₁ K₁ K₂ T ((k+1 : ℕ) : ℝ) M σ₀


/-- A degree-k primitive is recovered from one-sided vanishing once the
real transport equation, exterior extension, and localized cells are given. -/
theorem DegreeSlopeData.expansion (k : ℕ) (g : DegreeSlopeData k T ρ r F P H)
    (m : Measure (Site V)) [m.IsAddHaarMeasure]
    (hre : ∀ x : Space V, ∀ z, conj (F x z) = F x z)
    (hz : ∀ x ∈ ball (0 : Space V) r, x.1 < 0 → ∀ᶠ z in 𝓝 0, F x z = 0)
    {j : ℕ} {spray : Fin j → Monomial (Site V)}
    (speed : ∀ z : ℝ, ∀ᶠ x : Site V × ℝ in 𝓝 (0,z), (field spray x).1.1.1 = 1)
    (pde : RealPDE spray (ball 0 r) (degreeTail k F))
    (cells : DegreeCellProblem k μ ν g.positive r P) :
    ∀ᶠ x in 𝓝 ((0 : Space V),(0 : ℝ × V)), ∀ (y : ℝ) (z : ℝ × V),
      y ≠ 0 → y⁻¹ • z = x.2 →
      Laurent.extend (k+1) (F x.1) y z =
        ∑ n ∈ Finset.range (k+1), y^(k-n) • Laurent.term (P x.1) n z := by
  have ht := g.positive
  have hr := g.patch
  have hsmall : T/4 < T := by linarith
  obtain ⟨U,hu,hk,huv,hu0⟩ := g.localize hsmall
  have hzero (x : Site V) (hx : x.1.1 < 0) : U x = 0 := by
    by_cases hb : x ∈ ball 0 r
    · have h₁ : x.1 ∈ ball 0 r := by
        simp only [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hb ⊢
        exact hb.1
      exact hu0 x (.inr (boundary_zero ht (k+1) x.2 (g.power hb) (hz x.1 h₁ hx)))
    exact hu0 x (.inl hb)
  have h₂ : ∀ x ∈ ball 0 r, ∀ z : ℂ, T/4 < ‖z‖ →
      ContDiffAt ℝ 2 (Function.uncurry H) (x,z) :=
    fun x hx z h => (g.smooth x hx z h).of_le
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have he := exterior_of_joint isOpen_ball hsmall h₂ g.holo
  have hp := RealSpray.of_transport isOpen_ball h₂ g.holo g.agree pde
  obtain ⟨n,c,d,M,K₁,hc,hc',hd,hM,htM,prepare⟩ := cells
  obtain ⟨B,hB,D,hD,q,hq,hq',par,σ₀,hσ,thm⟩ :=
    local_polynomial μ ν (Fin n) (k+1) K₁ hc hc' ht hd hM htM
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
  have trace : Trace ht (k+1) O F P U :=
    ⟨hu,hk,fun w _ => Eventually.of_forall (hre w.1),fun _ hx => g.power (sub hx),
      fun _ hx => g.radius (sub hx) hsmall.le,fun _ hx => huv (hin hx)⟩
  letI : CompleteSpace (Site V) := FiniteDimensional.complete ℝ _
  exact thm m spray ha ha' trace hzero (hcell.localize ha' hc₂ hr' hsm huv) g.sum hw eqn
    (fun z _ => boxes_of_smooth_ode spray hop h0 (smooth_ivp _) z (speed z))

end

open OnePatch.Boundary OnePatch.Geometry
noncomputable section
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {c : VelocityChart E V} {p : E × V} {s : E → ℝ}
    {σ : E → E →L[ℝ] E} {C : ContactChart Z c.ev p s}
    {w : E × V → ℝ} {A : Set V}

theorem ContactChart.weighted_negative (C : ContactChart Z c.ev p s) (k : ℕ)
    (ha : IsOpen A) (hp : p.2 ∈ A)
    (hz : ∀ᶠ x in 𝓝 p.1, s x < 0 → ∀ v ∈ A, w (x,v) = 0) :
    ∀ᶠ y in 𝓝 (0 : Space Z), y.1 < 0 → ∀ᶠ z in 𝓝 0, C.weighted k w y z = 0 := by
  obtain ⟨B,hB,D,hD,h⟩ := mem_nhds_prod_iff.mp
    (show C.dir ⁻¹' A ∈ 𝓝 ((0 : Space Z),(0 : ℝ × Z)) from C.backDir (ha.mem_nhds hp))
  filter_upwards [C.back.eventually hz,C.level,hB] with y hy he hb
  intro hs
  filter_upwards [hD] with z hd
  have e := hy (he.trans_lt hs) _ (show C.dir (y,z) ∈ A from h ⟨hb,hd⟩)
  simp [weighted,e]

variable [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
  {μ : Measure (Coord Z)} [μ.IsAddHaarMeasure] {ν : Measure Z} [ν.IsAddHaarMeasure]

/-- For arbitrarily small patches, require a holomorphic extension,
the real differential equation, and the local cell estimates. -/
def DegreePrepared (l : ℕ) (μ : Measure (Coord Z)) [μ.IsAddHaarMeasure]
    (ν : Measure Z) [ν.IsAddHaarMeasure] (F : Space Z → ℝ × Z → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∃ (T ρ r : ℝ) (P : Space Z → FormalMultilinearSeries ℝ (ℝ × Z) ℂ)
    (k : ℕ) (L : (ℝ × Z) →L[ℝ] (Fin k → ℂ))
    (W : Space Z × (Fin k → ℂ) → ℂ)
    (j : ℕ) (spray : Fin j → Monomial (Site Z)),
    r ≤ ε ∧ ∃ g : Extension T ρ r F P L W,
      (∀ z : ℝ, ∀ᶠ x : Site Z × ℝ in 𝓝 (0,z), (field spray x).1.1.1 = 1) ∧
      RealPDE spray (ball 0 r) (degreeTail l F) ∧ DegreeCellProblem l μ ν g.positive r P

/-- Continue a rank-k tensor germ through contact with a hypersurface.
The tensor on the negative side can be any fixed representative. -/
theorem ContactChart.Adapted.regular_of_prepared [FiniteDimensional ℝ E]
    (h : ContactChart.Adapted c p s σ C) (k : ℕ) (m : Measure (Site Z)) [m.IsAddHaarMeasure]
    (hs : ∀ᶠ v in 𝓝 p.2, ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ (fun y => w (y,v)) x)
    (a : E → E [×k]→L[ℝ] ℝ) (ha : IsOpen A) (hp : p.2 ∈ A)
    (hz : ∀ᶠ x in 𝓝 p.1, s x < 0 → ∀ v ∈ A, (w - c.tensorTrace a) (x,v) = 0)
    (analysis : DegreePrepared k μ ν (C.weighted k (w - c.tensorTrace a))) :
    Regular (c.tensorFields k) w p := by
  obtain ⟨ε,hε,sub⟩ := Metric.eventually_nhds_iff.mp (C.weighted_negative k ha hp hz)
  obtain ⟨T,ρ,r,P,n,L,G,j,spray,hr,g,speed,pde,cell⟩ := analysis ε hε
  exact h.regular_of_difference_expansion k hs a (P := P)
    ((g.degreeExterior k).expansion k m (fun x z => by simp [ContactChart.weighted])
      (fun _ hx => sub ((mem_ball.mp hx).trans_le hr)) speed pde cell)

end
end OnePatch.Physical.Geometry.Contour
