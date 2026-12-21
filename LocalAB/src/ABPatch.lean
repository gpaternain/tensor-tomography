import ABLocal

/-! Allow an arbitrary connected open real patch. Full joint extension
is needed only at the marked point. Elsewhere we use real analyticity
in the direction variable alone. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6500

variable {X Y D : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup D] [NormedSpace ℝ D]
    {n m : ℕ} {p : X × (Fin n → ℝ)} {u v : X × (Fin n → ℝ) → ℝ}

/-- A common holomorphic extension on any open complex domain, with
real trace P, implies both hypotheses used by the patch theorem. -/
theorem extension_on_patch {P : Set (Fin n → ℝ)} {D : Set (Fin n → ℂ)}
    (hP : IsOpen P) (hp : p.2 ∈ P) (hD : IsOpen D)
    (hPD : ∀ v ∈ P, realAngles v ∈ D)
    {W : X × (Fin n → ℂ) → ℂ}
    (h : ∀ᶠ x in 𝓝 p.1, (∀ z ∈ D, ContDiffAt ℝ ∞ W (x,z) ∧
      DifferentiableAt ℂ (fun y => W (x,y)) z) ∧
      ∀ v ∈ P, W (x,realAngles v) = (u (x,v) : ℂ)) :
    Mixed u p ∧ ∀ᶠ x in 𝓝 p.1, AnalyticOnNhd ℝ (fun v => u (x,v)) P := by
  have hm : ∀ᶠ x in 𝓝 p.1, ∀ v ∈ P, Mixed u (x,v) := by
    filter_upwards [h.eventually_nhds] with x hx
    intro v hv
    refine ⟨W,?_,?_⟩
    · filter_upwards [continuousAt_fst.tendsto.eventually hx,
        continuousAt_snd.tendsto.eventually (hD.eventually_mem (hPD v hv))] with z hz hz'
      exact hz.1 _ hz'
    · filter_upwards [continuousAt_fst.tendsto.eventually hx,
        continuousAt_snd.tendsto.eventually (hP.eventually_mem hv)] with z hz hz'
      exact hz.2 _ hz'
  exact ⟨hm.self_of_nhds _ hp, hm.mono fun _ hx v hv => (hx v hv).analyticAt⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ}
    {c : VelocityChart E (Fin n → ℝ)} {u : E × (Fin n → ℝ) → ℝ}
    {p : E × (Fin n → ℝ)} {s : E → ℝ}
    {k : ℕ} {f : E → E [×(k+1)]→L[ℝ] ℝ}

namespace LocalAtlas
variable [Fact (Module.finrank ℝ E = Module.finrank ℝ E - 1 + 1)]
    {A : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {a : Vel E}
    {z₀ : E × Coordinates E} {w : E × Coordinates E → ℝ}

theorem theoremB_patch (dim : 2 ≤ Module.finrank ℝ E)
    (ho : IsOpen U) (hA : SmoothMetric A U) (hp : z₀.1 ∈ U)
    (hu : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ w z ∧
      fderiv ℝ w z (field A U a z) = diag (f z.1) (field A U a z).1)
    {P : Set (Coordinates E)} (hP : IsOpen P) (hcon : IsPreconnected P) (hv : z₀.2 ∈ P)
    (he : Mixed w z₀)
    (ha : ∀ᶠ x in 𝓝 z₀.1, AnalyticOnNhd ℝ (fun t => w (x,t)) P)
    (side : ∀ᶠ x in 𝓝 z₀.1, s x < 0 → ∃ v ∈ P, ∃ b : E [×k]→L[ℝ] ℝ,
      ∀ᶠ t in 𝓝 v, w (x,t) = diag b (field A U a (x,t)).1)
    (hs : ∀ᶠ y in 𝓝 z₀.1, ContDiffAt ℝ ∞ s y)
    (hs0 : s z₀.1 = 0) (hsd : fderiv ℝ s z₀.1 ≠ 0)
    (ht : fderiv ℝ s z₀.1 (field A U a z₀).1 = 0) :
    TensorGerm A U a k w z₀ := by
  obtain ⟨r,hr⟩ := he.ball
  refine theoremB_fibre dim ho hA hp hu hr ?_ hs hs0 hsd ht
  filter_upwards [ha,side] with x hx hh
  intro hn
  obtain ⟨v,hv',b,hb⟩ := hh hn
  refine ⟨z₀.2,mem_ball_self hr.1,b,?_⟩
  let d := b.compContinuousLinearMap (fun _ => metricFrame A U x)
  have ht' : AnalyticOnNhd ℝ (fun t => diag b (field A U a (x,t)).1) P := by
    simp only [field_base]
    exact (chart a).tensor_analytic d
  filter_upwards [hP.eventually_mem hv] with t h
  exact hx.eqOn_of_preconnected_of_eventuallyEq ht' hcon hv' hb h

theorem theoremB_scalar_patch (dim : 2 ≤ Module.finrank ℝ E)
    (ho : IsOpen U) (hA : SmoothMetric A U) (hp : z₀.1 ∈ U)
    {g : E → ℝ}
    (hu : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ w z ∧ fderiv ℝ w z (field A U a z) = g z.1)
    {P : Set (Coordinates E)} (hP : IsOpen P) (hcon : IsPreconnected P) (hv : z₀.2 ∈ P)
    (he : Mixed w z₀)
    (ha : ∀ᶠ x in 𝓝 z₀.1, AnalyticOnNhd ℝ (fun t => w (x,t)) P)
    (side : ∀ᶠ x in 𝓝 z₀.1, s x < 0 → ∃ v ∈ P, ∀ᶠ t in 𝓝 v, w (x,t) = 0)
    (hs : ∀ᶠ y in 𝓝 z₀.1, ContDiffAt ℝ ∞ s y)
    (hs0 : s z₀.1 = 0) (hsd : fderiv ℝ s z₀.1 ≠ 0)
    (ht : fderiv ℝ s z₀.1 (field A U a z₀).1 = 0) :
    ∀ᶠ z in 𝓝 z₀, w z = 0 := by
  obtain ⟨r,hr⟩ := he.ball
  refine theoremB_scalar_fibre dim ho hA hp hu hr ?_ hs hs0 hsd ht
  filter_upwards [ha,side] with x hx hh
  intro hn
  obtain ⟨v,hv',hb⟩ := hh hn
  refine ⟨z₀.2,mem_ball_self hr.1,?_⟩
  filter_upwards [hP.eventually_mem hv] with t h
  exact hx.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := (0 : ℝ))) hcon hv' hb h

#print axioms theoremB_patch
#print axioms theoremB_scalar_patch
end LocalAtlas

end
end OnePatch.Physical.Geometry.Contour

