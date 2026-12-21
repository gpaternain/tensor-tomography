import ABDefs
import ABComplexify

/-! A fixed analytic angular function has a joint extension in any base.
The norm in an orthonormal frame is analytic away from the zero vector. -/

namespace OnePatch.Physical.Geometry.Contour
open Filter Topology
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

theorem Mixed.of_analytic {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {p : X × (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (h : AnalyticAt ℝ f p.2) :
    Mixed (fun z => f z.2) p := by
  have ha : AnalyticAt ℝ (fun x => f (x + p.2)) 0 := by
    have hh : AnalyticAt ℝ f (0 + p.2) := by simpa
    exact hh.comp (f := fun x => x + p.2) (analyticAt_id.fun_add analyticAt_const)
  obtain ⟨F,hF,he⟩ := real_analytic_complex_germ ha
  let a := realAngles p.2
  refine ⟨fun z => F (z.2 - a), ?_, ?_⟩
  · have ht : Tendsto (fun z : X × (Fin n → ℂ) => z.2 - a) (𝓝 (p.1,a)) (𝓝 0) := by
      simpa using ((continuous_snd.sub (continuous_const (y := a))).tendsto (p.1,a))
    filter_upwards [ht.eventually hF.eventually_analyticAt] with z hz
    exact ⟨(hz.restrictScalars (𝕜 := ℝ)).contDiffAt.comp (f := fun t : X × (Fin n → ℂ) => t.2 - a) z (contDiffAt_snd.sub contDiffAt_const),
      hz.differentiableAt.comp (f := fun t => t - a) z.2 (differentiableAt_id.sub_const a)⟩
  · have ht : Tendsto (fun z : X × (Fin n → ℝ) => z.2 - p.2) (𝓝 p) (𝓝 0) := by
      simpa using ((continuous_snd.sub (continuous_const (y := p.2))).tendsto p)
    filter_upwards [ht.eventually he] with z hz
    have hr : realAngles z.2 - a = (fun i => ((z.2 - p.2) i : ℂ)) := by
      ext i
      simp [realAngles,a]
    rw [hr,hz,sub_add_cancel]

theorem analytic_norm_nonzero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : E} (hp : p ≠ 0) : AnalyticAt ℝ (fun z : E => ‖z‖) p :=
  (contDiffAt_id.norm ℝ hp).analyticAt

#print axioms Mixed.of_analytic
#print axioms analytic_norm_nonzero

end
end OnePatch.Physical.Geometry.Contour
