import SChord
import SModel
import SCRegular

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Midpoint OnePatch.Angular.Calculus.Realization
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6500

namespace SprayPatch

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {c : VelocityChart E V} {w : E × V → ℝ} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s}

/-- No normality or analytic extension of the chosen chart is required here. -/
theorem model_at_mark [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]
    (dim : Module.finrank ℝ Z = 1) (ivp : SmoothIVP (Plane × Plane))
    (T : FrameTransport c w) (h : ContactChart.Adapted c p s T.g.σ C)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hΓ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.Γ x)
    (hi : (T.g.σ p.1).IsInvertible)
    (hw : ∀ᶠ z : E × E in 𝓝 (p.1,(c.θ p.2).val),
      ContDiffAt ℝ ∞ (fun z : E × E => ‖z.2‖ * w (z.1,c.radial z.2)) z)
    {γ₀ : ℝ → E × V} {a : ℝ} (hp : γ₀ a = p)
    (vel : ∀ᶠ t in 𝓝 a, HasDerivAt γ₀ (T.X (γ₀ t)) t)
    (his : ∀ᶠ t in 𝓝 a, t ≠ a → Regular c.fields w (γ₀ t)) :
    SprayModel (C.difference w 0) := by
  obtain ⟨hs,ha,f,hf⟩ := T.projective_equation h hσ hΓ hi hw
  have ht : Tendsto γ₀ (𝓝 a) (𝓝 p) := by
    rw [← hp]
    exact vel.self_of_nhds.continuousAt
  have reg : ∀ᶠ t in 𝓝 a, t ≠ a → normalize (T.forward C.χ (γ₀ t)) ∈
      interior {z | affine (C.difference w 0) z} := by
    filter_upwards [ht.eventually (T.projective_regular h hσ hi),his] with t h1 h2 hn
    exact h1 (h2 hn)
  obtain ⟨γ,hγ,ode,ends⟩ := frame_path T h hσ hp vel reg
  exact model_germ (f := f) dim ivp ha hs hf hγ ode ends

end SprayPatch

end
end OnePatch.Physical.Geometry.Contour
