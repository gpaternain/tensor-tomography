import KProjective
import KDerivative
import KSmooth
import KAngular
import JInitial

/-! Angular analyticity at a punctured regular trajectory. The rank is
k+1, and the primitive has degree k on the punctured segment. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open SprayPatchND
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6500

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {c : VelocityChart E V} {u : E × V → ℝ} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s} [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]
    {k : ℕ} {f : E → E [×(k+1)]→L[ℝ] ℝ}

/-- A jointly smooth extension to a common complex slope ball in
every adapted chart. Only germs near the marked point are used. -/
theorem FrameTransport.tensor_joint_at_mark (T : FrameTransport c 0)
    (h : ContactChart.Adapted c p s T.g.σ C)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hΓ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.Γ x)
    (hi : (T.g.σ p.1).IsInvertible)
    (hw : ∀ᶠ z : E × E in 𝓝 (p.1,(c.θ p.2).val),
      ContDiffAt ℝ ∞ (fun z : E × E => ‖z.2‖^k * u (z.1,c.radial z.2)) z)
    (hu : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z ∧
      fderiv ℝ u z (T.X z) = f z.1 (fun _ => (c.θ z.2).val))
    {γ₀ : ℝ → E × V} {a : ℝ} (hp : γ₀ a = p)
    (vel : ∀ᶠ t in 𝓝 a, HasDerivAt γ₀ (T.X (γ₀ t)) t)
    (his : ∀ᶠ t in 𝓝 a, t ≠ a → Regular (c.tensorFields k) u (γ₀ t)) :
    JointChart (C.weighted k u) := by
  have hs := T.weighted_smooth k h hσ hi hw
  have ha := T.acceleration_germ h hσ hΓ hi
  have hf : ∀ᶠ z in 𝓝 0, tensorPDE (k+1) (T.coordinateAcceleration C.χ ∘ C.base)
      (C.weighted k u) (T.chartTensor C f) z := by
    filter_upwards [T.degree_equation h hσ hi hu hs] with z hz
    simpa only [tensorPDE,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
      Complex.ofReal_mul,Complex.ofReal_natCast] using hz
  have ht : Tendsto γ₀ (𝓝 a) (𝓝 p) := by
    rw [← hp]
    exact vel.self_of_nhds.continuousAt
  have reg : ∀ᶠ t in 𝓝 a, t ≠ a → SprayPatch.normalize (T.forward C.χ (γ₀ t)) ∈
      interior {z | tensorEnd (k+1) (C.weighted k u) z} := by
    filter_upwards [ht.eventually (T.projective_regular_tensor h hσ hi k u),his] with t h1 h2 hn
    exact h1 (h2 hn)
  obtain ⟨γ,hγ,ode,ends⟩ := SprayPatch.frame_path T h hσ hp vel reg
  exact tensor_joint ha hs hf hγ ode ends

/-- The common angular neighborhood is obtained without specifying
a support hypersurface or a normal chart in the hypotheses. -/
theorem FrameTransport.tensor_angular_at_mark (T : FrameTransport c 0)
    (dim : 2 ≤ Module.finrank ℝ E)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hΓ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.Γ x)
    (hi : (T.g.σ p.1).IsInvertible)
    (hw : ∀ᶠ z : E × E in 𝓝 (p.1,(c.θ p.2).val),
      ContDiffAt ℝ ∞ (fun z : E × E => ‖z.2‖^k * u (z.1,c.radial z.2)) z)
    (hu : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z ∧
      fderiv ℝ u z (T.X z) = f z.1 (fun _ => (c.θ z.2).val))
    {γ₀ : ℝ → E × V} {a : ℝ} (hp : γ₀ a = p)
    (vel : ∀ᶠ t in 𝓝 a, HasDerivAt γ₀ (T.X (γ₀ t)) t)
    (his : ∀ᶠ t in 𝓝 a, t ≠ a → Regular (c.tensorFields k) u (γ₀ t)) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ x in 𝓝 p.1,
      AnalyticOnNhd ℝ (fun v => u (x,v)) (ball p.2 b) := by
  let Y := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2))
  have hd : Module.finrank ℝ E = 2 + Module.finrank ℝ Y := by
    have ha : Module.finrank ℝ Y = Module.finrank ℝ E - 2 := by simp [Y]
    omega
  obtain ⟨b,D,ad,_⟩ := T.initial_normal p hσ hi hd
  exact ad.tensor_angular (T.tensor_joint_at_mark ad hσ hΓ hi hw hu hp vel his).extension

end
end OnePatch.Physical.Geometry.Contour
