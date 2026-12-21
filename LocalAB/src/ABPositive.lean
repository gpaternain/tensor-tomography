import ABBackward
import ContinuationFromExtension

/-! Local tensor tomography results. The equation is a germ at p.
Only Theorem A requires a trajectory. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6500

open MeasureTheory Boxes
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ}
    {c : VelocityChart E (Fin n → ℝ)} {u : E × (Fin n → ℝ) → ℝ}
    {p : E × (Fin n → ℝ)} {s : E → ℝ}
    {k : ℕ} {f : E → E [×(k+1)]→L[ℝ] ℝ}

/-- Theorem A for a source of rank k+1. -/
theorem FrameTransport.theoremA (T : FrameTransport c 0)
    (dim : 2 ≤ Module.finrank ℝ E)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hΓ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.Γ x)
    (hi : (T.g.σ p.1).IsInvertible)
    (hc : AnalyticAt ℝ c.radial (c.θ p.2).val)
    (hu : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z ∧
      fderiv ℝ u z (T.X z) = f z.1 (fun _ => (c.θ z.2).val))
    (hw : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ u z)
    {γ₀ : ℝ → E × (Fin n → ℝ)} {a : ℝ} (hp : γ₀ a = p)
    (vel : ∀ᶠ t in 𝓝 a, HasDerivAt γ₀ (T.X (γ₀ t)) t)
    (his : ∀ᶠ t in 𝓝 a, t ≠ a → Regular (c.tensorFields k) u (γ₀ t)) :
    ∃ r, AngularBall u p r := by
  let Z := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2))
  have hZ : Module.finrank ℝ E = 2 + Module.finrank ℝ Z := by
    have e : Module.finrank ℝ Z = Module.finrank ℝ E - 2 := by simp [Z]
    omega
  obtain ⟨s,C,h,_⟩ := T.initial_normal p hσ hi hZ
  have hj := T.tensor_joint_at_mark h hσ hΓ hi (VelocityChart.radial_smooth k hc hw)
    hu hp vel his
  exact (h.angular_germ hσ hj).ball

/-- Theorem B for a source of rank k+1, without any orbit hypothesis.
Interpolation uses the entire connected patch before the radius is reduced. -/
theorem FrameTransport.theoremB (T : FrameTransport c 0)
    (dim : 2 ≤ Module.finrank ℝ E)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hΓ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.Γ x)
    (hi : (T.g.σ p.1).IsInvertible)
    (hc : AnalyticAt ℝ c.radial (c.θ p.2).val)
    (hu : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z ∧
      fderiv ℝ u z (T.X z) = f z.1 (fun _ => (c.θ z.2).val))
    {r : ℝ} (he : AngularBall u p r)
    (side : ∀ᶠ x in 𝓝 p.1, s x < 0 → ∃ v ∈ ball p.2 r, Regular (c.tensorFields k) u (x,v))
    (hs : ∀ᶠ y in 𝓝 p.1, ContDiffAt ℝ ∞ s y)
    (hs0 : s p.1 = 0) (hsd : fderiv ℝ s p.1 ≠ 0)
    (ht : fderiv ℝ s p.1 (T.X p).1 = 0) :
    Regular (c.tensorFields k) u p := by
  let Z := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2))
  have hZ : Module.finrank ℝ E = 2 + Module.finrank ℝ Z := by
    have e : Module.finrank ℝ Z = Module.finrank ℝ E - 2 := by simp [Z]
    omega
  refine T.tensor_contact_of_extension (Z := Z) (p := p) (s := s) (u := u) (f := f)
    (Module.finBasis ℝ (Coord Z)).addHaar volume (Module.finBasis ℝ (Site Z)).addHaar hZ
    hσ hΓ hi (VelocityChart.radial_smooth k hc he.mixed.smooth) hu
    (convex_ball p.2 r).isPreconnected isOpen_ball (mem_ball_self he.1)
    he.smooth he.analytic side hs hs0 hsd ?_ ht
  intro C h _ b hb
  exact T.weighted_extension h hσ hi hc
    (he.mixed.sub (Mixed.tensor_trace (c := c) hb)) k

#print axioms FrameTransport.theoremA
#print axioms FrameTransport.theoremB

end
end OnePatch.Physical.Geometry.Contour

