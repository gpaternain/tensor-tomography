import ConeMatrix
import ConeAcceleration
import ConeSource
import ConeCover
import IncomingResult

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric MeasureTheory Boxes OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]
    {c : VelocityChart E V} {w : E × V → ℝ} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s}
variable [MeasurableSpace Z] [BorelSpace Z]
    {μ : Measure (Coord Z)} [μ.IsAddHaarMeasure] {ν : Measure Z} [ν.IsAddHaarMeasure]

/-- The normalized transport law follows on the open cone. -/
theorem FrameTransport.marked (T : FrameTransport c w)
    (h : ContactChart.Adapted c p s T.g.σ C) (a : E → Form E)
    (ha : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ a x)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hΓ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.Γ x)
    (hi : (T.g.σ p.1).IsInvertible)
    (hc : ExtensionCells μ ν (C.difference w a)) :
    MarkedData μ ν (C.difference w a) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hm := T.matrix_invertible h
  obtain ⟨Γ,hg,hacc⟩ := T.cone_acceleration h hσ hΓ hm (T.inverse_smooth h hi)
  obtain ⟨B,hsrc⟩ := T.cone_source h a hσ hm
  let F := C.difference w a
  let U := {z | DifferentiableAt ℝ (coneLift F) (T.forward C.χ z) ∧
      fderiv ℝ (coneLift F) (T.forward C.χ z)
        ((T.forward C.χ z).2,diagonalAcceleration Γ (T.forward C.χ z).1 (T.forward C.χ z).2) =
      B (T.forward C.χ z).1 (T.forward C.χ z).2 (T.forward C.χ z).2}
  have hu : U ∈ 𝓝 p := by
    have e : T.forward C.χ p = (0,(0,1,0)) := by
      have r : T.forward C.χ p = (C.χ p.1,(C.v p).2.1,(C.v p).1,(C.v p).2.2) := by
        rw [h.frame]
        rfl
      rw [r,h.center,h.axis]
      rfl
    have ht : Tendsto (T.forward C.χ) (𝓝 p) (𝓝 (0,(0,1,0))) := by
      rw [← e]
      exact (T.forward_derivative (z := p) C.smooth.self_of_nhds
        hσ.self_of_nhds).1.continuousAt.tendsto
    change ∀ᶠ z in 𝓝 p, z ∈ U
    filter_upwards [hacc,hsrc,T.extension_motion h a ha hσ hc,
      ht.eventually hc.smooth_cone] with z h₁ h₂ h₃ hd
    refine ⟨hd.differentiableAt (by simp),?_⟩
    change fderiv ℝ (coneLift F) (T.forward C.χ z)
      ((T.forward C.χ z).2, Γ (C.χ z.1) (T.matrix C.χ z.1 (c.θ z.2).val)
        (T.matrix C.χ z.1 (c.θ z.2).val)) =
      B (C.χ z.1) (T.matrix C.χ z.1 (c.θ z.2).val) (T.matrix C.χ z.1 (c.θ z.2).val)
    rw [h₁,h₂]
    exact h₃
  refine ⟨hc,Γ,B,hg,?_⟩
  filter_upwards [T.cone_cover h hσ hm hu] with y hy
  obtain ⟨z,hz,t,ht,eq⟩ := hy
  dsimp only [U,Set.mem_setOf_eq] at hz
  rw [eq] at hz
  exact cone_scale ht.ne' hz.1 hz.2
end
end OnePatch.Physical.Geometry.Contour
