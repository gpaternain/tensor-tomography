import ScalarGerms

/-! Scalar transport seen as degree two, then degree one after squaring.
All assertions here concern neighbourhoods in a velocity chart. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {c : VelocityChart E V} {u : E × V → ℝ} {p : E × V} {f : E → ℝ}

/-- On the unit sphere, `f g` has trace `f`. -/
theorem FrameTransport.scalar_as_two (T : FrameTransport c 0)
    (hu : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z ∧ fderiv ℝ u z (T.X z) = f z.1) :
    ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z ∧
      fderiv ℝ u z (T.X z) = pureTrace f z.1 (fun _ => (c.θ z.2).val) := by
  filter_upwards [hu] with z hz
  refine ⟨hz.1,hz.2.trans ?_⟩
  change f z.1 = diag (pureTrace f z.1) (c.θ z.2).val
  rw [pureTrace_diag,(c.θ z.2).property,one_pow,mul_one]

/-- If `u` has a local linear representation `a`, then the source
of the transport equation for its square is the one-form `2 f a`. -/
theorem FrameTransport.scalar_square_as_one (T : FrameTransport c 0)
    (hu : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z ∧ fderiv ℝ u z (T.X z) = f z.1)
    (h : Regular (c.tensorFields 1) u p) :
    ∃ b : E → E [×1]→L[ℝ] ℝ, ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ (fun y => u y ^ 2) z ∧
      fderiv ℝ (fun y => u y ^ 2) z (T.X z) = b z.1 (fun _ => (c.θ z.2).val) := by
  obtain ⟨_,⟨a,_,rfl⟩,ha⟩ := h
  refine ⟨fun x => (2 * f x) • a x,?_⟩
  filter_upwards [hu,ha] with z hz he
  refine ⟨hz.1.pow 2,?_⟩
  change fderiv ℝ (fun y => u y ^ 2) z (T.X z) = (2 * f z.1) * a z.1 (fun _ => (c.θ z.2).val)
  change u z = a z.1 (fun _ => (c.θ z.2).val) at he
  simp only [sq,fderiv_mul hz.1 hz.1,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,hz.2,he]
  ring

/-- The zero germ is regular for every positive rank. -/
theorem VelocityChart.regular_of_zero (c : VelocityChart E V) (k : ℕ)
    (h : ∀ᶠ z in 𝓝 p, u z = 0) :
    Regular (c.tensorFields k) u p := by
  exact ⟨0,⟨fun _ => 0,contDiff_const,rfl⟩,h⟩

end
end OnePatch.Physical.Geometry.Contour
