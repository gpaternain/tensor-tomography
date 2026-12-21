import KDerivative
import KSmooth
import KTailBase
import RChartAcceleration

/-! Extend and symmetrize the coordinate acceleration while preserving
the transport equation on a smaller neighborhood. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open SprayPatchND SprayPatch
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6500

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {c : VelocityChart E V} {u : E × V → ℝ} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s} [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]
    {k : ℕ} {f : E → E [×(k+1)]→L[ℝ] ℝ}

theorem FrameTransport.tensor_normal_equation (T : FrameTransport c 0)
    (h : ContactChart.Adapted c p s T.g.σ C) (hn : T.NormalAt C.χ p.1)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hΓ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.Γ x)
    (hi : (T.g.σ p.1).IsInvertible)
    (hw : ∀ᶠ z : E × E in 𝓝 (p.1,(c.θ p.2).val),
      ContDiffAt ℝ ∞ (fun z : E × E => ‖z.2‖^k * u (z.1,c.radial z.2)) z)
    (hu : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z ∧
      fderiv ℝ u z (T.X z) = f z.1 (fun _ => (c.θ z.2).val)) :
    ∃ (A : Acceleration Z) (r : ℝ), 0 < r ∧ ContDiff ℝ ∞ A ∧ (∀ v w, (A 0 v w).2 = 0) ∧
      TensorMarkedEquation k r (C.weighted k u) A (T.chartTensor C f) := by
  have hs := T.weighted_smooth k h hσ hi hw
  have ha := T.acceleration_germ h hσ hΓ hi
  obtain ⟨B,hB,he⟩ := smooth_germ ha
  have hz : ∀ v, (B 0 v v).2 = 0 := by
    intro v
    rw [← he.self_of_nhds,comp_apply,show C.base 0 = p.1 from
      by rw [← h.center]; exact C.inverse.self_of_nhds.1]
    exact T.normal_coordinates hn v
  have hp : ∀ᶠ z in 𝓝 0, tensorPDE (k+1) (NormalTail.symm B)
      (C.weighted k u) (T.chartTensor C f) z := by
    filter_upwards [T.degree_equation h hσ hi hu hs,
      (continuousAt_fst (p := (0 : Space Z × (ℝ × Z)))).tendsto.eventually he] with z hq hx
    simp only [tensorPDE,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
      Complex.ofReal_mul,Complex.ofReal_natCast,SprayPatch.field,SprayPatch.turn,SprayPatch.speed,
      NormalTail.symm_diag,← hx]
    exact hq
  obtain ⟨r,hr,hm⟩ := TensorMarkedEquation.of_germ hs hp
  exact ⟨_,r,hr,NormalTail.symm_smooth hB,NormalTail.symm_zero hz,hm⟩

end
end OnePatch.Physical.Geometry.Contour
