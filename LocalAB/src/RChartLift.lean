import RChartPrepared
import UniformTaylor

/-! In the normalized chart the smooth one-form correction is affine
in the real slope. Hence a common extension is needed only before the
correction, for any complex slope embedding with a real retraction. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric MeasureTheory OnePatch.Boundary OnePatch.RankTwo
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 210000

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {c : VelocityChart E V} {w : E × V → ℝ} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s}
    [FiniteDimensional ℝ E]

namespace FrameTransport

theorem affine_germ (T : FrameTransport c w)
    (h : ContactChart.Adapted c p s T.g.σ C) (a : E → Form E)
    (ha : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ a x)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hi : (T.g.σ p.1).IsInvertible) :
    ∃ L : Space Z → Velocity Z →L[ℝ] ℝ, (∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ L x) ∧
      ∀ᶠ y in 𝓝 ((0 : Space Z),(0 : ℝ × Z)), C.difference w a y.1 y.2 =
        C.difference w 0 y.1 y.2 - (L y.1 (1,y.2) : ℂ) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let M := ContactChart.frameMap C.χ T.g.σ
  have hM : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ M x := by
    filter_upwards [C.smooth,hσ] with x hx hσ'
    exact (contDiffAt_const (c := (ContactChart.reorder Z : Space Z →L[ℝ] Velocity Z))).clm_comp
      (T.smooth_matrix hx hσ')
  have h0 : (M p.1).IsInvertible := ContinuousLinearMap.isInvertible_equiv.comp (T.matrix_invertible h)
  obtain ⟨ht,hinv⟩ := ContactChart.inverse_near hM.self_of_nhds.continuousAt h0
  let L := fun x => (a (C.base x)).comp (M (C.base x)).inverse
  refine ⟨L,?_,?_⟩
  · filter_upwards [C.back.eventually ha,C.back.eventually hM,C.back.eventually hinv,
      T.inverse_smooth h hi] with x hx hm hi' hb
    exact (hx.comp x hb).clm_comp (((hi'.contDiffAt_map_inverse (n := ∞)).comp _ hm).comp x hb)
  have hq : Tendsto (ContactChart.liftSlope M C.base) (𝓝 0) (𝓝 (c.θ p.2).val) := by
    have he : (M p.1).inverse (1,0) = (c.θ p.2).val :=
      h0.inverse_apply_eq.mpr (h.axis.symm.trans (h.frame p))
    rw [← he]
    exact ContactChart.eval_tendsto (ht.tendsto.comp (C.back.comp continuousAt_fst.tendsto))
      (tendsto_const_nhds.prodMk_nhds continuousAt_snd.tendsto)
  filter_upwards [hq.eventually (c.radial_image p.2)] with y hy
  let u := ContactChart.liftSlope M C.base y
  have hr : ‖u‖ * c.ev (c.radial u) (a (C.base y.1)) = a (C.base y.1) u := by
    change ‖u‖ * a (C.base y.1) (c.θ (c.radial u)).val = _
    rw [hy.2,map_smul,smul_eq_mul,mul_inv_cancel_left₀ hy.1.ne']
  have hd : C.dir (y.1,y.2) = c.radial u := h.slope _
  have hf : C.scale (y.1,y.2) = ‖u‖ := h.factor _
  simp only [ContactChart.difference,hd,hf,Pi.zero_apply,map_zero,sub_zero,mul_sub,hr,
    Complex.ofReal_sub]
  rfl

end FrameTransport
end
end OnePatch.Physical.Geometry.Contour
