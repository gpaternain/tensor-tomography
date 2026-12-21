import SlopeExtension
import Mathlib.Analysis.Complex.AbsMax

/-! Two-constants inequality in an upper half disc, using a polynomial barrier. -/
namespace OnePatch.Midpoint
open OnePatch.Physical.Geometry.Contour
open Filter Set Metric
open scoped Topology
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

variable {p : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

private def barrier (z : ℂ) := z^2 - 2 * Complex.I * z

private theorem barrier_re (z : ℂ) :
    (barrier z).re = z.re^2 - z.im^2 + 2*z.im := by
  simp [barrier, pow_two, Complex.mul_re, Complex.mul_im]

/-- At height δ, the cost of extending the diameter estimate to the complex line
is at most a fraction 2δ of the logarithmic excess on the semicircle. -/
theorem half_disc {g : ℂ → H} {M B δ : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hd : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ g z)
    (hg : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖g z‖ ≤ M * Real.exp B)
    (hr : ∀ z : ℂ, ‖z‖ ≤ 1 → z.im = 0 → ‖g z‖ ≤ M) :
    ‖g (δ * Complex.I)‖ ≤ M * Real.exp (B * (2 * δ)) := by
  let U := closedBall (0:ℂ) 1 ∩ {z | 0 ≤ z.im}
  have hu : IsClosed U := isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_im)
  let f := fun z => Complex.exp (-(B:ℂ) * barrier z) • g z
  have hf : DifferentiableOn ℂ f U := by
    intro z hz
    have hg' := hd z (by simpa using hz.1)
    exact DifferentiableAt.differentiableWithinAt (by unfold f barrier; fun_prop)
  have hf' : DiffContOnCl ℂ f U :=
    ⟨hf, by rw [hu.closure_eq]; exact hf.continuousOn⟩
  have normf (z : ℂ) : ‖f z‖ = Real.exp (-(B * (barrier z).re)) * ‖g z‖ := by
    simp [f,norm_smul,Complex.norm_exp,Complex.mul_re]
  have hb (z : ℂ) (hz : z ∈ frontier U) : ‖f z‖ ≤ M := by
    have hzU := hu.frontier_subset hz
    have hn : ‖z‖ ≤ 1 := by simpa using hzU.1
    have hi : 0 ≤ z.im := hzU.2
    rw [normf]
    by_cases he : z.im = 0
    · have hp : 0 ≤ (barrier z).re := by rw [barrier_re,he]; nlinarith [sq_nonneg z.re]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hB hp)))).trans (hr z hn he)
    have hn' : ‖z‖ = 1 := by
      refine hn.eq_or_lt.resolve_right fun h => hz.2 ?_
      exact mem_interior_iff_mem_nhds.mpr (inter_mem
        (closedBall_mem_nhds_of_mem (by simpa using h))
        (Complex.continuous_im.continuousAt.eventually (le_mem_nhds (lt_of_le_of_ne hi (Ne.symm he)))))
    have hi' : z.im ≤ 1 := (le_abs_self _).trans ((Complex.abs_im_le_norm z).trans hn)
    have hp : 1 ≤ (barrier z).re := by
      rw [barrier_re]
      have hs := Complex.sq_norm_sub_sq_re z
      rw [hn'] at hs
      nlinarith [mul_nonneg hi (sub_nonneg.mpr hi')]
    calc
      _ ≤ Real.exp (-(B * (barrier z).re)) * (M * Real.exp B) :=
        mul_le_mul_of_nonneg_left (hg z hn) (Real.exp_pos _).le
      _ = M * Real.exp (-(B * (barrier z).re) + B) := by rw [Real.exp_add]; ring
      _ ≤ M := mul_le_of_le_one_right hM
        (Real.exp_le_one_iff.mpr (by nlinarith))
  let w : ℂ := δ * Complex.I
  have hw : w ∈ U := by simp [U,w,abs_of_pos hδ,hδ',hδ.le]
  have hm := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall.subset inter_subset_left) hf' hb (subset_closure hw)
  rw [normf,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hm
  have hp : (barrier w).re ≤ 2*δ := by
    rw [barrier_re]
    simp [w]
    nlinarith [sq_nonneg δ]
  rw [mul_comm] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp hB)) hM)

end
end OnePatch.Midpoint
