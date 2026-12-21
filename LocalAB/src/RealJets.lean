import TraceSignals

/-! The real norm of the weighted tuple agrees with the dyadic density.
The two coordinate dilations contribute different powers of the depth. -/
namespace OnePatch.Physical.Geometry.Contour
open Recenter Boxes Laurent.Circle Concrete CoreNorm
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 140000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] {a T : ℝ} {U : Site V → ℝ →ᵇ ℂ}

private theorem multiplier_sq (r d : ℝ) (w : ℂ) :
    ‖(-Complex.I * ((r⁻¹:ℝ):ℂ)) * ((d:ℂ) * w)‖^2 = (d/r)^2 * ‖w‖^2 := by
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, div_eq_mul_inv]
  ring

private theorem exponential_sq (l w : ℝ) :
    ‖Complex.exp (-(l : ℂ) * (w:ℂ))‖ ^ 2 = Real.exp (-2*l*w) := by
  rw [Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im,
    mul_zero, sub_zero]
  rw [sq, ← Real.exp_add]
  congr 1
  ring

theorem identify_real (ht : 0 < T) (e : ι → V) (hU : ContDiff ℝ ∞ U) (hs : HasCompactSupport U)
    (hz : ∀ x : Site V, x.1.1 < 0 → U x = 0) (δ : ℝ) (j : ℕ) (i : Index V a) (x : Coord V)
    {Y : Phase V} {Z : ι → Phase V} {k : Coef (Phase V)} {W₀ : Phase V → ℂ}
    (hk : k.val (x,0) = integral T (U (spatial (place a i.val x))) (place a i.val x).2.2.2.2)
    (hy : partialD Y k.val (x,0) = (depth a i.val : ℂ) *
      integral T (direction U (dirY V) (spatial (place a i.val x))) (place a i.val x).2.2.2.2)
    (hZ : ∀ b, partialD (Z b) k.val (x,0) = (depth a i.val : ℂ)^2 *
      integral T (direction U (dirZ e b) (spatial (place a i.val x))) (place a i.val x).2.2.2.2)
    (hw : W₀ (x,0) = (centralReal a i.val x : ℂ)) :
    ‖initial δ (R i)⁻¹ (L j i) Y Z k W₀ (x,0)‖^2 = massFn (signals ht e hU hs hz) δ j i x := by
  rw [initial,norm_smul,mul_pow,hw,exponential_sq,massFn,Signals.factor _ _ _ i.property]
  congr 1
  rw [jets,trio_sq,CoreNorm.D,hy,hk,multiplier_sq]
  simp_rw [CoreNorm.D,hZ,← Complex.ofReal_pow,multiplier_sq]
  rw [← Finset.mul_sum]
  simp only [Signals.energy,signals,density,R,mul_assoc,add_assoc]

end
end OnePatch.Physical.Geometry.Contour
