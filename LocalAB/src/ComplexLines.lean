import Reflected
import CircleSmooth
import ComplexRadius

/-! The complex contour integral as a function of both the trace and
the complex frequency. Uniform continuity and holomorphic differentiation
of the trace along translated lines give the required scalar regularity. -/
namespace OnePatch.Physical.Geometry.Contour
open Laurent.Circle Reflected Set Metric Real
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 650000

variable {r T h M : ℝ} {X : Type*} [TopologicalSpace X]
    {D : Set ℂ} {U U' : ℂ × X → ℝ →ᵇ ℂ} {η : ℂ × X → ℂ}

theorem complex_pair (hr : 0 < r) :
    ContDiff ℂ ∞ (fun p : (ℝ →ᵇ ℂ) × ℂ => complexIntegral r p.1 p.2) := by
  have eq (u : ℝ →ᵇ ℂ) (z : ℂ) : complexIntegral r u z =
      (circle hr).R (NormedSpace.exp ℂ ((z * -Complex.I) • multiply hr) u) := by
    symm
    change ((2*π : ℝ) : ℂ)⁻¹ • (∫ θ in (0 : ℝ)..(2*π),
      multiply hr (NormedSpace.exp ℂ ((z * -Complex.I) • multiply hr) u) θ) = _
    rw [← Complex.ofReal_inv,Complex.coe_smul]
    unfold complexIntegral
    simp_rw [multiply_apply,exp_apply]
    congr 1
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [show z * -Complex.I * point r θ = -Complex.I * point r θ * z by ring]
  simp_rw [eq]
  have h : ContDiff ℂ ∞ (NormedSpace.exp ℂ :
      ((ℝ →ᵇ ℂ) →L[ℂ] (ℝ →ᵇ ℂ)) → ((ℝ →ᵇ ℂ) →L[ℂ] (ℝ →ᵇ ℂ))) :=
    AnalyticOnNhd.contDiff (fun x _ => NormedSpace.exp_analytic x)
  exact (circle hr).R.contDiff.comp
    ((h.comp ((contDiff_snd.mul contDiff_const).smul contDiff_const)).clm_apply contDiff_fst)

private theorem regular_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E → ℂ) (ha : ContDiff ℂ ∞ A) {F F' : ℂ × X → E}
    (hu : ContinuousOn F (D ×ˢ univ)) (hv : ContinuousOn F' (D ×ˢ univ))
    (hd : ∀ z ∈ D, ∀ x, HasDerivAt (fun w => F (w,x)) (F' (z,x)) z) :
    Regular D (fun p => A (F p)) := by
  refine ⟨ha.continuous.comp_continuousOn hu,fun p => fderiv ℂ A (F p) (F' p),?_,?_⟩
  · exact ((ha.continuous_fderiv (by simp)).comp_continuousOn hu).clm_apply hv
  intro z hz x
  exact (ha.differentiable (by simp) (F (z,x))).hasFDerivAt.comp_hasDerivAt z (hd z hz x)

private theorem regular_comp₂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F F' : ℂ × X → E} (A : E → ℂ → ℂ)
    (ha : ContDiff ℂ ∞ (fun p : E × ℂ => A p.1 p.2))
    (hu : ContinuousOn F (D ×ˢ univ)) (hv : ContinuousOn F' (D ×ˢ univ))
    (hd : ∀ z ∈ D, ∀ x, HasDerivAt (fun w => F (w,x)) (F' (z,x)) z)
    (he : Regular D η) : Regular D (fun p => A (F p) (η p)) := by
  obtain ⟨hη,η',hη',hdη⟩ := he
  exact regular_comp (fun p : E × ℂ => A p.1 p.2) ha
    (F := fun p => (F p,η p)) (F' := fun p => (F' p,η' p))
    (hu.prodMk hη) (hv.prodMk hη') (fun z hz x => (hd z hz x).prodMk (hdη z hz x))

theorem regular_complex_line (hr : 0 < r) (hu : ContinuousOn U (D ×ˢ univ))
    (hv : ContinuousOn U' (D ×ˢ univ))
    (hd : ∀ z ∈ D, ∀ x, HasDerivAt (fun w => U (w,x)) (U' (z,x)) z)
    (he : Regular D η) :
    Regular D (fun p => complexIntegral r (U p) (η p)) :=
  regular_comp₂ (E := ℝ →ᵇ ℂ) (F := U) (F' := U') (η := η) (D := D)
    (complexIntegral (W := ℂ) r) (complex_pair hr) hu hv hd he

omit [TopologicalSpace X] in
theorem complex_line_margin {ρ : ℝ} (ht : 0 < T) (_hh : 0 < h)
    (hu : ∀ z ∈ closedBall (0:ℂ) ρ, ∀ x, ‖U (z,x)‖ ≤ M)
    (he : ∀ z ∈ closedBall (0:ℂ) ρ, ∀ x, ‖η (z,x)‖ ≤ (3/2)/h) :
    ∀ z ∈ closedBall (0:ℂ) ρ, ∀ x, ‖complexIntegral (T/2) (U (z,x)) (η (z,x))‖ ≤
      (T/2 * M) * Real.exp ((3*T/4)/h) := by
  intro z hz x
  have hr : 0 < T/2 := by positivity
  have hm := (norm_nonneg _).trans (hu z hz x)
  apply (complex_bound hr _ _).trans
  rw [mul_comm (Real.exp _),← mul_assoc]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (hu z hz x) hr.le)
    (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left (he z hz x) hr.le).trans_eq (by ring)

omit [TopologicalSpace X] in
theorem complex_line_bound {ρ : ℝ} (ht : 0 < T) (hh : 0 < h)
    (hu : ∀ z ∈ closedBall (0:ℂ) ρ, ∀ x, ‖U (z,x)‖ ≤ M)
    (he : ∀ z ∈ closedBall (0:ℂ) ρ, ∀ x, ‖η (z,x)‖ ≤ (3/2)/h) :
    ∀ z ∈ closedBall (0:ℂ) ρ, ∀ x, ‖complexIntegral (T/2) (U (z,x)) (η (z,x))‖ ≤
      (T/2 * M) * Real.exp (T/h) := by
  intro z hz x
  have hm := (norm_nonneg _).trans (hu z hz x)
  exact (complex_line_margin ht hh hu he z hz x).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by linarith) hh.le)) (by positivity))

end
end OnePatch.Physical.Geometry.Contour
