import RCellHorizontal

/-! One bounded boundary function for the transformed physical spray.
Evaluation and contour integration are both continuous complex-linear maps. -/
namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] {a₀ c q T δ d B A M σ₀ K C₁ K₁ K₂ rank h L : ℝ}
    {E : ι → V}

open Laurent.Circle
variable {U : CSite V → ℝ →ᵇ ℂ} {W : ℝ →ᵇ ℂ}
  {s : Form (Phase V) ι} {i : Index V a₀} {x : Phase V}

def cellMoment (ht : 0 < T) (m : ℕ) (W : ℝ →ᵇ ℂ) :=
  ((-1:ℂ)^m) • ((multiply (half_pos ht))^[m] W)

theorem cellMoment_eval (ht : 0 < T) (m : ℕ) (W : ℝ →ᵇ ℂ) (θ : ℝ) :
    cellMoment ht m W θ = (-point (T/2) θ)^m * W θ := by
  have h (j : ℕ) : ((multiply (half_pos ht))^[j] W) θ = point (T/2) θ ^ j * W θ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',multiply_apply,smul_eq_mul,ih,pow_succ',mul_assoc]
  rw [cellMoment,BoundedContinuousFunction.smul_apply,smul_eq_mul,h,← mul_assoc,← mul_pow,
    neg_one_mul]

def cellAction (ht : 0 < T) (s : Form (Phase V) ι) (i : Index V a₀) (x : Phase V)
    (U : CSite V → ℝ →ᵇ ℂ) (W : ℝ →ᵇ ℂ) : ℝ →ᵇ ℂ :=
  let d := fun v => fderiv ℝ U (complexPlace i x) (siteAxis i v)
  let k := -Complex.I * ((R i)⁻¹:ℝ)
  k • cellMoment ht 0 (d s.S) + (-1:ℂ) • (k • cellMoment ht 1 (d s.Y)) +
    (∑ j, (s.b j).val x • (k • cellMoment ht 0 (d (s.Z j)))) +
    (∑ j, (s.q j).val x • (k • cellMoment ht j.val W)) +
    (∑ p, (s.g p).val x • (k • cellMoment ht p.2.val (d (s.U p.1)))) +
    (∑ j, (s.c j).val x • cellMoment ht j.val (U (complexPlace i x)))

def cellSymbol (s : Form (Phase V) ι) (i : Index V a₀) (x : Phase V)
    (z u w : ℂ) (d : Phase V → ℂ) : ℂ :=
  let k := -Complex.I * ((R i)⁻¹:ℝ)
  k * d s.S + (-1:ℂ) * (k * (-z * d s.Y)) +
    (∑ j, (s.b j).val x * (k * d (s.Z j))) +
    (∑ j, (s.q j).val x * (k * ((-z)^j.val * w))) +
    (∑ p, (s.g p).val x * (k * ((-z)^p.2.val * d (s.U p.1)))) +
    (∑ j, (s.c j).val x * ((-z)^j.val * u))

theorem cellAction_eval (ht : 0 < T) (θ : ℝ) :
    cellAction ht s i x U W θ =
      cellSymbol s i x (point (T/2) θ) (U (complexPlace i x) θ) (W θ)
        (fun v => fderiv ℝ U (complexPlace i x) (siteAxis i v) θ) := by
  change (BoundedContinuousFunction.evalCLM ℂ θ) (cellAction ht s i x U W) = _
  simp only [cellAction,map_add,map_smul,map_sum,BoundedContinuousFunction.evalCLM_apply,
    smul_eq_mul,cellMoment_eval,pow_zero,pow_one,one_mul,cellSymbol]

theorem cellAction_transform (ht : 0 < T) (hu : ContDiff ℝ ∞ U)
    (hT : s.T = radial V) (hS : s.S.1.2.2.2.2 = 0)
    (hY : s.Y.1.2.2.2.2 = 0) (hZ : ∀ j, (s.Z j).1.2.2.2.2 = 0)
    (hU : ∀ j, (s.U j).1.2.2.2.2 = 0) (hr : ∀ y, s.r.val y = y.1.2.2.2.2)
    (he : U (complexPlace i x) (2*Real.pi) = U (complexPlace i x) 0)
    (hw : ∀ θ, HasDerivAt (U (complexPlace i x)) (Complex.I * point (T/2) θ * W θ) θ) :
    cellOperator s (R i)⁻¹ (unbuffered T U i) x =
      transform (half_pos ht) (cellFreq i x) (cellAction ht s i x U W) := by
  have h (j : ℕ) (f : ℝ →ᵇ ℂ) :
      transform (half_pos ht) (cellFreq i x) (cellMoment ht j f) = powerIntegral ht i x j f := by
    rw [cellMoment,map_smul,smul_eq_mul,transform_apply,powerIntegral]
  have d {v : Phase V} (hv : v.1.2.2.2.2 = 0) :
      cellD (R i)⁻¹ v (unbuffered T U i) x =
        (-Complex.I * ((R i)⁻¹:ℝ)) * powerIntegral ht i x 0
        (fderiv ℝ U (complexPlace i x) (siteAxis i v)) := cell_horizontal_moment ht hu i x hv 0
  simp only [cellAction,map_add,map_smul,map_sum,smul_eq_mul,h,cellOperator,hT,d hS,
    cell_horizontal_moment ht hu i x hY,fun j => d (hZ j),
    cell_vertical_moment ht hu i x _ hr he hw,fun j => cell_horizontal_moment ht hu i x (hU j),
    cell_zero_moment ht hu i x]

end
end OnePatch.Physical.Geometry.Contour
