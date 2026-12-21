import JSymbol
import JTail
import JHolIntegral

/-! The integral with positive phase recovers the localized real data.
Holomorphy uses dominated first differentiation in the slope. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Function Module Metric Real OnePatch.Physical.Geometry.Contour
open scoped ContDiff Topology FourierTransform RealInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6800
variable {p : ℕ} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

variable {G : X → (Fin p → ℂ) → ℂ} {R : ℝ} {u : X × (Fin p → ℝ) → ℂ}

def wave (G : X → (Fin p → ℂ) → ℂ) (ξ : X) (y : X × (Fin p → ℂ)) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * ↑⟪ξ,y.1⟫) * G ξ y.2

def synthesize (G : X → (Fin p → ℂ) → ℂ) (y : X × (Fin p → ℂ)) : ℂ :=
  ∫ ξ, wave G ξ y

theorem JointSymbol.measurable (h : JointSymbol u G R) (y : X × (Fin p → ℂ)) :
    AEStronglyMeasurable (fun ξ => wave G ξ y) volume := by
  apply Continuous.aestronglyMeasurable
  exact (show Continuous (fun ξ => Complex.exp (2 * ↑Real.pi * Complex.I * ↑⟪ξ,y.1⟫))
    by fun_prop).mul (h.continuous _)

theorem JointSymbol.agree (h : JointSymbol u G R) {y : X} (hy : y ∈ ball 0 R)
    {x : Fin p → ℝ} (hx : x ∈ ball 0 R) : synthesize G (y,realAngles x) = u (y,x) := by
  rw [← h.recover y hy x hx,fourierIntegralInv_eq',synthesize]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [wave,Complex.ofReal_mul,Complex.ofReal_ofNat,smul_eq_mul]
  rw [mul_right_comm _ Complex.I]

theorem JointSymbol.analytic_slope (h : JointSymbol u G R) (y : X) :
    DifferentiableOn ℂ (fun z => synthesize G (y,z)) (ball 0 (R/2)) := by
  obtain ⟨M,_,hb,hi⟩ := h.rapid.majorant 0
  simp only [pow_zero,one_mul] at hi
  refine hol_integral (F := fun ξ z => wave G ξ (y,z)) h.pos ?_
    (fun z _ => h.measurable (y,z)) hi ?_
  · intro ξ
    let c : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * ↑⟪ξ,y⟫)
    change DifferentiableOn ℂ (fun z => c * G ξ z) (ball 0 R)
    exact (differentiableOn_const c).mul (h.holo ξ)
  · intro ξ z hz
    simp only [wave,norm_mul,Complex.norm_exp]
    rw [show (2 * ↑Real.pi * Complex.I * ↑⟪ξ,y⟫ : ℂ).re = 0 by simp, exp_zero,one_mul]
    exact hb ξ z hz

end
end OnePatch.Midpoint
