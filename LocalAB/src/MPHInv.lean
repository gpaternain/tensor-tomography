import RCompare
import RSlices
import Mathlib.Analysis.Distribution.FourierSchwartz

/-! Inverse transforms in the normalization of PhysicalMatch. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 7000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

def basePhysical (v : Test E) (y : ℝ × E) (η : E) : ℂ :=
  (√(jac (finrank ℝ E)) : ℂ)⁻¹ * synthesis (fun ξ => rep v (y.1,ξ,η)) y.2

def physical (v : Test E) (y : ℝ × E) (q : E) : ℂ :=
  (jac (finrank ℝ E) : ℂ)⁻¹ * synthesis (basePhysical v y) q

omit [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem synthesis_const (c : ℂ) (F : E → ℂ) (x : E) :
    synthesis (fun ξ => c * F ξ) x = c * synthesis F x := by
  unfold synthesis
  simp_rw [mul_left_comm _ c,integral_const_mul]

omit [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem analysis_const (c : ℂ) (F : E → ℂ) (x : E) :
    analysis (fun ξ => c * F ξ) x = c * analysis F x := by
  unfold analysis
  simp_rw [mul_left_comm _ c,integral_const_mul]

omit [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem synthesis_neg (F : E → ℂ) (x : E) : synthesis F (-x) = analysis F x := by
  unfold synthesis analysis phase
  simp_rw [inner_neg_left,inner_neg_right,neg_neg,real_inner_comm x]

omit [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem analysis_inversion {f : E → ℂ} (hc : Continuous f) (hi : Integrable f)
    (hs : Integrable (synthesis f)) (x : E) :
    analysis (synthesis f) x = (jac (finrank ℝ E) : ℂ) * f x := by
  have ha : Integrable (analysis f) := by
    rw [show analysis f = fun x => synthesis f (-x) from funext fun x => (synthesis_neg f x).symm]
    exact hs.comp_neg
  rw [← synthesis_inversion hc hi ha x]
  unfold analysis synthesis
  rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with η
  change phase x (-η) * synthesis f (-η) = phase (-η) x * analysis f η
  rw [synthesis_neg,show phase x (-η) = phase (-η) x by unfold phase; rw [real_inner_comm]]

theorem jac_sqrt (n : ℕ) :
    (√(jac n) : ℂ) * (√(jac n) : ℂ) = (jac n : ℂ) := by
  rw [← Complex.ofReal_mul,← sq,Real.sq_sqrt (jac_pos _).le]

theorem Matches.eq_basePhysical {V : ℝ × E → E → ℂ} {v : Test E}
    (h : Matches V v) (y : ℝ × E) (η : E) : analysis (V y) η = basePhysical v y η := by
  have ha : Integrable (analysis (slopeData V y.1 η)) := by
    rw [funext (h.eq y.1 η)]
    exact (rep_slice_int v y.1 η).const_mul _
  have hx := synthesis_inversion (h.cont y.1 η) (h.int y.1 η) ha y.2
  rw [funext (h.eq y.1 η),synthesis_const,← jac_sqrt] at hx
  have hn : (√(jac (finrank ℝ E)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (jac_pos _)).ne'
  rw [mul_assoc] at hx
  unfold basePhysical
  rw [mul_left_cancel₀ hn hx,inv_mul_cancel_left₀ hn]
  rfl

theorem PhysicalMatch.eq_physical {V : ℝ × E → E → ℂ} {v : Test E}
    (h : PhysicalMatch V v) : V = Realization.physical v := by
  funext y q
  rw [Realization.physical,← funext (h.toMatches.eq_basePhysical y),
    synthesis_inversion (h.contSlope y) (h.intSlope y) (h.intFourier y),
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (jac_pos _).ne')]

end
end OnePatch.Angular.Calculus.Realization

