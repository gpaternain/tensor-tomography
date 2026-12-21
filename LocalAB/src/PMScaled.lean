import PMJetCore
import PMCommuteDeriv
import PMFlowBracket

/-! Brackets with a parameter-dependent constant factor. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6200
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] {Ψ : ℝ → Type*}
variable {P Q : Family E Ψ} {U : (Family E Ψ)ˣ} {w : Setting Ψ}

variable {a : (ℝ × E) × E → ℝ} {c : ℝ}
section
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

theorem xy_smooth (ha : ContDiff ℝ ∞ a) (q : E) :
    Differentiable ℝ (fun y => a (y,q)) :=
  (ha.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)

theorem x_smooth (ha : ContDiff ℝ ∞ a) (t : ℝ) (q : E) :
    Differentiable ℝ (fun x => a ((t,x),q)) :=
  (ha.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)).differentiable (by simp)

theorem q_smooth (ha : ContDiff ℝ ∞ a) (y : ℝ × E) :
    Differentiable ℝ (fun q => a (y,q)) :=
  (ha.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

private theorem scaled_fderiv {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : D → ℝ} (hf : Differentiable ℝ f) (x v : D) (b : ℝ) :
    -fderiv ℝ (fun z => b * f z) x v = b * (-fderiv ℝ f x v) := by
  rw [fderiv_const_mul (hf x)]
  simp
end

theorem ScalarAction.scaled_q (h : ScalarAction w P (fun y q => c * a (y,q)))
    (ha : ContDiff ℝ ∞ a) (i : Index E) :
    ScalarAction w (bracket (dirs etaProj i) P) (fun y q =>
      c * (-fderiv ℝ (fun z => a (y,z)) q (stdOrthonormalBasis ℝ E i))) := by
  have e := h.bracket_slope (fun y => (q_smooth ha y).const_mul c) i
  intro v y q
  rw [e v]
  dsimp only
  rw [scaled_fderiv (q_smooth ha y)]

theorem ScalarAction.scaled_x (h : ScalarAction w P (fun y q => c * a (y,q)))
    (ha : ContDiff ℝ ∞ a) (i : Index E) :
    ScalarAction w (bracket (dirs xiProj i) P) (fun y q =>
      c * (-fderiv ℝ (fun z => a ((y.1,z),q)) y.2 (stdOrthonormalBasis ℝ E i))) := by
  have e := h.bracket_base (fun t q => (x_smooth ha t q).const_mul c) i
  intro v y q
  rw [e v]
  dsimp only
  rw [scaled_fderiv (x_smooth ha y.1 q)]

theorem ScalarAction.scaled_move (h : ScalarAction w P (fun y q => c * a (y,q)))
    (ha : ContDiff ℝ ∞ a) :
    ScalarAction w (bracket P (transport E Ψ)) (fun y q =>
      c * (-fderiv ℝ (fun z => a (z,q)) y (1,q))) := by
  have e := h.bracket_transport (fun y q => (xy_smooth ha q).const_mul c y)
  intro v y q
  rw [e v]
  dsimp only
  rw [scaled_fderiv (xy_smooth ha q)]

end
end OnePatch.Angular.Calculus.Realization
