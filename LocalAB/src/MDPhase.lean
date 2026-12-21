import MPHLinear
import MWSingle
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Directional differentiation of inverse Fourier synthesis. The sign is
opposite to that of the test operator, which multiplies by positive iη. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 7000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*}


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem phase_direction (q b η : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => phase (-η) (q + s • b))
      (-(phase (-η) (q + t • b) * ((⟪b,η⟫ : ℂ) * Complex.I))) t := by
  have he (s : ℝ) : phase (-η) (q + s • b) =
      Complex.exp (Complex.I * ((⟪-η,q⟫ : ℂ) + (s:ℂ) * (⟪-η,b⟫ : ℂ))) := by
    simp [phase,inner_add_right,real_inner_smul_right]
  simp_rw [he]
  have hd : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  have hh := (((hd.mul_const (⟪-η,b⟫ : ℂ)).const_add (⟪-η,q⟫ : ℂ)).const_mul Complex.I).cexp
  convert hh using 1
  simp only [inner_neg_left,real_inner_comm η b,Complex.ofReal_neg]
  ring

theorem basePhysical_direction (w : Setting Ψ) (i : Index E) (v : Test E) (y : ℝ × E) (η : E) :
    basePhysical (action w (dirs etaProj i) v) y η =
      ((⟪stdOrthonormalBasis ℝ E i,η⟫ : ℂ) * Complex.I) * basePhysical v y η := by
  have he (ξ : E) : rep (action w (dirs etaProj i) v) (y.1,ξ,η) =
      ((⟪stdOrthonormalBasis ℝ E i,η⟫ : ℂ) * Complex.I) * rep v (y.1,ξ,η) := by
    rw [dirs,freqDir_apply,Complex.real_smul,mul_assoc]
    rfl
  unfold basePhysical
  simp_rw [he,synthesis_const]
  exact mul_left_comm _ _ _

omit [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
private theorem int_phase {f : E → ℂ} (hf : Integrable f) (x : E) :
    Integrable (fun ξ => phase (-ξ) x * f ξ) := by
  have hc : Continuous (fun ξ => phase (-ξ) x) := by unfold phase; fun_prop
  apply hf.mono (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards with ξ
  rw [Pi.mul_apply,norm_mul,phase_norm,one_mul]

omit [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem synth_direction {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g)
    (q b : E) (h : ∀ η, g η = ((⟪b,η⟫ : ℂ) * Complex.I) * f η) :
    HasDerivAt (fun t : ℝ => synthesis f (q + t • b)) (-synthesis g q) 0 := by
  let F := fun (t : ℝ) (η : E) => phase (-η) (q + t • b) * f η
  let G := fun (t : ℝ) (η : E) => -(phase (-η) (q + t • b) * g η)
  have hd (η : E) (t : ℝ) : HasDerivAt (F · η) (G t η) t := by
    unfold F G
    convert (phase_direction q b η t).mul_const (f η) using 1
    rw [h η]
    ring
  have ht := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (x₀ := 0) zero_lt_one
    (Eventually.of_forall fun t => (int_phase hf (q + t • b)).aestronglyMeasurable)
    (int_phase hf (q + (0:ℝ) • b))
    (int_phase hg (q + (0:ℝ) • b)).neg.aestronglyMeasurable
    (Eventually.of_forall fun η t _ => by simp [G,norm_mul,phase_norm])
    hg.norm (Eventually.of_forall fun η t _ => hd η t)
  simpa only [F,G,zero_smul,add_zero,integral_neg,synthesis] using ht.2

end
end OnePatch.Angular.Calculus.Realization
