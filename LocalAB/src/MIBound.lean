import MIInverse
import MPLBessel
import MSEnergy

/-! The base observation may take values in an arbitrary complete complex
normed space. Only the space before observation needs to be Hilbert. -/
namespace OnePatch.Midpoint
open MeasureTheory Metric Filter OnePatch.Angular.Calculus.Realization
open scoped Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  [Measure.IsAddHaarMeasure (volume : Measure (ℝ × E))]
  {p : ℕ}
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {Ψ : ℝ → Type*} {e : (Fin p → ℝ) → E}
    {L : Lp ℂ 2 (volume : Measure (ℝ × E)) →L[ℂ] H}

open OnePatch.Physical.Geometry.Contour
variable [CompleteSpace H]

theorem observation_bound (L : Lp ℂ 2 (volume : Measure (ℝ × E)) →L[ℂ] H)
    (hc : Continuous e) (he : ∀ η, ‖η‖ ≤ ‖e η‖) (hv : MeasurePreserving e volume volume) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : Test E) (r : ℝ),
      (∫ x in ball 0 r, ‖observed e L v x‖^2) ≤ K * ‖v‖^2 := by
  obtain ⟨C,hc₀,h⟩ := band_bessel p (Lp ℂ 2 (volume : Measure (ℝ × E)))
  refine ⟨‖L‖^2*C,by positivity,?_⟩
  intro v r
  let I := ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure (ℝ × E)))
  have hi := integrable_base v e hc he
  obtain ⟨hs,heq⟩ := baseSlice_energy v e hv
  have hi' : IntegrableOn (fun x => ‖observed e I v x‖^2) (ball 0 r) := by
    have hcont := (observed_continuous (L := I) hc he v).norm.pow 2
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hh : (∫ x in ball 0 r, ‖observed e I v x‖^2) ≤ C * ‖v‖^2 :=
    (h _ hi hs r).trans_eq (congrArg (C * ·) heq)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (sq_nonneg ‖L‖))
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => sq_nonneg _)) (hi'.const_mul _)
  filter_upwards with x
  have eq : observed e L v x = L (observed e I v x) := by
    change _ = L (∫ η, Complex.exp (bandPhase η (realAngles x)) • baseSlice v (e η))
    rw [← L.integral_comp_comm (band_real_integrable hi x)]
    simp only [observed,trace,bandIntegral,spectrum,map_smul]
  rw [eq,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2

end
end OnePatch.Midpoint
