import AngleTaylor
import NormalExponential
import BanachAngles

namespace OnePatch.Physical.Geometry.Contour
open Filter Set MeasureTheory Metric
open scoped Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 160000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  {m p : ℕ} {μ : Measure (Fin p → ℝ)} [IsProbabilityMeasure μ]
  {F : Space V → ℝ × V → ℂ}

/-- The Banach-valued analytic germ and real Fourier data supply both the
common Taylor radius and a smooth extension, with the same real trace. -/
theorem uniform_extension {w : (Fin p → ℂ) → W}
    {u : (Fin m → ℝ) → (Fin p → ℝ) → ℂ} (hw : AnalyticAt ℂ w 0)
    (data : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ c : Spectrum m p → ℂ, RealFourierData μ w u t c)
    (A : Space V →L[ℝ] (Fin m → ℝ)) (B : (ℝ × V) →L[ℝ] (Fin p → ℝ))
    (hB : ‖B‖ ≤ 1) {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (he : ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 a, u (A x) (B y) = F x y) :
    ∃ (ρ : ℝ) (P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ)
      (G : Space V × (Fin p → ℂ) → ℂ), 0 < ρ ∧ ρ ≤ a ∧
      ∀ T : ℝ, 8 / ρ ≤ T → Extension T ρ (min r 1) F P (chartSlope B) G := by
  obtain ⟨b,R,C,hb,hR,hd,hc,hbound⟩ := analytic_control_ball hw 1
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 b := Ioo_mem_nhdsGT hb
  obtain ⟨t,⟨ht,ht'⟩,c,h⟩ := (hs.and data).exists
  have hR' := lt_trans (mul_lt_mul_of_pos_right ht' (Real.exp_pos 1)) hR
  have hμ := periodic_slope_average ht zero_lt_one hR' hd hc hbound h.shifted
  have hF := hμ.control c h.smoothBase h.coefficient
  have hg : AnalyticAt ℂ (sumAngles c) 0 :=
    normal_exponential (fun q : Spectrum m p => angularPhase q.2) (osc c)
      (by norm_num : 0 < (1:ℝ)/4) hF.normal
  obtain ⟨d,P,hd',hda,hP⟩ := common_angular_series ht hg
    (fun x θ => hF.on_real θ x _ (h.inversion x θ)) A B ha he
  obtain ⟨ρ,G,hρ,hρ',hG⟩ := common_angular_extension hw data A B hB hr hd' hP
    (fun x hx y hy => he x hx y (ball_subset_ball hda hy))
  exact ⟨ρ,P,G,hρ,hρ'.trans hda,hG⟩

end
end OnePatch.Physical.Geometry.Contour
