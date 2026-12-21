import AngularGerm
import SlopeExtensionData

/-! Pull back the common complex slope neighbourhood to the original coordinates.
The base chart can be any continuous linear map. Only the slope chart needs a norm bound.
The real series certificate and the Fourier data are independent inputs. -/

namespace OnePatch.Physical.Geometry.Contour
open Filter Set
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

open MeasureTheory Metric
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  {m p : ℕ} {μ : Measure (Fin p → ℝ)} [IsProbabilityMeasure μ]
  {F : Space V → ℝ × V → ℂ}
  {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}

def chartSlope (B : (ℝ × V) →L[ℝ] (Fin p → ℝ)) : (ℝ × V) →L[ℝ] (Fin p → ℂ) :=
  (ContinuousLinearMap.pi (fun i : Fin p =>
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj i : (Fin p → ℝ) →L[ℝ] ℝ))).comp B

theorem chartSlope_norm {B : (ℝ × V) →L[ℝ] (Fin p → ℝ)} (hB : ‖B‖ ≤ 1) :
    ‖chartSlope B‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  change ‖(↑(B y i) : ℂ)‖ ≤ ‖y‖
  rw [Complex.norm_real]
  exact (norm_le_pi_norm (B y) i).trans
    ((B.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) hB))

theorem common_angular_extension {w : (Fin p → ℂ) → W}
    {u : (Fin m → ℝ) → (Fin p → ℝ) → ℂ} (hw : AnalyticAt ℂ w 0)
    (data : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ c : Spectrum m p → ℂ, RealFourierData μ w u t c)
    (A : Space V →L[ℝ] (Fin m → ℝ)) (B : (ℝ × V) →L[ℝ] (Fin p → ℝ))
    (hB : ‖B‖ ≤ 1) {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hs : ∀ x ∈ ball 0 r, HasFPowerSeriesOnBall (F x) (P x) 0 (ENNReal.ofReal a))
    (he : ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 a, u (A x) (B y) = F x y) :
    ∃ (ρ : ℝ) (G : Space V × (Fin p → ℂ) → ℂ), 0 < ρ ∧ ρ ≤ a ∧
      ∀ T : ℝ, 8 / ρ ≤ T → Extension T ρ (min r 1) F P (chartSlope B) G := by
  obtain ⟨R,U,hR,hu,hh,ht⟩ := common_angular_ball hw data
  let ρ := min R a
  have hp : 0 < ρ := lt_min hR ha
  have hm : ρ ≤ R := min_le_left _ _
  have hn : ρ ≤ a := min_le_right _ _
  have hx' : ball (0 : Space V) (min r 1) ⊆ ball 0 r :=
    ball_subset_ball (min_le_left _ _)
  refine ⟨ρ,fun y => U (A y.1,y.2),hp,hn,fun T hT => ?_⟩
  have hT' : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hmargin : (T/4)⁻¹ < ρ := by
    have hh' := (div_le_iff₀ hp).mp hT
    rw [inv_eq_one_div, div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨hT',hmargin,lt_min hr zero_lt_one,min_le_right _ _,chartSlope_norm hB,
    fun x hx => (hs x (hx' hx)).mono (ENNReal.ofReal_pos.mpr hp) (ENNReal.ofReal_le_ofReal hn),
    ?_,?_,?_⟩
  · intro x _ z hz
    have hd : ContDiffAt ℝ ∞
        (fun y : Space V × (Fin p → ℂ) => (A y.1,y.2)) (x,z) :=
      (A.contDiff.contDiffAt.comp (x,z) contDiffAt_fst).prodMk contDiffAt_snd
    exact (hu (A x) z (ball_subset_ball hm hz)).comp (x,z) hd
  · intro x _ z hz
    exact hh (A x) z (ball_subset_ball hm hz)
  intro x hx y hy
  have hy' : B y ∈ ball 0 R := by
    rw [mem_ball,dist_zero_right] at hy ⊢
    exact (B.le_opNorm y).trans_lt
      ((mul_le_of_le_one_left (norm_nonneg _) hB).trans_lt (hy.trans_le hm))
  exact (ht (A x) (B y) hy').trans (he x (hx' hx) y (ball_subset_ball hn hy))

end
end OnePatch.Physical.Geometry.Contour
