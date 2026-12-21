import MIBase
import MIProfile

/-! A fixed bounded observation of the base variables.
The observation need not commute with time-dependent multipliers. -/
namespace OnePatch.Midpoint
open MeasureTheory Metric Filter OnePatch.Angular.Calculus.Realization
open scoped Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  [Measure.IsAddHaarMeasure (volume : Measure (ℝ × E))]
  {p : ℕ}
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {Ψ : ℝ → Type*} {e : (Fin p → ℝ) → E}
    {L : Lp ℂ 2 (volume : Measure (ℝ × E)) →L[ℂ] H}

def spectrum (e : (Fin p → ℝ) → E)
    (L : Lp ℂ 2 (volume : Measure (ℝ × E)) →L[ℂ] H) (v : Test E) (η : Fin p → ℝ) :=
  L (baseSlice v (e η))

def observed (e : (Fin p → ℝ) → E)
    (L : Lp ℂ 2 (volume : Measure (ℝ × E)) →L[ℂ] H) (v : Test E) :=
  trace (spectrum e L v)

theorem spectrum_int (hc : Continuous e) (he : ∀ η, ‖η‖ ≤ ‖e η‖) (v : Test E) :
    Integrable (spectrum e L v) :=
  L.integrable_comp (integrable_base v e hc he)

theorem spectrum_control (he : ∀ η, ‖η‖ ≤ ‖e η‖) (u : Test E) :
    ∃ M : (Fin p → ℝ) → ℝ, Integrable M ∧ Integrable (fun η => ‖η‖ * M η) ∧
      ∀ v : Test E, ∀ η, ∀ k : ℝ, 0 ≤ k →
        (∀ y : ℝ × E, ‖rep v (y.1,y.2,e η)‖ ≤ k * ‖rep u (y.1,y.2,e η)‖) →
        ‖spectrum e L v η‖ ≤ k * M η := by
  obtain ⟨M,hM,_,hm,hm',h⟩ := slice_majorant u e he
  refine ⟨fun η => ‖L‖ * M η,hm.const_mul _,?_,?_⟩
  · convert hm'.const_mul ‖L‖ using 1
    funext η
    exact mul_left_comm ..
  intro v η k hk hv
  have hu : ‖baseSlice u (e η)‖ ≤ M η := by
    apply (sq_le_sq₀ (norm_nonneg _) (hM η)).mp
    rw [baseSlice_norm_sq]
    exact (h η).2
  rw [mul_left_comm]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((baseSlice_le v u _ hk hv).trans (mul_le_mul_of_nonneg_left hu hk)) (norm_nonneg _))

open OnePatch.Physical.Geometry.Contour

theorem observed_sub (hc : Continuous e) (he : ∀ η, ‖η‖ ≤ ‖e η‖)
    (v u : Test E) (x : Fin p → ℝ) :
    observed e L (v-u) x = observed e L v x - observed e L u x := by
  unfold observed trace bandIntegral
  rw [← integral_sub (band_real_integrable (spectrum_int (L := L) hc he v) x)
    (band_real_integrable (spectrum_int (L := L) hc he u) x)]
  simp only [spectrum,baseSlice_sub,map_sub,smul_sub]

theorem observed_continuous (hc : Continuous e) (he : ∀ η, ‖η‖ ≤ ‖e η‖)
    (v : Test E) : Continuous (observed e L v) := by
  obtain ⟨M,_,hm,h⟩ := spectrum_control (L := L) he v
  have hb (η) : ‖spectrum e L v η‖ ≤ M η := by
    simpa only [one_mul] using h v η 1 zero_le_one (fun y => by simp)
  have hp : 0 ≤ (p:ℝ) * (∫ η, ‖η‖ * M η) := mul_nonneg (by positivity)
    (integral_nonneg fun η => mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hb η)))
  suffices LipschitzWith ⟨_,hp⟩ (observed e L v) from this.continuous
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  exact band_lip_of_majorant (spectrum_int (L := L) hc he v) hm
    (fun η => mul_le_mul_of_nonneg_left (hb η) (norm_nonneg _)) x y

end
end OnePatch.Midpoint
