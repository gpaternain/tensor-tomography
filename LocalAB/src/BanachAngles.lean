import AngleExtension
import CircleFamily

namespace OnePatch.Physical.Geometry.Contour
open Filter Set MeasureTheory
open scoped Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

variable {m p : ℕ} {ρ : ℝ} {c : Spectrum m p → ℂ}

def osc (c : Spectrum m p → ℂ) (q : Spectrum m p) : (Fin m → ℝ) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Complex.exp (basePhase q.1 x) • c q)
    ((Complex.continuous_exp.comp (basePhase q.1).continuous).smul continuous_const)
    ‖c q‖ (fun x => by simp [norm_smul,Complex.norm_exp,basePhase_re])

theorem osc_bound (c : Spectrum m p → ℂ) (q : Spectrum m p) : ‖osc c q‖ ≤ ‖c q‖ := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro x
  change ‖Complex.exp (basePhase q.1 x) • c q‖ ≤ ‖c q‖
  simp [norm_smul,Complex.norm_exp,basePhase_re]

theorem FourierControl.normal (h : FourierControl ρ c) :
    Summable fun q => Real.exp (ρ/4 * ‖angularPhase q.2‖) * ‖osc c q‖ := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (h.moments 0)
  intro q
  rw [pow_zero,mul_one]
  exact mul_le_mul (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (angularPhase_norm _) (by have := h.pos; positivity)))
    (osc_bound c q) (norm_nonneg _) (Real.exp_pos _).le

def sumAngles (c : Spectrum m p → ℂ) (z : Fin p → ℂ) : (Fin m → ℝ) →ᵇ ℂ :=
  ∑' q, Complex.exp (angularPhase q.2 z) • osc c q

theorem FourierControl.on_real (h : FourierControl ρ c) (θ : Fin p → ℝ)
    (x : Fin m → ℝ) (a : ℂ) (ha : HasSum
      (fun q => Complex.exp (jointPhase q (x, realAngles θ)) • c q) a) :
    sumAngles c (realAngles θ) x = a := by
  have hz : realAngles θ ∈ polystrip p ρ := by
    intro i
    have := h.pos
    simpa [realAngles] using (show 0 < ρ/4 by positivity)
  have hs : Summable fun q => Complex.exp (angularPhase q.2 (realAngles θ)) • osc c q := by
    apply Summable.of_norm_bounded _ (h.moments 0)
    intro q
    rw [norm_smul,pow_zero,mul_one]
    exact mul_le_mul (angularPhase_bound _ hz) (osc_bound c q) (norm_nonneg _) (Real.exp_pos _).le
  have he := (BoundedContinuousFunction.evalCLM ℂ x).hasSum hs.hasSum
  apply he.unique
  apply ha.congr_fun
  intro q
  change Complex.exp (angularPhase q.2 (realAngles θ)) •
    (Complex.exp (basePhase q.1 x) • c q) = _
  rw [jointPhase_apply, Complex.exp_add,mul_comm,mul_smul]

end
end OnePatch.Physical.Geometry.Contour
