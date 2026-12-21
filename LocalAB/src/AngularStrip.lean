import AnglePhase
import AngleSeries
/-! Smooth base dependence and holomorphic angular dependence on a common polystrip. -/

namespace OnePatch.Physical.Geometry.Contour
open Filter Set
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

variable {m p : ℕ} {ρ : ℝ}

def spectrumExtension (c : Spectrum m p → ℂ) (y : (Fin m → ℝ) × (Fin p → ℂ)) : ℂ :=
  ∑' q, Complex.exp (jointPhase q y) • c q

variable {c : Spectrum m p → ℂ}

theorem jointPhase_bound (q : Spectrum m p)
    {y : (Fin m → ℝ) × (Fin p → ℂ)} (hy : y.2 ∈ polystrip p ρ) :
    ‖Complex.exp (jointPhase q y)‖ ≤ Real.exp (ρ/4 * taxicab q.2) := by
  rw [jointPhase_apply,Complex.norm_exp,Complex.add_re,basePhase_re,zero_add,← Complex.norm_exp]
  exact angularPhase_bound _ hy

theorem FourierControl.summable (h : FourierControl ρ c)
    {y : (Fin m → ℝ) × (Fin p → ℂ)} (hy : y.2 ∈ polystrip p ρ) :
    Summable fun q => Complex.exp (jointPhase q y) • c q := by
  apply Summable.of_norm_bounded _ (h.moments 0)
  intro q
  rw [pow_zero,mul_one,norm_smul]
  exact mul_le_mul_of_nonneg_right (jointPhase_bound _ hy) (norm_nonneg _)

theorem FourierControl.joint (h : FourierControl ρ c) :
    ContDiffOn ℝ ∞ (spectrumExtension c) (univ ×ˢ polystrip p ρ) := by
  apply smooth_exponential_series (L := jointPhase)
    (B := fun q => Real.exp (ρ/4 * taxicab q.2)) (isOpen_univ.prod (polystrip_open p ρ))
    (fun _ => (Real.exp_pos _).le) (fun q _ hy => jointPhase_bound q hy.2) c
  intro j
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (h.moments j)
  intro q
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (jointPhase_norm q) j)
      (Real.exp_pos _).le) (norm_nonneg _)

theorem FourierControl.holomorphic (h : FourierControl ρ c) (x : Fin m → ℝ) :
    ContDiffOn ℂ ∞ (fun z => spectrumExtension c (x,z)) (polystrip p ρ) := by
  let A : Spectrum m p → ℂ := fun q => Complex.exp (basePhase q.1 x) • c q
  have hA : ∀ q, ‖A q‖ = ‖c q‖ := by
    intro q
    simp [A,norm_smul,Complex.norm_exp,basePhase_re]
  have H : ContDiffOn ℂ ∞
      (fun z => ∑' q : Spectrum m p, Complex.exp (angularPhase q.2 z) • A q)
      (polystrip p ρ) := by
    apply smooth_exponential_series (L := fun q : Spectrum m p => angularPhase q.2)
      (B := fun q => Real.exp (ρ/4 * taxicab q.2)) (polystrip_open p ρ)
      (fun _ => (Real.exp_pos _).le) (fun q _ hz => angularPhase_bound q.2 hz) A
    intro j
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (h.moments j)
    intro q
    have he : ‖angularPhase q.2‖ ≤ frequencySize q :=
      (angularPhase_norm q.2).trans (le_add_of_nonneg_left (taxicab_nonneg q.1))
    rw [hA]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he j)
        (Real.exp_pos _).le) (norm_nonneg _)
  refine H.congr fun z _ => tsum_congr fun q => ?_
  rw [jointPhase_apply,Complex.exp_add,mul_comm,mul_smul]

end
end OnePatch.Physical.Geometry.Contour
