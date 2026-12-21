import AngleMoments
/-! Joint real and complex Fourier phases and norm bounds on an angular polystrip. -/

namespace OnePatch.Physical.Geometry.Contour
open Filter Set
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

variable {m p : ℕ} {ρ : ℝ}

def polystrip (p : ℕ) (ρ : ℝ) : Set (Fin p → ℂ) := {z | ∀ i, |(z i).im| < ρ/4}

theorem polystrip_open (p : ℕ) (ρ : ℝ) : IsOpen (polystrip p ρ) := by
  rw [polystrip,Set.setOf_forall]
  exact isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const

def angularPhase (k : Frequencies p) : (Fin p → ℂ) →L[ℂ] ℂ :=
  ∑ i, ((k i : ℂ) * Complex.I) • (ContinuousLinearMap.proj i : (Fin p → ℂ) →L[ℂ] ℂ)

def basePhase (n : Frequencies m) : (Fin m → ℝ) →L[ℝ] ℂ :=
  ∑ i, ((n i : ℂ) * Complex.I) •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ))

def jointPhase (q : Spectrum m p) : ((Fin m → ℝ) × (Fin p → ℂ)) →L[ℝ] ℂ :=
  (basePhase q.1).coprod ((angularPhase q.2).restrictScalars ℝ)

theorem angularPhase_apply (k : Frequencies p) (z : Fin p → ℂ) :
    angularPhase k z = ∑ i, ((k i : ℂ) * Complex.I) * z i := by
  simp [angularPhase,ContinuousLinearMap.sum_apply]

theorem basePhase_apply (n : Frequencies m) (x : Fin m → ℝ) :
    basePhase n x = ∑ i, ((n i : ℂ) * Complex.I) * (x i : ℂ) := by
  simp [basePhase,ContinuousLinearMap.sum_apply]

theorem jointPhase_apply (q : Spectrum m p) (y : (Fin m → ℝ) × (Fin p → ℂ)) :
    jointPhase q y = basePhase q.1 y.1 + angularPhase q.2 y.2 := rfl

theorem angularPhase_norm (k : Frequencies p) : ‖angularPhase k‖ ≤ taxicab k := by
  apply ContinuousLinearMap.opNorm_le_bound _ (taxicab_nonneg k)
  intro z
  rw [angularPhase_apply,taxicab,Finset.sum_mul]
  apply le_trans (norm_sum_le _ _)
  refine Finset.sum_le_sum fun i _ => ?_
  simpa [norm_mul] using
    mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) (abs_nonneg (k i : ℝ))

theorem basePhase_norm (n : Frequencies m) : ‖basePhase n‖ ≤ taxicab n := by
  apply ContinuousLinearMap.opNorm_le_bound _ (taxicab_nonneg n)
  intro x
  rw [basePhase_apply,taxicab,Finset.sum_mul]
  apply le_trans (norm_sum_le _ _)
  refine Finset.sum_le_sum fun i _ => ?_
  simpa [norm_mul] using
    mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (abs_nonneg (n i : ℝ))

theorem jointPhase_norm (q : Spectrum m p) : ‖jointPhase q‖ ≤ frequencySize q := by
  have hn := taxicab_nonneg q.1
  have hk := taxicab_nonneg q.2
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hn hk)
  intro y
  rw [jointPhase_apply,add_mul]
  apply le_trans (norm_add_le _ _)
  exact add_le_add
    (le_trans ((basePhase q.1).le_opNorm y.1)
      (mul_le_mul (basePhase_norm _) (norm_fst_le y) (norm_nonneg _) hn))
    (le_trans ((angularPhase q.2).le_opNorm y.2)
      (mul_le_mul (angularPhase_norm _) (norm_snd_le y) (norm_nonneg _) hk))

theorem basePhase_re (n : Frequencies m) (x : Fin m → ℝ) :
    (basePhase n x).re = 0 := by
  simp [basePhase_apply,Complex.re_sum,Complex.mul_re,Complex.mul_im]

theorem angularPhase_bound (k : Frequencies p) {z : Fin p → ℂ} (hz : z ∈ polystrip p ρ) :
    ‖Complex.exp (angularPhase k z)‖ ≤ Real.exp (ρ/4 * taxicab k) := by
  rw [Complex.norm_exp,Real.exp_le_exp,angularPhase_apply,Complex.re_sum,taxicab,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  apply le_trans (le_abs_self _)
  simpa [Complex.mul_re,Complex.mul_im,abs_mul,mul_comm] using
    mul_le_mul_of_nonneg_right (hz i).le (abs_nonneg (k i : ℝ))

end
end OnePatch.Physical.Geometry.Contour
