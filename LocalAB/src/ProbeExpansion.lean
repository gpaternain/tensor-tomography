import TimeBlock
import CompactHat
import Leibniz
import RemoveWindow

namespace OnePatch.Physical.Geometry.Frequency
open MeasureTheory Filter Set Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {O : Set E} {f : E × ℝ → ℂ}

def freqBlock (j : ℕ) (v : Bool) (f : E × ℝ → ℂ) (p : E × ℝ) :=
  factor v p.2 * (Complex.I ^ j)⁻¹ * (deriv^[j] (fun t => f (p.1,t))) p.2

def coef (j i : ℕ) : ℂ := (Complex.I ^ j)⁻¹ * (j.choose i : ℂ) * Complex.I^(j-i)

theorem coef_zero (j : ℕ) : coef j 0 = 1 := by
  simp [coef,Complex.I_ne_zero]

theorem window_diff (n i : ℕ) : Differentiable ℝ (deriv^[i] (window n)) := by
  rw [← iteratedDeriv_eq_iterate]
  exact (contDiff_infty.mp (window_smooth n) (i+1)).differentiable_iteratedDeriv i
    (by exact_mod_cast Nat.lt_succ_self i)

variable {ν : Measure ℝ} {T : ℝ} (d : Gaussian.Data (E →ᵇ ℂ) ν T)

theorem expansion (j : ℕ) (v : Bool) (hf : Transport.Test (O ×ˢ univ) f) (n : ℕ) (p : E × ℝ) :
    freqBlock j v (probe f n) p * d.K p.2 p.1 =
      ∑ i ∈ Finset.range (j+1), coef j i * winPair d (timeBlock (j-i) v f) i n p := by
  have h := slice_test hf p.1
  have he : (fun t => probe f n (p.1,t)) =
      fun t => window n t * Gaussian.test (fun l => f (p.1,l)) t := rfl
  rw [freqBlock,he,leibniz j (window_diff n) (fun i => moment_diff i h),
    Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hm (k) : (deriv^[k] (Gaussian.test fun t => f (p.1,t))) p.2 =
      Complex.I^k * hat (timeMonomial k f) p.1 p.2 := moment k h p.2
  have hp (k) : onTest d (timeBlock k v f) p =
      factor v p.2 * hat (timeMonomial k f) p.1 p.2 * d.K p.2 p.1 :=
    congrArg (· * d.K p.2 p.1) (timeBlock_hat k v hf p.1 p.2)
  rw [hm,coef,winPair,hp]
  ring

end
end OnePatch.Physical.Geometry.Frequency

