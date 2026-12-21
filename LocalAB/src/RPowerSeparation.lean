import RPowerEnergy
import RPowerBound
/-! Off-diagonal estimate before applying the inverse formula. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5200

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
variable {Ψ : ℝ → Type*}

variable {U : (Family E Ψ)ˣ} {w : Setting Ψ}

theorem Separator.separate (h : Separator U w)
    (R : Family E Ψ) (a : ℝ) (hr : ∀ v, ‖action w R v‖ ≤ ‖v‖)
    (he : ∀ v, action w R (action w (↑U : Family E Ψ) v) =
      Real.exp (a * s w) • action w R v)
    (v : Test E) (hv : action w (↑U : Family E Ψ) v = v) (l : ℕ) :
    ‖action w R (action w (Binv E Ψ ^ l) v)‖ ≤
      Real.exp (-a * s w) * (2 / (s w)^2) ^ l * ‖v‖ := by
  refine resolvent_local w U h.coercive a (fun y => ‖action w R y‖) ?_ l v hv
  intro y
  have hh := hr (action w (↑U : Family E Ψ) y)
  rw [he, norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le] at hh
  exact hh

theorem Separator.of_uniform
    (hc : expOp E Ψ * ↑U = ↑U * expOp E Ψ)
    (hs : ∀ i : Index E, star (shiftDir U i) = shiftDir U i)
    {a G : ℝ} (small : 4 * (Module.finrank ℝ E : ℝ) * (a * G)^2 ≤ 1)
    (hg : ∀ i : Index E, ∀ v, ‖action w (shiftDir U i) v‖ ≤ a * G * s w * ‖v‖) :
    Separator U w := by
  refine ⟨hc,hs,fun v => ?_⟩
  have ht := Finset.sum_le_sum (s := Finset.univ)
    (fun (i : Index E) _ => pow_le_pow_left₀ (norm_nonneg _) (hg i v) 2)
  simp only [Finset.sum_const, nsmul_eq_mul,Finset.card_univ,Index,Fintype.card_fin] at ht
  refine (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right small (mul_nonneg (sq_nonneg (s w)) (sq_nonneg ‖v‖))]

theorem Separator.power (h : Separator U w) (l : ℕ) (v : Test E) :
    ‖action w (↑U : Family E Ψ) (action w (Binv E Ψ ^ l) v)‖ ≤
      (2 / s w ^ 2)^l * ‖action w (↑U : Family E Ψ) v‖ :=
  resolvent_shifted_power w U h.coercive l v

theorem Separator.localized (h : Separator U w) (R : Family E Ψ) (a : ℝ)
    (hr : ∀ y, ‖action w R y‖ ≤ Real.exp (-(a*s w)) * ‖action w (↑U : Family E Ψ) y‖)
    (v : Test E) (hv : action w (↑U : Family E Ψ) v = v) (l : ℕ) :
    ‖action w R (action w (Binv E Ψ ^ l) v)‖ ≤
      Real.exp (-a * s w) * (2 / (s w)^2) ^ l * ‖v‖ := by
  refine (hr _).trans ((mul_le_mul_of_nonneg_left (h.power l v) (Real.exp_pos _).le).trans_eq ?_)
  rw [hv,neg_mul,mul_assoc]

end
end OnePatch.Angular.Calculus.Realization
