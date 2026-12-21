import FRate
open Real

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

open OnePatch.Packets
set_option maxRecDepth 6500
set_option maxHeartbeats 4500000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
variable {Ψ : ℝ → Type*}
    {U : (Family E Ψ)ˣ} {P F χ D : Family E Ψ}


def upper (A : ℝ) (v : Test E) := ‖times (profile_temp A) v‖

def localCost (A : ℝ) (v : Test E) (K C : ℝ) :=
  K * localPrice A + (upper A v + K*(A^2+2*C)^8) * ((2:ℝ)^16 * (Nat.factorial 16 : ℝ))

/-- All three constants must be fixed as N varies. The cut test may vary. -/
structure LocalInput (w : Setting Ψ) (v : Test E) (K C c : ℝ)
    (R : Test E → ℝ) where
  near : Test E
  bounds : LaplacianBounds w near K C
  large : 2*C ≤ w.A^2
  loss : 24 ≤ c*w.A
  J : (Family E Ψ)ˣ
  sep : Separator J w
  sub : ∀ x y, R (x+y) ≤ R x + R y
  norm : ∀ y, R y ≤ ‖y‖
  weight : ∀ y, exp (c*s w)*R y ≤ ‖action w (J.val : Family E Ψ) y‖
  fixes : action w (J.val : Family E Ψ) (action w ((baseB E Ψ)^8) (v-near)) =
    action w ((baseB E Ψ)^8) (v-near)

variable {w : Setting Ψ} {v : Test E} {K C c : ℝ} {R : Test E → ℝ}

theorem LocalInput.positive (h : LocalInput w v K C c R) : 0 ≤ localCost w.A v K C := by
  have hk := h.bounds.pref
  unfold localCost localPrice upper
  positivity

theorem LocalInput.bound (h : LocalInput w v K C c R) :
    R (action w (filterOp E Ψ) v) ≤ localCost w.A v K C * (1/4)^w.N :=
  h.sep.local_decay v h.bounds h.large h.loss R h.sub h.norm h.weight h.fixes

theorem filter_tail (w : Setting Ψ) (v : Test E) :
    exp (-10*w.N)*‖action w (filterOp E Ψ) v‖ ≤
      upper w.A v * price 16 * (1/3)^w.N := by
  have he : ‖action w (filterOp E Ψ) v‖ ≤ upper w.A v * (w.N:ℝ)^16 := by
    unfold upper
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, ← pow_mul]
    exact filter_total w v
  refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_
  rw [mul_left_comm, mul_assoc (upper w.A v)]
  exact mul_le_mul_of_nonneg_left (tail_price _) (norm_nonneg _)

end
end OnePatch.Angular.Calculus.Realization
