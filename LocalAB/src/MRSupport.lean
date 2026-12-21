import MRWeight
import MDOperators

/-! Geometric support conditions on the two polynomial patches. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Real OnePatch.Packets
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6500
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
variable {Ψ : ℝ → Type*} {C : Coefficients E Ψ}
    {U : (Family E Ψ)ˣ} {P F χ D : Family E Ψ}

variable {w : Setting Ψ} {J : (Family E Ψ)ˣ}
  {p j : ℝ × E → E → ℝ}

def ScalarAction (w : Setting Ψ) (Q : Family E Ψ) (a : ℝ × E → E → ℝ) : Prop :=
  ∀ v : Test E, ∀ y q, physical (action w Q v) y q = (a y q : ℂ) * physical v y q

theorem Multiplies.exterior (h : Multiplies w U p) {a : ℝ × E → E → ℝ}
    (ha : ScalarAction w χ a) (hχ : ∀ y q, a y q ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ y q, p y q ≠ -10 → a y q = 1) (v : Test E) :
    ‖action w (U.val : Family E Ψ) (action w (χ-1) v)‖ ≤ exp (-10*w.N)*‖v‖ := by
  apply (h.off _ ?_).trans
  · apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    refine le_trans ((physical_match _).compare (physical_match v) zero_le_one ?_) (one_mul _).le
    intro y q
    have eq : action w (χ-1) v = action w χ v - v := by rw [map_sub,map_one]; rfl
    rw [eq,physical_sub,Pi.sub_apply,Pi.sub_apply,ha v y q, ← sub_one_mul, norm_mul,
      ← Complex.ofReal_one, ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr (by
      constructor <;> linarith [(hχ y q).1,(hχ y q).2])) (norm_nonneg _)
  intro y q hy
  have eq : action w (χ-1) v = action w χ v - v := by rw [map_sub,map_one]; rfl
  rw [eq,physical_sub,Pi.sub_apply,Pi.sub_apply,ha v y q,hs y q hy,Complex.ofReal_one,
    one_mul,sub_self]

theorem Multiplies.transition (h : Multiplies w U p) (hj : Multiplies w J j)
    {d : ℝ × E → E → ℝ} {L : ℝ} (hl : 0 ≤ L) (hd : ScalarAction w D d)
    (hb : ∀ y q, |d y q| ≤ w.N * L)
    (hs : ∀ y q, d y q ≠ 0 → p y q ≤ j y q) (v : Test E) :
    ‖action w (U.val : Family E Ψ) (action w D v)‖ ≤
      w.N*L*‖action w (J.val : Family E Ψ) v‖ := by
  refine (physical_match _).compare (physical_match _) (by positivity) ?_
  intro y q
  rw [h _ y q, hj _ y q, attenuate, attenuate, hd v y q,norm_mul,norm_mul,norm_mul,
    Complex.norm_of_nonneg (exp_pos _).le,Complex.norm_of_nonneg (exp_pos _).le,
    Complex.norm_real,Real.norm_eq_abs,mul_left_comm]
  by_cases hy : d y q = 0
  · rw [hy, abs_zero, zero_mul]
    positivity
  exact mul_le_mul (hb y q) (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (hs y q hy) (by positivity))) (norm_nonneg _))
    (by positivity) (by positivity)

end
end OnePatch.Angular.Calculus.Realization
