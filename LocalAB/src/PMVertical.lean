import PMUnits
import RSlices
import ScaleWeightShift

/-! Gain of integral vertical orders for scalar multipliers. The factor
s^d is paid for on the output side by dropping d slope-frequency powers. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Real
open scoped RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6400

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*}

variable {P Q : Family E Ψ}

theorem physical_matched : (fourier E Ψ).Matched := fun _ _ => rfl

theorem constant_action (k : Setting Ψ → ℝ) (w : Setting Ψ) (v : Test E) :
    action w (constantFamily k) v = k w • v := by
  apply test_ext
  intro z
  rw [constant_acts k w v z,map_smul,SchwartzMap.smul_apply]

private theorem normalized_scale (Q : Family E Ψ) (d : ℕ) :
    (fourier E Ψ).Scaled action (fun w => (w.A*w.N)^d)
      (constantFamily (fun w => (s w ^ d)⁻¹) * Q) Q := by
  intro w v
  refine Eventually.of_forall fun z => ?_
  change ‖rep (action w Q v) z‖ ≤ s w ^ d *
    ‖rep (action w (constantFamily (fun w => (s w ^ d)⁻¹)) (action w Q v)) z‖
  have hs := zero_lt_one.trans_le (s_one w)
  rw [constant_action,map_smul,SchwartzMap.smul_apply,norm_smul,
    Real.norm_of_nonneg (by positivity),← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

theorem ScalarAction.reflect {w : Setting Ψ} {a : ℝ × E → E → ℝ}
    (h : ScalarAction w Q a) (v : Test E) (y : ℝ × E) (q : E) :
    reflectProfile (physical (action w Q v) y) q =
      (a y ((2 * π) • -q) : ℂ) * reflectProfile (physical v y) q := by
  unfold reflectProfile OnePatch.Leakage.rescale
  rw [h v,mul_left_comm]

/-- Physical multiplier estimate after dividing by s^d. The constant
part is independent of slope, and a single compact set supports the rest.
For each b,j only finitely many derivative estimates are used. -/
theorem ScalarAction.vertical {f : Setting Ψ → ℝ × E → E → ℝ}
    {c : Setting Ψ → ℝ × E → ℂ} {a : Setting Ψ → ℝ × E → E → ℂ}
    {d r : ℕ} {S : Set E}
    (hQ : ∀ w, ScalarAction w Q (f w))
    (he : ∀ w y q, (f w y ((2 * π) • -q) : ℂ) =
      ((s w ^ d : ℝ) : ℂ) * (c w y + a w y q))
    (hm : ∀ w, StronglyMeasurable (fun z : (ℝ × E) × E => c w z.1 + a w z.1 z.2))
    (hS : IsCompact S)
    (ha : ∀ m : ℕ, ∃ B : ℝ, ∀ᶠ w in Setting.tail Ψ, ∀ᵐ y ∂volume,
      ‖c w y‖ ≤ B * w.radius^r ∧ ContDiff ℝ ∞ (a w y) ∧ tsupport (a w y) ⊆ S ∧
      ∀ n ≤ m, ∀ q ∈ S, ‖iteratedFDeriv ℝ n (a w y) q‖ ≤ B * w.radius^r) :
    Vertical (scale E Ψ) d r Q := by
  refine FourierData.vertical_power (F := fourier E Ψ) (act := action) physical_matched
    d ?_ (normalized_scale Q d)
  let F := profileSlices Ψ (physical (E := E)) matches_physical physical_measurable physical_int
  refine F.coefficient (c := c) (a := a) ?_ hm hS ha
  intro w v y q
  let k := fun w : Setting Ψ => (s w ^ d)⁻¹
  have hh : ScalarAction w (constantFamily k * Q) (fun z x => k w * f w z x) := by
    intro u z x
    change physical (action w (constantFamily k) (action w Q u)) z x = _
    rw [constant_action,physical_smul,Pi.smul_apply,Pi.smul_apply,
      Complex.real_smul,hQ w,Complex.ofReal_mul,mul_assoc]
  change reflectProfile (physical (action w (constantFamily k * Q) v) y) q = _
  rw [hh.reflect,Complex.ofReal_mul,he,← mul_assoc,← Complex.ofReal_mul]
  have hs := zero_lt_one.trans_le (s_one w)
  unfold k
  rw [inv_mul_cancel₀ (by positivity),Complex.ofReal_one,one_mul,smul_eq_mul]

end
end OnePatch.Angular.Calculus.Realization
