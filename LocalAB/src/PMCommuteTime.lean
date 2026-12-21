import PMCommuteBase

/-! Time-only spectral multiplication is literal physical multiplication.
For both directions of a conjugation we can therefore fix every time multiplier. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 7000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*} {P Q : Family E Ψ} {U : (Family E Ψ)ˣ}


theorem Acts.physical_time {a : Setting Ψ → ℝ → ℝ} (h : Acts P (fun w z => a w z.1))
    (w : Setting Ψ) : ScalarAction w P (fun y _ => a w y.1) := by
  intro v y q
  have he : basePhysical (action w P v) y = fun η => (a w y.1 : ℂ) * basePhysical v y η :=
    funext (Acts.base_spectrum (b := fun w t _ => a w t) h w v y)
  rw [physical,he,synthesis_const,physical,mul_left_comm]

theorem physical_clock (w : Setting Ψ) :
    ScalarAction w (clockOp E Ψ) (fun y _ => y.1) :=
  Acts.physical_time (a := fun _ t => t) clock_acts w

theorem physical_exp (w : Setting Ψ) :
    ScalarAction w (expOp E Ψ) (fun y _ => timeFactor y.1) :=
  Acts.physical_time (a := fun _ => timeFactor) exp_acts w

theorem physical_constant (k : Setting Ψ → ℝ) (w : Setting Ψ) :
    ScalarAction w (constantFamily k : Family E Ψ) (fun _ _ => k w) :=
  Acts.physical_time (a := fun w _ => k w) (constant_acts k) w

variable {p : Setting Ψ → ℝ × E → E → ℝ}

theorem Multiplies.commute_clock (hU : ∀ w, Multiplies w U (p w)) :
    clockOp E Ψ * ↑U = ↑U * clockOp E Ψ :=
  ScalarAction.commute_weight physical_clock hU

theorem Multiplies.commute_expOp (hU : ∀ w, Multiplies w U (p w)) :
    expOp E Ψ * ↑U = ↑U * expOp E Ψ :=
  ScalarAction.commute_weight physical_exp hU

theorem Multiplies.commute_constant (hU : ∀ w, Multiplies w U (p w)) (k : Setting Ψ → ℝ) :
    (constantFamily k : Family E Ψ) * U.val = U.val * (constantFamily k : Family E Ψ) :=
  ScalarAction.commute_weight (a := fun w _ _ => k w) (Q := constantFamily k) (physical_constant k) hU

theorem Multiplies.shift {C : Coefficients E Ψ} (hU : ∀ w, Multiplies w U (p w))
    (hq : ∀ i : Index E, C.has 1 1 (conjugate U (dirs etaProj i) - dirs etaProj i))
    (hx : ∀ i : Index E, C.has 1 1 (conjugate U (dirs xiProj i) - dirs xiProj i)) :
    Shift C (conjugate U) :=
  ⟨fix U _ (Multiplies.commute_clock hU),
   fix U _ (Multiplies.commute_expOp hU),
   fun k => fix U _ (Multiplies.commute_constant hU k), hq, hx⟩

end
end OnePatch.Angular.Calculus.Realization
