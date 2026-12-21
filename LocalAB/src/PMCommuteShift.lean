import PMCommuteDeriv

/-! The change in a base directional derivative under conjugation by the
physical exponential is the corresponding derivative of the phase times N. -/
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


variable {w : Setting Ψ} {p : ℝ × E → E → ℝ}

theorem Multiplies.base_shift (h : Multiplies w U p)
    (hp : ∀ t q, Differentiable ℝ (fun x => p (t,x) q)) (i : Index E) :
    ScalarAction w (conjugate U (dirs xiProj i) - dirs xiProj i)
      (fun y q => w.N * fderiv ℝ (fun x => p (y.1,x) q) y.2 (stdOrthonormalBasis ℝ E i)) := by
  let b := stdOrthonormalBasis ℝ E i
  let d := dirs xiProj i (Ψ := Ψ)
  have hh : (conjugate U d - d) * U.val = U.val * d - d * U.val := by
    rw [sub_mul,push]
  intro u y q
  let v := action w U.inv u
  have hu : action w U.val v = u := by
    change action w (U.val * U.inv) u = u
    rw [U.val_inv,map_one]
    rfl
  have ht := derivative_along (hp y.1 q y.2) b
  have ha := (((ht.const_mul (w.N:ℝ)).exp).ofReal_comp).mul (physical_base w i v y.1 y.2 q)
  have hd := physical_base w i (action w U.val v) y.1 y.2 q
  simp_rw [h v,attenuate] at hd
  have hs := hd.unique ha
  simp only [zero_smul,add_zero,Complex.ofReal_mul] at hs
  rw [← hu]
  change physical (action w ((conjugate U d - d) * U.val) v) y q = _
  rw [hh,map_sub]
  change physical (action w U.val (action w d v) - action w d (action w U.val v)) y q = _
  rw [physical_sub,Pi.sub_apply,Pi.sub_apply,h,h,attenuate,attenuate,sub_eq_add_neg]
  dsimp only [d,b] at hs ⊢
  rw [hs,Complex.ofReal_mul]
  ring

end
end OnePatch.Angular.Calculus.Realization
