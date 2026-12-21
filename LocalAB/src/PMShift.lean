import PMClass
import PMWeightPatch
import PMCommuteShift
import PMCommuteTime
import PMCommuteDeriv
import MDShift
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6200
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] {Ψ : ℝ → Type*}
variable {P Q : Family E Ψ} {U : (Family E Ψ)ˣ} {w : Setting Ψ}

omit [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] [FiniteDimensional ℝ E] in
theorem CompactPhase.unpacked {a : ℝ × E → E → ℝ} (ha : CompactPhase a) :
    ContDiff ℝ ∞ (uncurry a) ∧ ∃ c : ℝ, HasCompactSupport (fun z : (ℝ × E) × E => a z.1 z.2 - c) := by
  obtain ⟨c,hc⟩ := ha.background
  exact ⟨ha.smooth.comp ((contDiff_fst.fst).prodMk (contDiff_fst.snd.prodMk contDiff_snd)),
    c,hc.comp_homeomorph (Homeomorph.prodAssoc ℝ E E)⟩

theorem physical_shift {p : ∀ ε, Ψ ε → ℝ × E → E → ℝ}
    (hp : ∀ ε ψ, CompactPhase (p ε ψ))
    (hU : ∀ w : Setting Ψ, Multiplies w U (p w.radius w.weight)) :
    Shift (physicalCoefficients E Ψ) (conjugate U) := by
  apply Multiplies.shift (p := fun w => p w.radius w.weight) hU
  · intro i
    apply PhaseTerm.coeff
    refine ⟨fun ε ψ z => fderiv ℝ (p ε ψ z.1) z.2 (stdOrthonormalBasis ℝ E i),?_,?_⟩
    · intro ε ψ
      obtain ⟨hs,c,hc⟩ := (hp ε ψ).unpacked
      simpa only [uncurry,neg_neg] using
        (JetCompact.dq_of_constant (a := uncurry (p ε ψ)) hs hc (stdOrthonormalBasis ℝ E i)).neg
    · intro w v y q
      have H := (hU w).shift_formula (hp w.radius w.weight).hasDeriv i v y q
      rw [show ⟪slopeGradient (p w.radius w.weight) y q,stdOrthonormalBasis ℝ E i⟫ =
        fderiv ℝ (p w.radius w.weight y) q (stdOrthonormalBasis ℝ E i) from
          DFunLike.congr_fun (slopeGradient_eq y q) _] at H
      exact H
  · intro i
    apply PhaseTerm.coeff
    refine ⟨fun ε ψ z => fderiv ℝ (fun x => p ε ψ (z.1.1,x) z.2) z.1.2
      (stdOrthonormalBasis ℝ E i),?_,?_⟩
    · intro ε ψ
      obtain ⟨hs,c,hc⟩ := (hp ε ψ).unpacked
      simpa only [uncurry,neg_neg] using
        (JetCompact.dx_of_constant (a := uncurry (p ε ψ)) hs hc (stdOrthonormalBasis ℝ E i)).neg
    · intro w
      exact (hU w).base_shift (x_smooth (a := uncurry (p w.radius w.weight))
        (hp w.radius w.weight).unpacked.1) i

end
end OnePatch.Angular.Calculus.Realization
