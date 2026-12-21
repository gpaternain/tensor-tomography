import PolyField
import DerivativeParts

namespace OnePatch.Physical.Geometry.Frequency
open MeasureTheory Filter Set Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {O : Set E} {f : E × ℝ → ℂ}

def radialPower (j : ℕ) (u : E × ℝ → ℂ) (p : E × ℝ) :=
  Complex.I ^ j * radial j u p

def multiplyFreq (u : E × ℝ → ℂ) (p : E × ℝ) :=
  Complex.I * (p.2:ℂ) * u p

theorem multiplyFreq_smooth {u : E × ℝ → ℂ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (multiplyFreq u) :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).mul hu

namespace Monomial
variable {u : E × ℝ → ℂ}

def strong (a : Monomial E) (u : E × ℝ → ℂ) (p : E × ℝ) :=
  match a with
  | .horizontal j v c _ => (c p.1:ℂ) * fderiv ℝ (radialPower j u) p (v,0)
  | .vertical j c _ => (c p.1:ℂ) * radialPower j (multiplyFreq u) p
  | .source j c _ => c p.1 * radialPower j u p

theorem strong_smooth (a : Monomial E) (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (a.strong u) := by
  cases a with
  | horizontal j v c hc =>
    exact ((hc.comp contDiff_fst).continuousLinearMap_comp Complex.ofRealCLM).mul
      (Concrete.partial_smooth (radial_smooth hu j) (v,0))
  | vertical j c hc =>
    exact ((hc.comp contDiff_fst).continuousLinearMap_comp Complex.ofRealCLM).mul
      (radial_smooth (multiplyFreq_smooth hu) j)
  | source j c hc => exact (hc.comp contDiff_fst).mul (radial_smooth hu j)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (m : Measure E) [m.IsAddHaarMeasure]



theorem duality (a : Monomial E) (ho : IsOpen O) (hf : Transport.Test (O ×ˢ univ) f)
    (hu : ContDiff ℝ ∞ u) :
    (∫ p, (a.term O).frequency f p * u p ∂((m.restrict O).prod volume)) =
      ∫ p, f p * (-a.strong u p) ∂((m.restrict O).prod volume) := by
  cases a with
  | horizontal j v c hc =>
    let g := fun p : E × ℝ => (c p.1:ℂ) * f p
    have hg : Transport.Test (O ×ˢ univ) g :=
      hf.mul ((hc.comp contDiff_fst).continuousLinearMap_comp Complex.ofRealCLM)
    have h := radial_parts m ho (test_dv hg (v,0)) hu j
    change (∫ p, (1:ℂ) * (Complex.I ^ j)⁻¹ *
      radial j (fun x => fderiv ℝ g x (v,0)) p * u p ∂((m.restrict O).prod volume)) = _
    simp only [one_mul,radial]
    rw [h,parts m ho hg (radial_smooth hu j) (v,0)]
    exact integral_congr_ae (Eventually.of_forall fun p => by
      change (c p.1:ℂ) * f p * (-fderiv ℝ (radialPower j u) p (v,0)) =
        f p * (-((c p.1:ℂ) * fderiv ℝ (radialPower j u) p (v,0)))
      ring)
  | vertical j c hc =>
    let g := fun p : E × ℝ => (c p.1:ℂ) * f p
    have hg : Transport.Test (O ×ˢ univ) g :=
      hf.mul ((hc.comp contDiff_fst).continuousLinearMap_comp Complex.ofRealCLM)
    have h := radial_parts m ho hg (multiplyFreq_smooth hu) j
    have h' := congrArg Neg.neg h
    rw [← integral_neg,← integral_neg] at h'
    refine Eq.trans ?_ (h'.trans ?_)
    · apply integral_congr_ae
      refine Eventually.of_forall fun p => ?_
      change -(Complex.I * (p.2:ℂ)) * (Complex.I^j)⁻¹ * radial j g p * u p =
        -((Complex.I^j)⁻¹ * radial j g p * multiplyFreq u p)
      unfold multiplyFreq
      ring
    · apply integral_congr_ae
      refine Eventually.of_forall fun p => ?_
      change -((c p.1:ℂ) * f p * radialPower j (multiplyFreq u) p) =
        f p * (-((c p.1:ℂ) * radialPower j (multiplyFreq u) p))
      ring
  | source j c hc =>
    let g := fun p : E × ℝ => -c p.1 * f p
    have hg : Transport.Test (O ×ˢ univ) g := hf.mul (hc.neg.comp contDiff_fst)
    change (∫ p, (1:ℂ) * (Complex.I ^ j)⁻¹ * radial j g p * u p ∂((m.restrict O).prod volume)) = _
    simp only [one_mul,radial]
    rw [radial_parts m ho hg hu j]
    exact integral_congr_ae (Eventually.of_forall fun p => by
      change -c p.1 * f p * radialPower j u p = f p * (-(c p.1 * radialPower j u p))
      ring)

end Monomial

end
end OnePatch.Physical.Geometry.Frequency

