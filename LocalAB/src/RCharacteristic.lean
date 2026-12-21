import RDrift
import RAction
import FlowSpectrum

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*}

def ray (z : Phase E) (r : ℝ) : Phase E := (z.1+r,z.2.1,z.2.2 - r • z.2.1)

omit [FiniteDimensional ℝ E] [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem ray_zero (z : Phase E) : ray z 0 = z := by simp [ray]

omit [FiniteDimensional ℝ E] [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem ray_diff (z : Phase E) : HasDerivAt (ray z) (driftDir z) 0 := by
  have hd := hasDerivAt_id' (0 : ℝ)
  simpa only [ray,driftDir,one_smul,zero_sub] using
    (hd.const_add z.1).prodMk ((hasDerivAt_const (0:ℝ) z.2.1).prodMk
      ((hasDerivAt_const (0:ℝ) z.2.2).sub (hd.smul_const z.2.1)))

def principalSymbol (w : Setting Ψ) (z : Phase E) :=
  -(mm w z * (timeFactor z.1 * (2*z.1*‖z.2.2‖^2 - 2*⟪z.2.2,z.2.1⟫)) * (bb w z)⁻¹)

variable (E Ψ) in
def transport : Family E Ψ := fun _ => generator E

theorem transport_star : star (transport E Ψ) = -transport E Ψ :=
  funext fun _ => generator_star

theorem ray_mult {S : Family E Ψ} (h : Acts S principalSymbol)
    (w : Setting Ψ) (v : Test E) (z : Phase E) :
    ∀ᶠ r in 𝓝 (0:ℝ), rep (action w S v) (ray z r) =
      symbolAlong w.N (s w) (gap w) (time z) z.2.2 z.2.1 r • rep v (ray z r) := by
  have lim : Tendsto (ray z) (𝓝 0) (𝓝 z) := by
    simpa only [ray_zero] using (ray_diff z).continuousAt.tendsto
  rcases lt_or_ge |z.1| (1/4) with hz|hz
  · filter_upwards [lim.eventually (show ∀ᶠ y : Phase E in 𝓝 z, |y.1| < 1/4 from
      (continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hz)))] with r hr
    rw [h w v _,principalSymbol,mm,bb,timeFactor_eq hr.le,time,if_pos hz.le]
    rfl
  · filter_upwards [lim.eventually (inside v z hz)] with r hr
    rw [h w v _,hr,smul_zero,smul_zero]

def makeFlow {S : Family E Ψ} (h : Acts S principalSymbol) (w : Setting Ψ) :
    Flow (fourier E Ψ) action w (transport E Ψ) S where
  N := w.N
  s := s w
  κ := gap w
  hs := zero_lt_one.trans_le (s_one w)
  hk := gap_nonneg w
  params _ := ⟨rfl,rfl,rfl⟩
  curve v z r := rep v (ray z r)
  origin v z := by rw [ray_zero]; rfl
  move v z := by
    change HasDerivAt (fun r => rep v (ray z r)) (rep (applyOp (generator E) v) z) 0
    rw [rep_generator]
    exact (rep v).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (ray_diff z) (ray_zero z).symm
  mult := ray_mult h w

end
end OnePatch.Angular.Calculus.Realization
