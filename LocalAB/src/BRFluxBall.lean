import BRFluxPoint
import BRFluxMeasure
import BRBall

/-! Integration by parts for a symmetric solenoidal tensor in a global
orthonormal frame on the unit ball. -/
namespace OnePatch.RankTwo
open Set MeasureTheory Filter Topology Ray
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

variable {E Q ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {d : E → ℝ} {f : E → Tensor E} {g : Frame E} {a : E → Form E} {O : Set E}

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {γ : Family E Q}

theorem weak_ball_density (hp : ∀ x ∈ Metric.ball (0:E) 1, 0 < d x)
    (hd : ContDiff ℝ ∞ d) (hf : ContDiff ℝ ∞ f) (hs : Symmetric f)
    (hσ : ContDiff ℝ ∞ g.σ) (bd : ∀ x ∈ Metric.sphere (0:E) 1, x ∈ γ.bd)
    (sol : Solenoidal e d g f (Metric.ball (0:E) 1)) :
    Weak e.toBasis (densityMeasure μ (Metric.ball (0:E) 1) d) γ g f := by
  intro a ha hb
  let b := fun x => ∑ i, ∑ j, pair (f x) (e i) (e j) * sym g a x (e i) (e j)
  change (∫ x : Metric.ball (0:E) 1, b x.val ∂densityMeasure μ (Metric.ball (0:E) 1) d) = 0
  have hbd : ∀ x ∈ Metric.sphere (0:E) 1, flux e d g f a x = 0 := by
    intro x hx
    simp only [flux,hb x (bd x hx),ContinuousLinearMap.zero_apply,zero_smul,Finset.sum_const_zero]
  rw [density_rule μ Metric.isOpen_ball.measurableSet hd.continuous hp b]
  have hEq : EqOn (fun x => d x * b x) (coordDiv e (flux e d g f a)) (Metric.ball (0:E) 1) :=
    fun _ hx => (flux_divergence e hd hf hs hσ ha sol hx).symm
  rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet hEq]
  exact ball_flux μ e (smooth_flux e hd hf hσ ha) hbd


end
end OnePatch.RankTwo
