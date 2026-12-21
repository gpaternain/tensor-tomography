import KFluxCore
import KPair
import BRFluxMeasure
import BRBall

/-! Integration by parts for symmetric tensors of every positive rank. -/
namespace OnePatch.AllRanks
open Set MeasureTheory Filter Topology Metric
open OnePatch.RankTwo (Frame coordDiv densityMeasure density_rule ball_flux)
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 170000

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {k : ℕ} {d : E → ℝ} {f : E → E [×(k+1)]→L[ℝ] ℝ} {g : Frame E} {O : Set E}

theorem flux_divergence (hd : ContDiff ℝ ∞ d) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x ∈ O, Polarization.Symmetric (f x)) (hσ : ContDiff ℝ ∞ g.σ)
    {a : E → E [×k]→L[ℝ] ℝ} (ha : ContDiff ℝ ∞ a)
    (sol : Solenoidal e d g f O) {x : E} (hx : x ∈ O) :
    coordDiv e (flux e d g f a) x = d x * pair e.toBasis (f x) (Covariant.ds g a x) := by
  rw [pair_ds e.toBasis g a x (hs x hx)]
  exact flux_formula e hd hf hσ ha sol hx

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem weak_ball_density (hp : ∀ x ∈ ball (0:E) 1, 0 < d x)
    (hd : ContDiff ℝ ∞ d) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x ∈ ball (0:E) 1, Polarization.Symmetric (f x))
    (hσ : ContDiff ℝ ∞ g.σ) (sol : Solenoidal e d g f (ball (0:E) 1)) :
    ∀ a : E → E [×k]→L[ℝ] ℝ, ContDiff ℝ ∞ a → (∀ x ∈ sphere (0:E) 1, a x = 0) →
      (∫ x : ball (0:E) 1, pair e.toBasis (f x.val) (Covariant.ds g a x.val)
        ∂densityMeasure μ (ball (0:E) 1) d) = 0 := by
  intro a ha hb
  let b := fun x => pair e.toBasis (f x) (Covariant.ds g a x)
  have hbd : ∀ x ∈ sphere (0:E) 1, flux e d g f a x = 0 := by
    intro x hx
    simp only [flux,hb x hx,ContinuousMultilinearMap.zero_apply,zero_smul,Finset.sum_const_zero]
  rw [density_rule μ isOpen_ball.measurableSet hd.continuous hp b]
  have hEq : EqOn (fun x => d x * b x) (coordDiv e (flux e d g f a)) (ball (0:E) 1) :=
    fun _ hx => (flux_divergence e hd hf hs hσ ha sol hx).symm
  rw [setIntegral_congr_fun isOpen_ball.measurableSet hEq]
  exact ball_flux μ e (smooth_flux e hd hf hσ ha) hbd

end
end OnePatch.AllRanks
