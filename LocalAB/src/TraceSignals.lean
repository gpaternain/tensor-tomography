import DirectionTrace
import TraceGrowth
import ShellCover

namespace OnePatch.Physical.Geometry.Contour
open Recenter Set MeasureTheory Boxes Topology Metric Laurent.Circle
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 140000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] {a c T : ℝ} {U : Site V → ℝ →ᵇ ℂ}

def dirY (V : Type*) [Zero V] : Site V := ((0,1,0),0)
def dirZ (e : ι → V) (j : ι) : Site V := ((0,0,e j),0)

def signals (ht : 0 < T) (e : ι → V) (hU : ContDiff ℝ ∞ U) (hs : HasCompactSupport U)
    (hz : ∀ x : Site V, x.1.1 < 0 → U x = 0) : Signals V where
  value := density T U
  dy := density T (direction U (dirY V))
  dz w := ∑ j, density T (direction U (dirZ e j)) w
  pos w := ⟨sq_nonneg _,sq_nonneg _,Finset.sum_nonneg (fun _ _ => sq_nonneg _)⟩
  zero w hw := by
    refine ⟨trace_zero ht hz w hw,trace_zero ht (direction_regular hU hs hz _).2.2 w hw,?_⟩
    exact Finset.sum_eq_zero fun j _ => trace_zero ht (direction_regular hU hs hz (dirZ e j)).2.2 w hw

theorem signals_growth (ht : 0 < T) (e : ι → V) (hU : ContDiff ℝ ∞ U)
    (hs : HasCompactSupport U) (hz : ∀ x : Site V, x.1.1 < 0 → U x = 0)
    (hc : c ≤ 1/20000000) (a : ℝ) :
    ∃ H : ℝ, CoreGrowth (signals ht e hU hs hz) a c H T := by
  have reg := direction_regular hU hs hz
  have dy := reg (dirY V)
  obtain ⟨C,hC⟩ := trace_growth (a := a) ht hc hU hs
  obtain ⟨D,hD⟩ := trace_growth (a := a) ht hc dy.1 dy.2.1
  have he (j : ι) := trace_growth (a := a) ht hc (reg (dirZ e j)).1 (reg (dirZ e j)).2.1
  choose A hA using he
  let H := Real.sqrt |max (max C D) (∑ j, A j)|
  have hl : max (max C D) (∑ j, A j) ≤ H^2 := by
    rw [show H^2 = _ from Real.sq_sqrt (abs_nonneg (max (max C D) (∑ j, A j)))]
    exact le_abs_self _
  refine ⟨H,fun _ => (density_cont ht hU).continuousOn,
    fun _ => (density_cont ht dy.1).continuousOn,?_,?_⟩
  · intro _
    exact (continuous_finset_sum _ (fun j _ => density_cont ht (reg (dirZ e j)).1)).continuousOn
  intro i x hx
  have hp := (Real.exp_pos (4*T*R i)).le
  refine ⟨(hC i x hx).trans (mul_le_mul_of_nonneg_right
    ((le_max_left C D).trans ((le_max_left _ _).trans hl)) hp),
    (hD i x hx).trans (mul_le_mul_of_nonneg_right
    ((le_max_right C D).trans ((le_max_left _ _).trans hl)) hp),?_⟩
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hA j i x hx)
  rw [← Finset.sum_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hl) hp)

end
end OnePatch.Physical.Geometry.Contour
