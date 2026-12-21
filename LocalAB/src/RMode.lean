import RSlab
import RWindow
import RReciprocal
import ScaleWeightSetting

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ψ : ℝ → Type*} (w : Setting Ψ)

def s := w.A * (w.N:ℝ)
def gap := ((16:ℝ)^2 - 1) * (s w)^2
theorem s_one : 1 ≤ s w := (w.mode 0 (by norm_num) (0:ℝ) (0:ℝ)).s_ge
theorem gap_nonneg : 0 ≤ gap w := mul_nonneg (by norm_num) (sq_nonneg _)

def time (z : Phase E) := if |z.1| ≤ 1/4 then z.1 else (0:ℝ)
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem time_le (z : Phase E) : |time z| ≤ 1/4 := by
  unfold time
  split
  · assumption
  · norm_num

def modeAt (z : Phase E) := w.mode (time z) (time_le z) z.2.2 z.2.1
def bb (z : Phase E) := s w ^ 2 + timeFactor z.1 * ‖z.2.2‖^2
def tt (z : Phase E) := bb w z + gap w
def mm (z : Phase E) := M w.N (gap w) (bb w z)
def ll (z : Phase E) := s w ^ 2 + ‖z.2.2‖^2
def jj (z : Phase E) := 1 + ‖z.2.1‖^2 / ll w z

section Lower
omit [InnerProductSpace ℝ E]
theorem bb_ge (z : Phase E) : 1 ≤ bb w z :=
  (one_le_pow₀ (s_one w)).trans (le_add_of_nonneg_right
    (mul_nonneg (timeFactor_nonneg _) (sq_nonneg _)))
theorem tt_ge (z : Phase E) : 1 ≤ tt w z :=
  (bb_ge w z).trans (le_add_of_nonneg_right (gap_nonneg w))
theorem mm_ge (z : Phase E) : 1 ≤ mm w z :=
  le_trans (by norm_num : (1:ℝ) ≤ 8)
    (M_bounds w.N (gap_nonneg w) (zero_lt_one.trans_le (bb_ge w z))).1
theorem ll_ge (z : Phase E) : 1 ≤ ll w z :=
  (one_le_pow₀ (s_one w)).trans (le_add_of_nonneg_right (sq_nonneg _))
theorem jj_ge (z : Phase E) : 1 ≤ jj w z :=
  le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (zero_le_one.trans (ll_ge w z)))

end Lower

def timeProj : Phase E →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (E × E)
def xiProj : Phase E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))
def etaProj : Phase E →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))

theorem temp_normSq (L : Phase E →L[ℝ] E) :
    HasTemperateGrowth (fun z => ‖L z‖^2) := by
  simp_rw [← real_inner_self_eq_norm_sq]
  exact temp_bilin L.hasTemperateGrowth L.hasTemperateGrowth (innerSL ℝ)

theorem bb_temp : HasTemperateGrowth (bb w (E := E)) :=
  temp_add (HasTemperateGrowth.const _) (temp_mul (timeFactor_temp (timeProj (E := E))) (temp_normSq (etaProj (E := E))))
theorem tt_temp : HasTemperateGrowth (tt w (E := E)) :=
  temp_add (bb_temp w) (HasTemperateGrowth.const _)
theorem mm_temp : HasTemperateGrowth (mm w (E := E)) := by
  unfold mm M
  simp_rw [div_eq_mul_inv]
  exact temp_add (HasTemperateGrowth.const _) (temp_mul (HasTemperateGrowth.const _)
    (temp_inv (tt_temp w) (tt_ge w)))
theorem ll_temp : HasTemperateGrowth (ll w (E := E)) :=
  temp_add (HasTemperateGrowth.const _) (temp_normSq etaProj)
theorem jj_temp : HasTemperateGrowth (jj w (E := E)) := by
  unfold jj
  simp_rw [div_eq_mul_inv]
  exact temp_add (HasTemperateGrowth.const _) (temp_mul (temp_normSq xiProj)
    (temp_inv (ll_temp w) (ll_ge w)))

omit [InnerProductSpace ℝ E]
theorem bb_eq (z : Phase E) (h : |z.1| ≤ 1/4) : bb w z = (modeAt w z).B := by
  simp only [bb,timeFactor_eq h,Mode.B,modeAt,Setting.mode,time,if_pos h,slopeB,s]

theorem ll_eq (z : Phase E) : ll w z = (modeAt w z).freq^2 :=
  (Mode.freq_sq (modeAt w z)).symm
theorem jj_eq (z : Phase E) : jj w z = (modeAt w z).bracket^2 := by
  rw [jj,ll_eq,Mode.bracket_sq,div_pow]
  rfl
theorem mm_eq (z : Phase E) (h : |z.1| ≤ 1/4) : mm w z = (modeAt w z).mass := by
  rw [mm,bb_eq w z h]
  rfl

end
end OnePatch.Angular.Calculus.Realization
