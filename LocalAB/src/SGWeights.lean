import SGHalf
import Mathlib.Analysis.Calculus.SmoothSeries

namespace OnePatch.Physical.Geometry.Contour.Glancing
open Set Filter Topology Function
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6800

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

structure Weights where
  a : ℕ → ℝ
  w : ℕ → ℝ
  neg : ∀ i, w i < 0
  conv : ∀ k : ℕ, Summable fun i => a i * w i ^ k
  moment : ∀ k : ℕ, ∑' i, a i * w i ^ k = 1

namespace Weights
variable (A : Weights)

def coeff (k i : ℕ) := A.a i * A.w i ^ k
def stretch (i : ℕ) : (ℝ × E) →L[ℝ] ℝ × E :=
  (A.w i • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)

def series (k : ℕ) (f : ℝ × E → Y) (z : ℝ × E) : Y :=
  ∑' i, A.coeff k i • f (squareRoot (A.stretch i z))

def extend (k : ℕ) (f : ℝ × E → Y) (z : ℝ × E) : Y :=
  if 0 ≤ z.1 then f (squareRoot z) else A.series k f z

variable {f : ℝ × E → Y}

omit [CompleteSpace Y] in
theorem series_zero (k : ℕ) (f : ℝ × E → Y) {z : ℝ × E} (h : z.1 = 0) :
    A.series k f z = f (squareRoot z) := by
  have he (i : ℕ) : A.stretch i z = z :=
    Prod.ext (show A.w i * z.1 = z.1 by rw [h,mul_zero]) rfl
  simp only [series,he,coeff,(A.conv k).tsum_smul_const,A.moment,one_smul]

omit [CompleteSpace Y] in
theorem on_left (k : ℕ) (f : ℝ × E → Y) {z : ℝ × E} (h : z.1 ≤ 0) :
    A.extend k f z = A.series k f z := by
  unfold extend
  split
  · next he => exact (A.series_zero k f (le_antisymm h he)).symm
  · rfl

omit [CompleteSpace Y] in
theorem uniform (k : ℕ) (hf : Continuous f) (hk : HasCompactSupport f) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ i (z : ℝ × E),
      ‖A.coeff k i • f (squareRoot (A.stretch i z))‖ ≤ u i := by
  obtain ⟨C,hC⟩ := hf.bounded_above_of_compact_support hk
  refine ⟨_,(A.conv k).norm.mul_right C,?_⟩
  intro i z
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

theorem converges (k : ℕ) (hf : Continuous f) (hk : HasCompactSupport f) (z : ℝ × E) :
    Summable (fun i => A.coeff k i • f (squareRoot (A.stretch i z))) := by
  obtain ⟨u,hu,h⟩ := A.uniform k hf hk
  exact Summable.of_norm_bounded u hu (fun i => h i z)

theorem cont (k : ℕ) (hf : Continuous f) (hk : HasCompactSupport f) :
    Continuous (A.series k f) := by
  obtain ⟨u,hu,h⟩ := A.uniform k hf hk
  exact continuous_tsum (fun i =>
    continuous_const.smul (hf.comp (root_continuous.comp (A.stretch i).continuous))) hu h

end Weights

end
end OnePatch.Physical.Geometry.Contour.Glancing
