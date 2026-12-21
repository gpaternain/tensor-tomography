import RatioScalarSlope
import RatioScalarChain

/-! Actual mixed derivatives of the §3 slope Fourier symbol, normalized
by the weight. Directions in this result are arbitrary and may coincide. -/
namespace OnePatch.Angular.Calculus
noncomputable section
set_option maxHeartbeats 1000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def slopeW (N : ℕ) (κ s t : ℝ) (x : E) := W N κ (slopeB s t x)
def slopeR (N : ℕ) (κ s t : ℝ) (x : E) := scalarRational N κ (slopeB s t x)

variable (N : ℕ) {κ s : ℝ} (t : ℝ)

theorem slopeW_first (hκ : 0 ≤ κ) (hs : 1 ≤ s) (x i : E) :
    lineDeriv ℝ (slopeW N κ s t) x i =
      slopeW N κ s t x * (slopeR N κ s t x).first (slopeD t x i) := by
  have h := scalar_weight_deriv N hκ (fun z => slopeB_pos hs t (x + z • i))
    (slope_first s t x i)
  simpa only [lineDeriv, slopeW, slopeR, zero_smul, add_zero] using h.deriv

theorem slopeW_second (hκ : 0 ≤ κ) (hs : 1 ≤ s) (x i j : E) :
    lineDeriv ℝ (fun y => lineDeriv ℝ (slopeW N κ s t) y i) x j =
      slopeW N κ s t x * (slopeR N κ s t x).second
        (slopeD t x i) (slopeD t x j) (slopeDD t i j) := by
  simp_rw [slopeW_first N t hκ hs]
  have h := scalar_weight_second N hκ (fun z => slopeB_pos hs t (x + z • j))
    (slope_first s t x j) (slope_second t x i j)
  simpa only [lineDeriv, slopeW, slopeR, zero_smul, add_zero] using h.deriv

theorem slopeW_third (hκ : 0 ≤ κ) (hs : 1 ≤ s) (x i j k : E) :
    lineDeriv ℝ (fun z => lineDeriv ℝ
      (fun y => lineDeriv ℝ (slopeW N κ s t) y i) z j) x k =
      slopeW N κ s t x * (slopeR N κ s t x).third
        (slopeD t x i) (slopeD t x j) (slopeD t x k)
        (slopeDD t i j) (slopeDD t i k) (slopeDD t j k) := by
  simp_rw [slopeW_second N t hκ hs]
  have h := scalar_weight_third N hκ (fun z => slopeB_pos hs t (x + z • k))
    (slopeDD t i j) (slope_first s t x k) (slope_second t x i k) (slope_second t x j k)
  simpa only [lineDeriv, slopeW, slopeR, zero_smul, add_zero] using h.deriv

/-- The three mixed frequency quotients in equation (ai-F), including
repeated indices. No restriction on the dimension of the slope space. -/
theorem slopeW_quotients (hκ : 0 ≤ κ) (hs : 1 ≤ s) (x i j k : E) :
    let w : E → ℝ := slopeW N κ s t
    let r := slopeR N κ s t x
    lineDeriv ℝ w x i / w x = r.first (slopeD t x i) ∧
    lineDeriv ℝ (fun y => lineDeriv ℝ w y i) x j / w x =
      r.second (slopeD t x i) (slopeD t x j) (slopeDD t i j) ∧
    lineDeriv ℝ (fun z => lineDeriv ℝ (fun y => lineDeriv ℝ w y i) z j) x k / w x =
      r.third (slopeD t x i) (slopeD t x j) (slopeD t x k)
        (slopeDD t i j) (slopeDD t i k) (slopeDD t j k) := by
  have hw : slopeW N κ s t x ≠ 0 := (weight_positive N hκ (slopeB_pos hs t x)).ne'
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [slopeW_first N t hκ hs, mul_div_cancel_left₀ _ hw]
  · rw [slopeW_second N t hκ hs, mul_div_cancel_left₀ _ hw]
  · rw [slopeW_third N t hκ hs, mul_div_cancel_left₀ _ hw]

end
end OnePatch.Angular.Calculus
