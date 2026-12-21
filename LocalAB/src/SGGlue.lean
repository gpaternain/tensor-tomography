import SGDerivative

namespace OnePatch.Physical.Geometry.Contour.Glancing
open Set Filter Topology Function
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

namespace Weights
variable (A : Weights) {f : ℝ × E → Y}

/-- Assemble the two first derivative formulas in a form where the extension
appears again, splitting the normal and tangential directions. -/
def combined (k : ℕ) (f : ℝ × E → Y) (z : ℝ × E) : (ℝ × E) →L[ℝ] Y :=
  leftPart D₁ (A.extend (k+1) (next f) z) + leftPart D₂ (A.extend k (next f) z)

omit [CompleteSpace Y] in
theorem combined_negative (k : ℕ) (f : ℝ × E → Y) {z : ℝ × E} (hz : z.1 ≤ 0) :
    A.combined k f z = A.derivativeSum k f z := by
  rw [combined,A.on_left _ _ hz,A.on_left _ _ hz]
  rfl

omit [CompleteSpace Y] in
theorem combined_positive (k : ℕ) (f : ℝ × E → Y) {z : ℝ × E} (hz : 0 ≤ z.1) :
    A.combined k f z = next f (squareRoot z) := by
  simp only [combined,extend,if_pos hz]
  apply ContinuousLinearMap.ext
  rintro ⟨u,v⟩
  change next f (squareRoot z) (u,0) + next f (squareRoot z) (0,v) = next f (squareRoot z) (u,v)
  rw [← map_add]
  simp


theorem combined_derivative (k : ℕ) (hf : ContDiff ℝ ∞ f) (he : ∀ s y, f (-s,y) = f (s,y))
    (hk : HasCompactSupport f) (z : ℝ × E) :
    HasFDerivAt (A.extend k f) (A.combined k f z) z := by
  have hr (hz : 0 ≤ z.1) :
      HasFDerivWithinAt (A.extend k f) (A.combined k f z) (half E) z := by
    rw [A.combined_positive k f hz]
    exact (derivative_half hf he z).congr'
      (fun w hw => if_pos (show 0 ≤ w.1 from hw.1)) ⟨hz,mem_univ _⟩
  have hl (hz : z.1 ≤ 0) :
      HasFDerivWithinAt (A.extend k f) (A.combined k f z) (Iic (0:ℝ) ×ˢ univ) z := by
    rw [A.combined_negative k f hz]
    exact (A.negative k hf he hk z).congr' (fun _ hw => A.on_left k f hw.1) ⟨hz,mem_univ _⟩
  rcases lt_trichotomy z.1 0 with hz|hz|hz
  · exact (hl hz.le).hasFDerivAt
      (mem_of_superset ((isOpen_Iio.prod isOpen_univ).mem_nhds
        (show z ∈ Iio (0:ℝ) ×ˢ univ from ⟨hz,mem_univ _⟩)) (prod_mono Iio_subset_Iic_self (subset_refl _)))
  · apply ((hl hz.le).union (hr hz.ge)).hasFDerivAt
    exact mem_of_superset univ_mem (fun w _ => (le_total w.1 0).imp
      (fun h => ⟨h,mem_univ _⟩) (fun h => ⟨h,mem_univ _⟩))
  · exact (hr hz.le).hasFDerivAt
      (mem_of_superset ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        (show z ∈ Ioi (0:ℝ) ×ˢ univ from ⟨hz,mem_univ _⟩)) (prod_mono Ioi_subset_Ici_self (subset_refl _)))

/-- Smoothness of the extension including its interface with the original
square-root expression. The moment conditions are used at every order. -/
theorem smooth (k : ℕ) (hf : ContDiff ℝ ∞ f) (he : ∀ s y, f (-s,y) = f (s,y))
    (hk : HasCompactSupport f) : ContDiff ℝ ∞ (A.extend k f) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing Y k with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun z => (A.combined_derivative k hf he hk z).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    refine ⟨A.combined k f,?_,A.combined_derivative k hf he hk⟩
    have h (j : ℕ) : ContDiff ℝ n (A.extend j (next f)) :=
      ih j (next_smooth hf) (next_even hf he) (next_support hf he hk)
    exact ((leftPart (Y := Y) (E := E) D₁).contDiff.comp (h (k+1))).add
      ((leftPart (Y := Y) (E := E) D₂).contDiff.comp (h k))

end Weights

end
end OnePatch.Physical.Geometry.Contour.Glancing
