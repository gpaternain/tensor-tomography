import RCellMoments

/-! Radial powers applied to the source and vertical terms of the spray. -/
namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] {a₀ c q T δ d B A M σ₀ K C₁ K₁ K₂ rank h L : ℝ}
    {E : ι → V}

open Laurent.Circle

variable {U : CSite V → ℝ →ᵇ ℂ} {W : ℝ →ᵇ ℂ}

def powerIntegral (ht : 0 < T) (i : Index V a₀) (x : Phase V)
    (m : ℕ) (W : ℝ →ᵇ ℂ) :=
  (-1:ℂ)^m * integral (T/2) ((multiply (half_pos ht))^[m] W) (cellFreq i x)

theorem cell_zero_moment (ht : 0 < T) (hu : ContDiff ℝ ∞ U)
    (i : Index V a₀) (x : Phase V) (m : ℕ) :
    (cellD (R i)⁻¹ (radial V))^[m] (unbuffered T U i) x =
      powerIntegral ht i x m (U (complexPlace i x)) := by
  unfold powerIntegral
  rw [← mul_one ((-1:ℂ)^m)]
  apply cell_radial_power (half_pos ht) (unbuffered_smooth ht hu i)
  intro t
  rw [one_mul,unbuffered,cellPlace_line]
  rfl

theorem cell_vertical_moment (ht : 0 < T) (hu : ContDiff ℝ ∞ U)
    (i : Index V a₀) (x : Phase V) (m : ℕ) {r : Coef (Phase V)}
    (hr : ∀ y, r.val y = y.1.2.2.2.2)
    (he : U (complexPlace i x) (2*Real.pi) = U (complexPlace i x) 0)
    (hw : ∀ θ, HasDerivAt (U (complexPlace i x)) (Complex.I * point (T/2) θ * W θ) θ) :
    (cellD (R i)⁻¹ (radial V))^[m] (r.val * unbuffered T U i) x =
      (-Complex.I * ((R i)⁻¹:ℝ)) * powerIntegral ht i x m W := by
  unfold powerIntegral
  rw [← mul_assoc,mul_comm (-Complex.I * _)]
  apply cell_radial_power (half_pos ht) ((coeff_smooth r).mul (unbuffered_smooth ht hu i))
  intro t
  rw [vertical_parts (half_pos ht) _ W _ he hw,hr,unbuffered,cellPlace_line,on_real_axis]
  change _ = _ * (Complex.I * (↑(R i * (x + t • radial V).1.2.2.2.2) : ℂ) * _)
  have hR : 0 < R i := by linarith [R_ge i]
  have hn : (R i:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [Complex.ofReal_inv,Complex.ofReal_mul]
  change (↑(x + t • radial V).1.2.2.2.2 : ℂ) * integral (T/2) (U (complexPlace i x)) (cellFreq i (x + t • radial V)) = _
  field_simp
  ring_nf
  simp [Complex.I_sq]

end
end OnePatch.Physical.Geometry.Contour
