import Fourier
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Compactly supported smooth tests detect continuous complex functions.
Multiply the bump by the inverse value at a putative nonzero point, so
the product has positive real part wherever the bump is positive. -/
namespace OnePatch.Physical.Geometry
open MeasureTheory Metric Set
open scoped ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem detect (m : Measure E) [m.IsAddHaarMeasure] {U : Set E} {f : E → ℂ}
    (ho : IsOpen U) (hf : Continuous f)
    (h : ∀ g, Transport.Test U g → (∫ x, g x * f x ∂m) = 0) :
    ∀ x ∈ U, f x = 0 := by
  intro x hx
  by_contra hh
  let z := (f x)⁻¹
  have hpos : 0 < (z*f x).re := by
    simp only [z,inv_mul_cancel₀ hh,Complex.one_re,zero_lt_one]
  have hc : Continuous (fun t => (z*f t).re) :=
    Complex.continuous_re.comp (continuous_const.mul hf)
  have hu := (ho.inter (isOpen_lt continuous_const hc)).mem_nhds ⟨hx,hpos⟩
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hu
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let g := fun t => (b t:ℂ) * z
  have hzero (t : E) (ht : t ∉ closedBall x r) : g t = 0 := by
    have hb : b t = 0 := b.zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr ht)).le
    simp only [g,hb,Complex.ofReal_zero,zero_mul]
  have hg : Transport.Test U g :=
    ⟨(Complex.ofRealCLM.contDiff.comp b.contDiff).mul contDiff_const,
      closedBall x r, fun _ ht => (hsub ht).1,isCompact_closedBall _ _,hzero⟩
  have hgf : Continuous (fun t => g t * f t) := hg.1.continuous.mul hf
  have hi : Integrable (fun t => g t * f t) m :=
    hgf.integrable_of_hasCompactSupport hg.compact.mul_right
  have hreal : Continuous (fun t => (g t * f t).re) := Complex.continuous_re.comp hgf
  have hn : 0 ≤ (fun t => (g t * f t).re) := by
    intro t
    by_cases ht : t ∈ closedBall x r
    · change 0 ≤ ((b t:ℂ) * z * f t).re
      rw [mul_assoc,Complex.re_ofReal_mul]
      exact mul_nonneg b.nonneg (le_of_lt (hsub ht).2)
    · change 0 ≤ (g t * f t).re
      rw [hzero t ht,zero_mul,Complex.zero_re]
  have hnz : (g x * f x).re ≠ 0 := by
    have he := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
    simpa only [g,he,Complex.ofReal_one,one_mul] using hpos.ne'
  have hp := integral_pos_of_integrable_nonneg_nonzero hreal hi.re hn hnz
  have he : (∫ t, (g t * f t).re ∂m) = (∫ t, g t * f t ∂m).re := integral_re hi
  rw [he,h g hg,Complex.zero_re] at hp
  exact (lt_irrefl 0) hp

end
end OnePatch.Physical.Geometry
