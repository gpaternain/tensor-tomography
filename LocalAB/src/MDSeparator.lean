import MDInner
import MDShift

/-! Physical first derivative bounds give all hypotheses of the separator. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 7000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*}


variable {U : (Family E Ψ)ˣ}

theorem physical_separator {p : Setting Ψ → ℝ × E → E → ℝ}
    {g : Setting Ψ → ℝ × E → E → E}
    (hU : ∀ w, Multiplies w U (p w))
    (hp : ∀ w y q, HasFDerivAt (p w y) (innerSL ℝ (g w y q)) q)
    (w : Setting Ψ) (G : ℝ) (hg : ∀ y q, ‖g w y q‖ ≤ G)
    (hA : 4 * (Module.finrank ℝ E : ℝ) * G^2 ≤ w.A^2) :
    Separator U w := by
  have ha : 0 < w.A := by linarith [w.large]
  have hG : 0 ≤ G := (norm_nonneg _).trans (hg 0 0)
  have hs : ∀ i : Index E, star (shiftDir U i) = shiftDir U i := by
    intro i
    apply physical_symmetric
    intro r
    exact ⟨fun y q => r.N * ⟪g r y q,stdOrthonormalBasis ℝ E i⟫,
      (hU r).shift_formula (hp r) i⟩
  refine Separator.of_uniform (Multiplies.commute_exp hU) hs
    (a := 1 / w.A) (G := G) ?_ ?_
  · rw [one_div, mul_comm w.A⁻¹, ← div_eq_mul_inv, div_pow, ← mul_div_assoc]
    exact (div_le_one (by positivity)).mpr hA
  intro i v
  have eq : 1 / w.A * G * s w = G * w.N := by unfold s; field_simp; ring
  rw [eq]
  refine (physical_match _).compare (physical_match v) (by positivity) ?_
  intro y q
  rw [(hU w).shift_formula (hp w),norm_mul,Complex.norm_real,norm_mul,
    Real.norm_of_nonneg (Nat.cast_nonneg _),mul_comm G]
  have h := norm_inner_le_norm (𝕜 := ℝ) (g w y q) (stdOrthonormalBasis ℝ E i)
  rw [(stdOrthonormalBasis ℝ E).norm_eq_one i,mul_one] at h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.trans (hg y q))
    (by positivity)) (norm_nonneg _)

end
end OnePatch.Angular.Calculus.Realization
