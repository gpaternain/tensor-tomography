import MPLWeight

/-! Exact quadratic identity for an arbitrary integrable Hilbert-valued density. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Set OnePatch.Physical.Geometry.Contour
open scoped ComplexConjugate InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

variable {p : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem traceChar_diff (a b x : Fin p → ℝ) :
    traceChar (a - b) x = conj (traceChar b x) * traceChar a x := by
  simp only [traceChar,bandPhase_real,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,
    Complex.ofReal_sub, ← Complex.exp_conj, map_mul,Complex.conj_ofReal,map_neg,
    Complex.conj_I,neg_neg, ← Complex.exp_add]
  congr 1
  ring

def bandQuad (f : (Fin p → ℝ) → H) (x : Fin p → ℝ)
    (y : (Fin p → ℝ) × (Fin p → ℝ)) : ℂ :=
  traceChar (y.1 - y.2) x * ⟪f y.2,f y.1⟫_ℂ

omit [CompleteSpace H] in
theorem bandQuad_bound {f : (Fin p → ℝ) → H} (x : Fin p → ℝ)
    (y : (Fin p → ℝ) × (Fin p → ℝ)) :
    ‖bandQuad f x y‖ ≤ ‖f y.1‖ * ‖f y.2‖ := by
  rw [bandQuad,norm_mul,traceChar_norm,one_mul,mul_comm]
  exact norm_inner_le_norm _ _

omit [CompleteSpace H] in
theorem bandQuad_int {f : (Fin p → ℝ) → H} (hf : Integrable f) (x : Fin p → ℝ) :
    Integrable (bandQuad f x) (volume.prod volume) := by
  refine (hf.norm.mul_prod hf.norm).mono' ?_ (Eventually.of_forall (bandQuad_bound x))
  have hc : Continuous (fun y : (Fin p → ℝ) × (Fin p → ℝ) => traceChar (y.1-y.2) x) :=
    by simp only [traceChar,bandPhase_real]; fun_prop
  exact hc.aestronglyMeasurable.mul
    (hf.aestronglyMeasurable.snd.inner hf.aestronglyMeasurable.fst)

theorem bandQuad_identity {f : (Fin p → ℝ) → H} (hf : Integrable f) (x : Fin p → ℝ) :
    (∫ y, bandQuad f x y ∂(volume.prod volume)) =
      ((‖bandIntegral f (realAngles x)‖^2 : ℝ):ℂ) := by
  let g := fun a => traceChar a x • f a
  have hg : Integrable g := band_real_integrable hf x
  have he (a b : Fin p → ℝ) : bandQuad f x (a,b) = ⟪g b,g a⟫_ℂ := by
    simp only [bandQuad,traceChar_diff,g,inner_smul_left,inner_smul_right,mul_assoc]
    ring
  have hi (a : Fin p → ℝ) : (∫ b, ⟪g b,g a⟫_ℂ) = ⟪∫ b, g b,g a⟫_ℂ := by
    calc
      _ = ∫ b, conj ⟪g a,g b⟫_ℂ := by simp_rw [inner_conj_symm]
      _ = _ := by rw [integral_conj,integral_inner hg,inner_conj_symm]
  rw [integral_prod _ (bandQuad_int hf x)]
  simp_rw [he,hi]
  rw [integral_inner hg,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

end
end OnePatch.Midpoint
