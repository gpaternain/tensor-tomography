import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring

/-! A single exponential moment controls the full series of multilinear
Taylor coefficients. The domain need not be finite dimensional. -/
namespace OnePatch.Physical.Geometry.Contour
open NormedSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

private def expCoeff (L : E →L[ℂ] ℂ) (A : F) (n : ℕ) : E [×n]→L[ℂ] F :=
  ((expSeries ℂ ℂ n).compContinuousLinearMap (fun _ => L)).smulRight A

private theorem expCoeff_bound (L : E →L[ℂ] ℂ) (A : F) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ‖expCoeff L A n‖ * a ^ n ≤ (a * ‖L‖) ^ n / (n.factorial : ℝ) * ‖A‖ := by
  rw [expCoeff,ContinuousMultilinearMap.norm_smulRight]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((expSeries ℂ ℂ n).norm_compContinuousLinearMap_le (fun _ => L)) (norm_nonneg _))
    (pow_nonneg ha.le _)).trans ?_
  simp only [expSeries,norm_smul,norm_inv,Complex.norm_natCast,
    ContinuousMultilinearMap.norm_mkPiAlgebraFin,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,mul_pow,div_eq_mul_inv]
  exact le_of_eq (by ring)

private theorem expCoeff_apply (L : E →L[ℂ] ℂ) (A : F) (z : E) :
    HasSum (fun n => expCoeff L A n (fun _ => z)) (Complex.exp (L z) • A) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact (expSeries_hasSum_exp (𝕂 := ℂ) (L z)).smul_const A

private theorem expCoeff_summable (L : ι → E →L[ℂ] ℂ) (A : ι → F) {a : ℝ} (ha : 0 < a)
    (h : Summable (fun i => Real.exp (a * ‖L i‖) * ‖A i‖)) :
    Summable (fun p : ι × ℕ => ‖expCoeff (L p.1) (A p.1) p.2‖ * a ^ p.2) := by
  let g := fun p : ι × ℕ => (a * ‖L p.1‖) ^ p.2 / (p.2.factorial : ℝ) * ‖A p.1‖
  have hs (i : ι) : HasSum (fun n => g (i,n)) (Real.exp (a * ‖L i‖) * ‖A i‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (expSeries_div_hasSum_exp ℝ (a * ‖L i‖)).mul_right _
  have hg : Summable g := by
    rw [summable_prod_of_nonneg (show 0 ≤ g from fun p => by unfold g; positivity)]
    exact ⟨fun i => (hs i).summable,h.congr (fun i => (hs i).tsum_eq.symm)⟩
  exact hg.of_nonneg_of_le (fun _ => by positivity) (fun _ => expCoeff_bound _ _ _ ha)

private theorem eval_tsum {n : ℕ} {P : ι → E [×n]→L[ℂ] F} (h : Summable P)
    (z : E) : (∑' i, P i) (fun _ => z) = ∑' i, P i (fun _ => z) := by
  let ev : (E [×n]→L[ℂ] F) →+ F := ContinuousMultilinearMap.applyAddHom (fun _ => z)
  have hc : Continuous ev := by
    change Continuous (fun f : E [×n]→L[ℂ] F => f (fun _ => z))
    fun_prop
  exact (h.hasSum.map ev hc).tsum_eq.symm

theorem normal_exponential [CompleteSpace F] (L : ι → E →L[ℂ] ℂ) (A : ι → F) {a : ℝ} (ha : 0 < a)
    (h : Summable (fun i => Real.exp (a * ‖L i‖) * ‖A i‖)) :
    AnalyticAt ℂ (fun z => ∑' i, Complex.exp (L i z) • A i) 0 := by
  let p : FormalMultilinearSeries ℂ E F := fun n => ∑' i, expCoeff (L i) (A i) n
  have hs := expCoeff_summable L A ha h
  have hn (n : ℕ) : Summable (fun i => ‖expCoeff (L i) (A i) n‖) :=
    (summable_mul_right_iff (pow_ne_zero n ha.ne')).mp (hs.prod_symm.prod_factor n)
  have hr : ENNReal.ofReal a ≤ p.radius := by
    apply p.le_radius_of_summable
    simp only [Real.coe_toNNReal _ ha.le]
    refine hs.prod_symm.prod.of_nonneg_of_le (fun n => by positivity) ?_
    intro n
    refine (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hn n))
      (pow_nonneg ha.le _)).trans ?_
    exact le_of_eq ((hn n).tsum_mul_right _).symm
  refine ⟨p,ENNReal.ofReal a,hr,ENNReal.ofReal_pos.mpr ha,?_⟩
  intro z hz
  have hz' : ‖z‖ < a := by
    simpa only [dist_zero_right] using (edist_lt_ofReal.mp hz)
  let f := fun (i : ι) (n : ℕ) => expCoeff (L i) (A i) n (fun _ => z)
  have hf : Summable (Function.uncurry f) := by
    apply Summable.of_norm_bounded _ hs
    rintro ⟨i,n⟩
    refine ((expCoeff (L i) (A i) n).le_opNorm (fun _ => z)).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz'.le _) (norm_nonneg _)
  rw [zero_add]
  have he : (fun n => p n (fun _ => z)) = fun n => ∑' i, f i n :=
    funext fun n => eval_tsum (hn n).of_norm z
  rw [he]
  have hsum : Summable (fun n => ∑' i, f i n) := hf.prod_symm.prod
  exact hsum.hasSum_iff.mpr (hf.tsum_comm.trans (tsum_congr fun i =>
    (expCoeff_apply (L i) (A i) z).tsum_eq))

end
end OnePatch.Physical.Geometry.Contour
