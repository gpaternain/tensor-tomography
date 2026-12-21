import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Basic

/-! Complexification of a scalar-valued real analytic germ in finitely many
variables. The finite coordinate expansion costs at most a factor n^d at
degree d, so the complex series has a positive convergence radius. -/

namespace OnePatch.Physical.Geometry.Contour
open Filter Topology
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1200000
variable {n d : ℕ}

namespace AnalyticGerm

def basisVector (j : Fin n) : Fin n → ℝ := Pi.single j 1

def monomial (A : (Fin n → ℝ) [×d]→L[ℝ] ℝ) (π : Fin d → Fin n) :
    (Fin n → ℂ) [×d]→L[ℂ] ℂ :=
  (ContinuousMultilinearMap.mkPiRing ℂ (Fin d) (A (fun i => basisVector (π i)) : ℂ))
    |>.compContinuousLinearMap (fun i => ContinuousLinearMap.proj (π i))

def extend (A : (Fin n → ℝ) [×d]→L[ℝ] ℝ) : (Fin n → ℂ) [×d]→L[ℂ] ℂ :=
  ∑ π : Fin d → Fin n, monomial A π

theorem restrict (A : (Fin n → ℝ) [×d]→L[ℝ] ℝ) (x : Fin n → ℝ) :
    extend A (fun _ i => (x i : ℂ)) = (A (fun _ => x) : ℂ) := by
  have ex : ∑ j, x j • basisVector j = x := by
    simp only [basisVector, ← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
  have e := A.map_sum (α := fun _ => Fin n) (fun _ j => x j • basisVector j)
  simp only [ex] at e
  rw [e, Complex.ofReal_sum, extend, ContinuousMultilinearMap.sum_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [A.map_smul_univ (fun i => x (π i)) (fun i => basisVector (π i))]
  simp [monomial, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply]

theorem norm_monomial (A : (Fin n → ℝ) [×d]→L[ℝ] ℝ) (π : Fin d → Fin n) :
    ‖monomial A π‖ ≤ ‖A‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro x
  have hb : ‖A (fun i => basisVector (π i))‖ ≤ ‖A‖ := by
    simpa using A.le_opNorm_mul_prod_of_le (m := fun i => basisVector (π i))
      (b := fun _ => 1) (fun _ => by simp [basisVector,Pi.norm_single])
  simp only [monomial, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, norm_smul, norm_prod, Complex.norm_real]
  rw [mul_comm]
  exact mul_le_mul hb (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    (fun i _ => norm_le_pi_norm (x i) (π i))) (by positivity) (norm_nonneg _)

theorem norm_extend (A : (Fin n → ℝ) [×d]→L[ℝ] ℝ) :
    ‖extend A‖ ≤ (n : ℝ) ^ d * ‖A‖ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (s := Finset.univ) (fun π _ => norm_monomial A π)).trans_eq ?_)
  simp [Fintype.card_fun]

def series (p : FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ) :
    FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ := fun d => extend (p d)

theorem radius_pos (p : FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ) (hp : 0 < p.radius) :
    0 < (series p).radius := by
  obtain ⟨r,hr,hrp⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  obtain ⟨C,_,hC⟩ := p.norm_mul_pow_le_of_lt_radius hrp
  let δ : ℝ≥0 := r / ((n : ℝ≥0) + 1)
  have hδ : 0 < (δ : ℝ≥0∞) := by
    have hr' := ENNReal.coe_pos.mp hr
    unfold δ
    positivity
  have hb : n * (δ : ℝ) ≤ (r : ℝ) := by
    change (n : ℝ) * (δ : ℝ) ≤ (r : ℝ)
    simp only [δ, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_add, mul_one, mul_comm]
    exact le_add_of_nonneg_right r.coe_nonneg
  refine hδ.trans_le ((series p).le_radius_of_bound C fun d => ?_)
  calc
    ‖series p d‖ * (δ : ℝ) ^ d ≤ ((n : ℝ) ^ d * ‖p d‖) * (δ : ℝ) ^ d :=
      mul_le_mul_of_nonneg_right (norm_extend (p d)) (by positivity)
    _ = ‖p d‖ * ((n : ℝ) * (δ : ℝ)) ^ d := by rw [mul_comm _ ‖p d‖, mul_assoc, mul_pow]
    _ ≤ ‖p d‖ * (r : ℝ) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb d) (norm_nonneg _)
    _ ≤ C := hC d

end AnalyticGerm

/-- A scalar real analytic germ extends to a holomorphic germ. -/
theorem real_analytic_complex_germ {n : ℕ} {f : (Fin n → ℝ) → ℝ} (h : AnalyticAt ℝ f 0) :
    ∃ F : (Fin n → ℂ) → ℂ, AnalyticAt ℂ F 0 ∧
      ∀ᶠ x in 𝓝 0, F (fun i => (x i : ℂ)) = (f x : ℂ) := by
  obtain ⟨p,hp⟩ := h
  have hr := AnalyticGerm.radius_pos p hp.radius_pos
  refine ⟨(AnalyticGerm.series p).sum,
    ((AnalyticGerm.series p).hasFPowerSeriesOnBall hr).analyticAt, ?_⟩
  filter_upwards [hp.eventually_hasSum] with x hx
  rw [zero_add] at hx
  rw [← hx.tsum_eq, Complex.ofReal_tsum]
  exact tsum_congr fun d => AnalyticGerm.restrict (p d) x

#print axioms real_analytic_complex_germ

end
end OnePatch.Physical.Geometry.Contour
