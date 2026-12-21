import RGaussSandwich

/-! Remove the prefactor with a smooth cutoff and its commutator. -/
open MeasureTheory MeasureTheory.Measure Filter Module Real Set
open scoped RealInnerProductSpace

namespace OnePatch.Packets
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open Leakage
set_option maxHeartbeats 1500000

def kernelMoment (K : E → ℂ) := ∫ y, ‖y‖ * ‖K y‖

def loss (K : E → ℂ) (C M L s : ℝ) :=
  2 * jac (finrank ℝ E) * (invLip (finrank ℝ E) C M L * (s⁻¹ * kernelMoment K)) ^ 2 *
    maxFactor (finrank ℝ E) ^ 2

def amp (d : ℕ) (C M : ℝ) := 2 * (minFactor d C M)⁻¹ ^ 2

private theorem shifted_int {K f : E → ℂ} (hi : Integrable K) (hc : Continuous f)
    {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) (x : E) : Integrable (fun y => K y * f (x-y)) := by
  have ht : Continuous (fun y => f (x-y)) := by fun_prop
  refine (hi.norm.mul_const B).mono' (hi.1.mul ht.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

namespace SlopeCutoff
variable {ψ : E → ℝ} {a : E → E} {C M L N : ℝ} (h : SlopeCutoff ψ a C M L)
include h

theorem prefactor_product (hN : 0 < N) {V : E → ℂ} (hc : Continuous V) (hi : Integrable V)
    {B : ℝ} (hb : ∀ x, ‖V x‖ ≤ B) :
    let U := fun x => (prefactor ψ a C N x : ℂ) * V x
    Continuous U ∧ Integrable U ∧ (∀ x, ‖U x‖ ≤ maxFactor (finrank ℝ E) * B) ∧
      (∀ x, ‖U x‖^2 ≤ maxFactor (finrank ℝ E)^2 * ‖V x‖^2) := by
  intro U
  have hu : Continuous U := (Complex.continuous_ofReal.comp (h.prefactor_continuous hN)).mul hc
  have hp (x : E) : ‖U x‖ ≤ maxFactor (finrank ℝ E) * ‖V x‖ := by
    unfold U
    rw [norm_mul, Complex.norm_of_nonneg (h.prefactor_pos hN x).le]
    exact mul_le_mul_of_nonneg_right (h.prefactor_bounds hN x).2 (norm_nonneg _)
  refine ⟨hu, (hi.norm.const_mul _).mono' hu.aestronglyMeasurable (Eventually.of_forall hp),
    fun x => (hp x).trans (mul_le_mul_of_nonneg_left (hb x) (by unfold maxFactor; positivity)),
    fun x => ?_⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hp x) _

theorem remove (hN : 0 < N) {s : ℝ} (hs : 0 < s)
    {K : E → ℂ} (hk : CutKernel K)
    {V : E → ℂ} (hc : Continuous V) (hi : Integrable V) (h₂ : Integrable (fun x => ‖V x‖^2))
    {B : ℝ} (hb : ∀ x, ‖V x‖ ≤ B) :
    let U := fun x => (prefactor ψ a C N x : ℂ) * V x
    lowMass s V ≤ amp (finrank ℝ E) C M * lowMass (2*s) U +
      loss K C M L s * ∫ x, ‖V x‖ ^ 2 := by
  intro U
  let J := rescale s K
  let b := fun x => (prefactor ψ a C N x)⁻¹
  let R := comm volume J b U
  let m := (minFactor (finrank ℝ E) C M)⁻¹
  let D := maxFactor (finrank ℝ E)^2
  let T := (invLip (finrank ℝ E) C M L * (s⁻¹ * kernelMoment K))^2
  have ht : 0 ≤ T := sq_nonneg _
  have hj := hk.rescale_int hs
  obtain ⟨huc,hui,hub,hu₂⟩ := h.prefactor_product hN hc hi hb
  have huv : Integrable (fun x => ‖U x‖^2) := by
    refine (h₂.const_mul D).mono' (huc.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hu₂ x
  have hue : (∫ x, ‖U x‖^2) ≤ D * ∫ x, ‖V x‖^2 := by
    rw [← integral_const_mul]
    exact integral_mono huv (h₂.const_mul _) hu₂
  obtain ⟨hri,hre⟩ := h.commutator_inv hN hs hk.cont hk.mom huc.stronglyMeasurable huv
  have hr : (∫ x, ‖R x‖^2) ≤ T * (D * ∫ x, ‖V x‖^2) :=
    hre.trans (mul_le_mul_of_nonneg_left hue ht)
  obtain ⟨hvi,hve,_⟩ := hk.cut_parseval hs hi hc hb
  obtain ⟨hwi,_,hwe⟩ := hk.cut_parseval hs hui huc hub
  have he (x : E) : b x • U x = V x := by
    dsimp only [b,U]
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (h.prefactor_pos hN x).ne', Complex.ofReal_one, one_mul]
  have heq (x : E) : R x = smoothCut J V x - b x • smoothCut J U x := by
    have hi' : Integrable (fun y => J y • (b (x-y) • U (x-y))) := by
      simp only [he,smul_eq_mul]
      exact shifted_int hj hc hb x
    unfold R
    rw [comm_eq J b U x hi' (shifted_int hj huc hub x)]
    simp only [he, smul_eq_mul, smoothCut]
  have hp (x : E) : ‖smoothCut J V x‖^2 ≤
      2 * (‖R x‖^2 + m^2 * ‖smoothCut J U x‖^2) := by
    have hu : ‖b x‖ ≤ m := by
      rw [Real.norm_of_nonneg (inv_pos.mpr (h.prefactor_pos hN x)).le]
      exact inv_anti₀ (h.min_pos _) (h.prefactor_bounds hN x).1
    have eq : smoothCut J V x = R x + b x • smoothCut J U x := by rw [heq, sub_add_cancel]
    rw [eq]
    have hh := norm_add_le (R x) (b x • smoothCut J U x)
    rw [norm_smul] at hh
    refine (pow_le_pow_left₀ (norm_nonneg _) (hh.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (norm_nonneg _)))) 2).trans ?_
    nlinarith [sq_nonneg (‖R x‖ - m * ‖smoothCut J U x‖)]
  have hh : (∫ x, ‖smoothCut J V x‖^2) ≤
      2 * ((∫ x, ‖R x‖^2) + m^2 * ∫ x, ‖smoothCut J U x‖^2) := by
    rw [← integral_const_mul, ← integral_add hri (hwi.const_mul _), ← integral_const_mul]
    exact integral_mono hvi ((hri.add (hwi.const_mul _)).const_mul _) hp
  refine hve.trans ((mul_le_mul_of_nonneg_left hh (jac_pos _).le).trans ?_)
  have h₁ := mul_le_mul_of_nonneg_left hr (jac_pos (finrank ℝ E)).le
  have h₂' := mul_le_mul_of_nonneg_left hwe (sq_nonneg m)
  change jac (finrank ℝ E) * (2 * ((∫ x, ‖R x‖^2) + m^2 * ∫ x, ‖smoothCut J U x‖^2)) ≤
    2 * m^2 * lowMass (2*s) U + 2 * jac (finrank ℝ E) * T * D * ∫ x, ‖V x‖^2
  change m^2 * (jac (finrank ℝ E) * ∫ x, ‖smoothCut J U x‖^2) ≤ m^2 * lowMass (2*s) U at h₂'
  linarith only [h₁,h₂']

end SlopeCutoff
end
end OnePatch.Packets
