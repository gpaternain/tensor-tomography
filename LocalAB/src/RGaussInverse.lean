import RGaussFactor

/-! Uniform inverse multiplier and commutator estimate. -/

open MeasureTheory MeasureTheory.Measure Filter Module Real Set
open scoped RealInnerProductSpace

namespace OnePatch.Packets
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ψ : E → ℝ} {a : E → E} {C M L N : ℝ} (h : SlopeCutoff ψ a C M L)

def minFactor (d : ℕ) (C M : ℝ) : ℝ := √(π/(C+M)) ^ d
def maxFactor (d : ℕ) : ℝ := √π ^ d
def invLip (d : ℕ) (C M L : ℝ) : ℝ := L * maxFactor d / minFactor d C M ^ 2

namespace SlopeCutoff
include h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem min_pos (d : ℕ) : 0 < minFactor d C M := by
  have := h.pos
  have := h.hM
  unfold minFactor
  positivity

theorem prefactor_pos (hN : 0 < N) (x : E) : 0 < prefactor ψ a C N x :=
  (h.min_pos _).trans_le (h.prefactor_bounds hN x).1

theorem prefactor_continuous (hN : 0 < N) : Continuous (prefactor ψ a C N) := by
  let D : NNReal := ⟨L * √π ^ finrank ℝ E, mul_nonneg h.hL (by positivity)⟩
  have ht : LipschitzWith D (prefactor ψ a C N) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    exact h.prefactor_lip hN y x
  exact ht.continuous

theorem prefactor_inv_lip (hN : 0 < N) (x z : E) :
    ‖(prefactor ψ a C N z)⁻¹ - (prefactor ψ a C N x)⁻¹‖ ≤
      invLip (finrank ℝ E) C M L * ‖z-x‖ := by
  let p := prefactor ψ a C N
  let m := minFactor (finrank ℝ E) C M
  have hx : 0 < p x := h.prefactor_pos hN x
  have hz : 0 < p z := h.prefactor_pos hN z
  have hm : 0 < m := h.min_pos _
  have he : (p z)⁻¹ - (p x)⁻¹ = (p x - p z) / (p z * p x) := by field_simp
  rw [he, norm_div, Real.norm_of_nonneg (mul_pos hz hx).le, norm_sub_rev, invLip,
    div_mul_eq_mul_div]
  exact div_le_div₀
    (mul_nonneg (mul_nonneg h.hL (by unfold maxFactor; positivity)) (norm_nonneg _))
    (h.prefactor_lip hN x z) (by positivity : 0 < m ^ 2)
    (by rw [sq]; exact mul_le_mul (h.prefactor_bounds hN z).1 (h.prefactor_bounds hN x).1 hm.le hz.le)

open Leakage

theorem commutator_inv (hN : 0 < N) {s : ℝ} (hs : 0 < s)
    {K : E → ℂ} (hK : Continuous K) (hMom : Integrable (fun y => ‖y‖ * ‖K y‖))
    {V : E → ℂ} (hV : StronglyMeasurable V) (h₂ : Integrable (fun x => ‖V x‖^2)) :
    let R := comm volume (rescale s K) (fun x => (prefactor ψ a C N x)⁻¹) V
    Integrable (fun x => ‖R x‖ ^ 2) ∧
    (∫ x, ‖R x‖ ^ 2) ≤
      (invLip (finrank ℝ E) C M L * (s⁻¹ * ∫ y, ‖y‖ * ‖K y‖)) ^ 2 * ∫ x, ‖V x‖^2 := by
  have hk : Continuous (rescale s K) := by unfold rescale; fun_prop
  have hp := (h.prefactor_continuous hN).inv₀ (fun x => (h.prefactor_pos hN x).ne')
  have hh : 0 ≤ invLip (finrank ℝ E) C M L := by
    have := h.hL
    unfold invLip maxFactor
    positivity
  obtain ⟨hi,he⟩ := moment_rescale hs hMom
  rw [← he]
  exact commutator hk.stronglyMeasurable hi hp.measurable hh (h.prefactor_inv_lip hN) hV h₂

end SlopeCutoff
end
end OnePatch.Packets
