import FTube
import RPowerSeparation

/-! The weight used for the transport estimate also controls the discarded
inverse. No splitting of the filtered function or new separating weight. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Real OnePatch.Packets
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6500
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
variable {Ψ : ℝ → Type*} {C : Coefficients E Ψ}
    {U : (Family E Ψ)ˣ} {P F χ D : Family E Ψ}

variable {w : Setting Ψ}

theorem Shift.separator (h : Shift C (conjugate U)) {G : ℝ} 
    (hA : 4 * (Module.finrank ℝ E : ℝ) * G^2 ≤ w.A^2)
    (hs : ∀ i : Index E, ∀ v, ‖action w (shiftDir U i) v‖ ≤ G * w.N * ‖v‖) :
    Separator U w := by
  have hcomm := push U (expOp E Ψ)
  rw [h.fixExp] at hcomm
  have ha : 0 < w.A := by linarith [w.large]
  refine Separator.of_uniform hcomm (fun i => C.self (h.slope i))
    (a := 1 / w.A) (G := G) ?_ ?_
  · rw [one_div, mul_comm w.A⁻¹, ← div_eq_mul_inv, div_pow, ← mul_div_assoc]
    exact (div_le_one (by positivity)).mpr hA
  intro i v
  have eq : 1 / w.A * G * s w = G * w.N := by unfold s; field_simp; ring
  rw [eq]
  exact hs i v

theorem Separator.inverse_error (h : Separator U w) (u : Test E) (d : ℝ) :
    ‖action w (U.val : Family E Ψ) (u - inverseApprox w d u)‖ ≤
      (∑ j ∈ discard w d, (510:ℝ)^j * (w.N.choose j : ℝ)) *
        ((2:ℝ)^8 * ‖weighted U w u‖) := by
  rw [inverseApprox_error,map_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [inversePiece,action_smul_real,norm_smul,Real.norm_of_nonneg (inverseWeight_nonneg w j)]
  refine (mul_le_mul_of_nonneg_left (h.power (j+8) _) (inverseWeight_nonneg w j)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (piece_cost w j) (norm_nonneg _)).trans_eq
    (by change _ * ‖weighted U w u‖ = _; ring)

theorem single_weight_rate {τ : ℝ} (ht : 0 < τ) (hb : 2*τ ≤ log 2) :
    ∃ d : ℝ, 0 < d ∧ d < 1/2 ∧ ∀ (w : Setting Ψ) (U : (Family E Ψ)ˣ) (u : Test E)
      (H : ℝ), 0 ≤ H → Separator U w → ‖weighted U w u‖ ≤ H * (1/2)^w.N →
      ‖action w (U.val : Family E Ψ) (u - inverseApprox w d u)‖ ≤
        2^8 * H * exp (-τ*w.N) := by
  obtain ⟨d,hd,hd',loss⟩ := discarded_rate (Ψ := Ψ) ht
  refine ⟨d,hd,hd',?_⟩
  intro w U u H hH hU hx
  have hl : exp (τ*w.N) * (1/2)^w.N ≤ exp (-τ*w.N) := by
    have hr := split_rate (τ := τ) (r := 0) (by simpa using hb) w.N
    rw [zero_mul,exp_zero,one_mul] at hr
    apply (mul_le_mul_of_nonneg_left hr (exp_pos (τ*w.N)).le).trans_eq
    rw [← exp_add]
    congr 1
    ring
  refine (hU.inverse_error u d).trans ?_
  apply (mul_le_mul (loss w) (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2^8))
    (by positivity) (by positivity)).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (2:ℝ)^8*H))
  exact le_of_eq (by ring)

end
end OnePatch.Angular.Calculus.Realization
