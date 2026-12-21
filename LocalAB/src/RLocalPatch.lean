import RLocalFar

/-! Local estimate by a cutoff decomposition on the concrete common slab. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*} (w : Setting Ψ)

theorem local_far_absorb (k : ℕ) {c : ℝ} (hc : 24 ≤ c*w.A) :
    Real.exp (-(c*s w)) * (3^w.N * (w.N:ℝ)^k) ≤
      (2:ℝ)^k * (Nat.factorial k : ℝ) * (1/4)^w.N := by
  have h : Real.exp (-(c*w.A)) * (3*2) ≤ 1/4 := by
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith only [hc,Real.add_one_le_exp (c*w.A)]
  have he : -(c*s w) = (w.N:ℝ) * (-(c*w.A)) := by rw [s]; ring
  rw [he,Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (local_polynomial_loss w.N k) (by positivity)) (by positivity)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h w.N)
    (by positivity : (0:ℝ) ≤ (2:ℝ)^k * (Nat.factorial k : ℝ)))
  simp only [mul_pow]
  exact le_of_eq (by ring)

variable {w} {R W : Family E Ψ} {u v : Test E} {K C F c : ℝ}

/-- The support identities for the exponential separator have been left as
inputs. The growth assumption on v only involves eight powers of B. -/
theorem SmallCommutator.separated (h : SmallCommutator w W)
    (hc : 24 ≤ c*w.A) (k : ℕ) (hf : 0 ≤ F)
    (hr : ∀ y, ‖action w R y‖ ≤ Real.exp (-(c*s w)) * ‖action w W y‖)
    (hv : action w W (action w ((baseB E Ψ)^8) v) = action w ((baseB E Ψ)^8) v)
    (hb : ‖action w ((baseB E Ψ)^8) v‖ ≤ F * (w.N:ℝ)^k) :
    ‖action w R (action w (filterOp E Ψ) v)‖ ≤
      F * ((2:ℝ)^k * (Nat.factorial k : ℝ)) * (1/4)^w.N := by
  rw [filter_right]
  refine (hr _).trans ((mul_le_mul_of_nonneg_left (h.powers _ _) (by positivity)).trans ?_)
  rw [hv]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (by positivity)) (by positivity)).trans ?_
  rw [mul_left_comm ((3:ℝ)^w.N),mul_left_comm (Real.exp _),mul_assoc F]
  exact mul_le_mul_of_nonneg_left (local_far_absorb w k hc) hf

theorem filter_patch (h : LaplacianBounds w u K C) (hA : 2*C ≤ w.A^2)
    (hw : SmallCommutator w W) (hc : 24 ≤ c*w.A) (k : ℕ) (hf : 0 ≤ F)
    (hn : ∀ y, ‖action w R y‖ ≤ ‖y‖)
    (hr : ∀ y, ‖action w R y‖ ≤ Real.exp (-(c*s w)) * ‖action w W y‖)
    (hv : action w W (action w ((baseB E Ψ)^8) v) = action w ((baseB E Ψ)^8) v)
    (hb : ‖action w ((baseB E Ψ)^8) v‖ ≤ F * (w.N:ℝ)^k) :
    ‖action w R (action w (filterOp E Ψ) (u+v))‖ ≤
      (K * localPrice w.A + F * ((2:ℝ)^k * (Nat.factorial k : ℝ))) * (1/4)^w.N := by
  rw [map_add,map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((hn _).trans (h.filter_local hA))
    (hw.separated hc k hf hr hv hb))

end
end OnePatch.Angular.Calculus.Realization
