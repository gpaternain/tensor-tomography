import RConjugate

/-! Exact cancellation in the real quadratic form. The two cross terms
from translating the slope derivative are skew-adjoint together. -/

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5200

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
variable {Ψ : ℝ → Type*}


def shiftDir (U : (Family E Ψ)ˣ) (i : Index E) : Family E Ψ :=
  conjugate U (dirs etaProj i) - dirs etaProj i

theorem exp_dir_comm (i : Index E) :
    expOp E Ψ * dirs etaProj i = dirs etaProj i * expOp E Ψ := by
  apply action_ext
  intro w v
  apply test_ext
  intro z
  change rep (action w (expOp E Ψ) (action w (freqDir (component i etaProj)) v)) z =
    rep (action w (freqDir (component i etaProj)) (action w (expOp E Ψ) v)) z
  rw [exp_acts w _ z,freqDir_apply,freqDir_apply,exp_acts w v z,mul_smul_comm,smul_comm]

theorem shift_comm (U : (Family E Ψ)ˣ)
    (hc : expOp E Ψ * ↑U = ↑U * expOp E Ψ) (i : Index E) :
    expOp E Ψ * shiftDir U i = shiftDir U i * expOp E Ψ := by
  have h := congrArg (conjugate U) (exp_dir_comm (Ψ := Ψ) i)
  rw [map_mul,map_mul,fix U _ hc] at h
  unfold shiftDir
  rw [mul_sub,sub_mul,h,exp_dir_comm]

private theorem skew_cross {R : Type*} [Ring R] [StarRing R] {A q r : R}
    (ha : star A = A) (hq : star q = -q) (hr : star r = r)
    (h₁ : A*q = q*A) (h₂ : A*r = r*A) :
    star (A*(q*r+r*q)) = -(A*(q*r+r*q)) := by
  rw [star_mul,star_add,star_mul,star_mul,ha,hq,hr,mul_neg,neg_mul,add_mul,
    neg_mul,neg_mul,mul_assoc,mul_assoc,← h₁,← h₂,← mul_assoc,← mul_assoc,← h₁,← h₂]
  noncomm_ring

theorem cross_zero (w : Setting Ψ) (v : Test E) {q r : Family E Ψ}
    (hq : star q = -q) (hr : star r = r)
    (h₁ : expOp E Ψ*q = q*expOp E Ψ) (h₂ : expOp E Ψ*r = r*expOp E Ψ) :
    ⟪action w (expOp E Ψ * (q*r + r*q)) v,v⟫ = 0 := by
  have h := action_adj w (expOp E Ψ * (q*r + r*q)) v v
  rw [skew_cross exp_acts.sym hq hr h₁ h₂,map_neg] at h
  change ⟪-action w (expOp E Ψ * (q*r + r*q)) v,v⟫ = _ at h
  rw [inner_neg_left,real_inner_comm v] at h
  rw [real_inner_comm]
  linarith only [h]

theorem square_shift (w : Setting Ψ) (v : Test E) {q r : Family E Ψ}
    (hq : star q = -q) (hr : star r = r)
    (h₁ : expOp E Ψ*q = q*expOp E Ψ) (h₂ : expOp E Ψ*r = r*expOp E Ψ) :
    ⟪action w (expOp E Ψ*((q+r)*(q+r))) v,v⟫ =
      ⟪action w (expOp E Ψ*(q*q)) v,v⟫ +
        ⟪action w (expOp E Ψ) (action w r v),action w r v⟫ := by
  have h : expOp E Ψ*((q+r)*(q+r)) = expOp E Ψ*(q*q) +
      expOp E Ψ*(q*r + r*q) + r * (expOp E Ψ * r) := by
    rw [← mul_assoc r,← h₂]
    noncomm_ring
  rw [h]
  change ⟪action w (expOp E Ψ*(q*q)) v + action w (expOp E Ψ*(q*r+r*q)) v +
    action w r (action w (expOp E Ψ) (action w r v)),v⟫ = _
  rw [inner_add_left,inner_add_left,cross_zero w v hq hr h₁ h₂,add_zero]
  have he := action_adj w r (action w (expOp E Ψ) (action w r v)) v
  rw [hr] at he
  rw [he]

end
end OnePatch.Angular.Calculus.Realization
