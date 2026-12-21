import CircleOperator
import CircleSmooth
namespace OnePatch.Physical.Geometry.Contour
open Laurent.Circle Frequency Set Real
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U W : E → ℝ →ᵇ ℂ} {T : ℝ} {O : Set E}
    {u : E × ℝ → ℂ} {J : Type*} [Fintype J]

def pointTerm (a : Monomial E) (U W : E → ℝ →ᵇ ℂ) (x : E) (θ : ℝ) (t : ℂ) :=
  match a with
  | .horizontal j v c _ => (c x : ℂ) * (t^j * fderiv ℝ U x v θ)
  | .vertical j c _ => (c x : ℂ) * (t^j * W x θ)
  | .source j c _ => c x * (t^j * U x θ)

theorem action_value (hT : 0 < T) (a : Monomial E) (U W : E → ℝ →ᵇ ℂ) (x : E) (θ : ℝ) :
    action hT a U W x θ = pointTerm a U W x θ (point T θ) := by
  have h (j : ℕ) (f : ℝ →ᵇ ℂ) : ((multiply hT)^[j] f) θ = point T θ ^ j * f θ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',multiply_apply,smul_eq_mul,ih,pow_succ',mul_assoc]
  cases a <;> simp only [action,pointTerm,BoundedContinuousFunction.smul_apply,smul_eq_mul,h]

def Equation (spray : J → Monomial E) (T : ℝ) (O : Set E) (U W : E → ℝ →ᵇ ℂ) : Prop :=
  ∀ x ∈ O, ∃ (N : ℕ) (c : ℕ → ℂ), ∀ θ,
    ∑ i, pointTerm (spray i) U W x θ (point T θ) =
      ∑ n ∈ Finset.range N, point T θ ^ ((N : ℤ)-1-n) * c n

theorem frequency_equation (hT : 0 < T) (spray : J → Monomial E)
    (hk : ∀ y ξ, u (y,ξ) = integral T (U y) ξ)
    (hu : ContDiff ℝ ∞ U)
    (he : ∀ x ∈ O, U x (2*π) = U x 0)
    (hw : ∀ x ∈ O, ∀ θ, HasDerivAt (U x) (Complex.I * point T θ * W x θ) θ)
    (eqn : Equation spray T O U W) :
    ContDiff ℝ ∞ u ∧ Strong spray O u := by
  have hs : ContDiff ℝ ∞ u := by
    rw [show u = fun p => integral T (U p.1) p.2 from funext fun p => hk p.1 p.2]
    exact smooth_transform hT hu
  refine ⟨hs,?_⟩
  rintro ⟨x,η⟩ hx
  have hxo : x ∈ O := hx.1
  obtain ⟨N,c,hc⟩ := eqn x hxo
  have ha : ∑ i, action hT (spray i) U W x =
      ∑ n ∈ Finset.range N, mono hT ((N : ℤ)-1-n) (c n) := by
    ext θ
    change (BoundedContinuousFunction.evalCLM ℂ θ) _ =
      (BoundedContinuousFunction.evalCLM ℂ θ) _
    rw [map_sum,map_sum]
    simp only [BoundedContinuousFunction.evalCLM_apply,action_value,mono_apply,smul_eq_mul]
    exact hc θ
  simp_rw [fun i => term_transform hT (spray i) η hk hs
    (hu.differentiable (by simp) x) (he x hxo) (hw x hxo)]
  rw [← map_sum,ha,transform_apply,polynomial_source hT]

end
end OnePatch.Physical.Geometry.Contour
