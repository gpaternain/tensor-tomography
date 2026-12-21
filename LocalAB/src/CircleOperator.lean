import CircleParts
import CircleMoments
import CircleLinear
import StrongToWeak

namespace OnePatch.Physical.Geometry.Contour
open Laurent.Circle Frequency Set Real
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U W : E → ℝ →ᵇ ℂ} {T : ℝ} {x : E}
    {u : E × ℝ → ℂ}

def action (hT : 0 < T) (a : Monomial E) (U W : E → ℝ →ᵇ ℂ) (x : E) : ℝ →ᵇ ℂ :=
  match a with
  | .horizontal j v c _ => (c x : ℂ) • ((multiply hT)^[j] (fderiv ℝ U x v))
  | .vertical j c _ => (c x : ℂ) • ((multiply hT)^[j] (W x))
  | .source j c _ => c x • ((multiply hT)^[j] (U x))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem radial_eq (hT : 0 < T) (j : ℕ) (η : ℝ)
    (hk : ∀ ξ, u (x,ξ) = integral T (U x) ξ) :
    radialPower j u (x,η) = integral T ((multiply hT)^[j] (U x)) η := by
  change Complex.I ^ j * (deriv^[j] (fun t => u (x,t))) η = _
  rw [funext hk,← iteratedDeriv_eq_iterate]
  exact moment hT j _ _

theorem base_eq (hT : 0 < T) (j : ℕ) (η : ℝ) (v : E)
    (hk : ∀ y ξ, u (y,ξ) = integral T (U y) ξ)
    (hs : ContDiff ℝ ∞ u) (hd : DifferentiableAt ℝ U x) :
    fderiv ℝ (radialPower j u) (x,η) (v,0) =
      integral T ((multiply hT)^[j] (fderiv ℝ U x v)) η := by
  let e := fun y : E => (y,η)
  have h : HasFDerivAt e (ContinuousLinearMap.inl ℝ E ℝ) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const η x (𝕜 := ℝ))
  have hd' : ContDiff ℝ ∞ (radialPower j u) := radial_smooth hs j
  have H := ((hd'.differentiable (by simp) (x,η)).hasFDerivAt.comp x h).fderiv
  have hcomp : radialPower j u ∘ e = fun y =>
      integral T ((multiply hT)^[j] (U y)) η := funext fun y => radial_eq hT j η (hk y)
  rw [hcomp] at H
  have h' := DFunLike.congr_fun H v
  rw [dx_transform hT η (differentiable_multiply hT j hd),dx_multiply hT j hd] at h'
  exact h'.symm

theorem term_transform (hT : 0 < T) (a : Monomial E) (η : ℝ)
    (hk : ∀ y ξ, u (y,ξ) = integral T (U y) ξ)
    (hs : ContDiff ℝ ∞ u) (hd : DifferentiableAt ℝ U x)
    (he : U x (2*π) = U x 0)
    (hw : ∀ θ, HasDerivAt (U x) (Complex.I * point T θ * W x θ) θ) :
    a.strong u (x,η) = transform hT η (action hT a U W x) := by
  cases a with
  | horizontal j v c _ =>
    simp only [Monomial.strong,action,map_smul,smul_eq_mul,transform_apply]
    rw [base_eq hT j η v hk hs hd]
  | vertical j c _ =>
    have hi : ∀ ξ, multiplyFreq u (x,ξ) = integral T (W x) ξ := by
      intro ξ
      rw [multiplyFreq,vertical_parts hT _ _ ξ he hw,hk]
    simp only [Monomial.strong,action,map_smul,smul_eq_mul,transform_apply]
    rw [radial_eq hT j η hi]
  | source j c _ =>
    simp only [Monomial.strong,action,map_smul,smul_eq_mul,transform_apply]
    rw [radial_eq hT j η (hk x)]

end
end OnePatch.Physical.Geometry.Contour
