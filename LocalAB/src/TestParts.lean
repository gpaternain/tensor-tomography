import TestL2
import Model

/-! Integration by parts, multiplier bounds and compatibility of the
operators with the inclusion of compactly supported test domains. -/
namespace OnePatch.Concrete
open Set MeasureTheory Curvature
open scoped ContDiff InnerProductSpace ComplexConjugate
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω Λ : Set X}

theorem extension_mul (h : Ω ⊆ Λ) (a : Coef X) (u : Test μ Ω) :
    extend μ h (mult μ Ω a u) = mult μ Λ a (extend μ h u) := rfl

theorem extension_deriv (h : Ω ⊆ Λ) (v : X) (u : Test μ Ω) :
    extend μ h ((coord μ Ω v).op u) = (coord μ Λ v).op (extend μ h u) := rfl

omit [BorelSpace X] [μ.IsAddHaarMeasure] in
theorem vanishes (u : Test μ Ω) {x : X} (he : x ∉ Ω) : u.val x = 0 := by
  by_contra e
  exact he (inside u (subset_tsupport _ e))

theorem bound_compare {B : ℝ} {u v : Test μ Ω}
    (hb : ∀ x ∈ Ω, ‖u.val x‖ ≤ B * ‖v.val x‖) : ‖u‖ ≤ B * ‖v‖ := by
  rw [← norm_incl,← norm_incl v]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [incl_ae u,incl_ae v] with x hx hy
  change ‖incl μ Ω u x‖ ≤ B * ‖incl μ Ω v x‖
  rw [hx,hy]
  by_cases he : x ∈ Ω
  · exact hb x he
  simp [vanishes u he,vanishes v he]

theorem bound_mult {B : ℝ} {a : Coef X} (ha : ∀ x ∈ Ω, ‖a.val x‖ ≤ B)
    (u : Test μ Ω) : ‖mult μ Ω a u‖ ≤ B * ‖u‖ := by
  apply bound_compare
  intro x hx
  change ‖a.val x * u.val x‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (ha x hx) (norm_nonneg _)

theorem sym_real {a : Coef X} (ha : ∀ x ∈ Ω, conj (a.val x) = a.val x)
    (u v : Test μ Ω) : ⟪mult μ Ω a u,v⟫_ℂ = ⟪u,mult μ Ω a v⟫_ℂ := by
  rw [inner_integral, inner_integral]
  apply integral_congr_ae
  filter_upwards with x
  change v.val x * conj (a.val x * u.val x) = a.val x * v.val x * conj (u.val x)
  by_cases he : x ∈ Ω
  · rw [map_mul,ha x he]
    ring
  simp [vanishes v he]

variable [FiniteDimensional ℝ X]

theorem skew (b : X) (u v : Test μ Ω) :
    ⟪u,(coord μ Ω b).op v⟫_ℂ = -⟪(coord μ Ω b).op u,v⟫_ℂ := by
  let g : X → ℂ := fun x => conj (u.val x)
  let u' := (coord μ Ω b).op u
  let v' := (coord μ Ω b).op v
  have hd := diff_of_smooth (regular u)
  have hg : Differentiable ℝ g := Complex.conjCLE.toContinuousLinearMap.differentiable.comp hd
  have hg' (x : X) : fderiv ℝ g x b = conj (u'.val x) := by
    have he := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x (hd x).hasFDerivAt
    rw [show g = Complex.conjCLE.toContinuousLinearMap ∘ u.val from rfl,he.fderiv]
    rfl
  rw [inner_integral,inner_integral]
  have hi : Integrable (fun x => fderiv ℝ v.val x b * g x) μ :=
    ((regular v').continuous.mul hg.continuous).integrable_of_hasCompactSupport (compact v').mul_right
  have hj : Integrable (fun x => v.val x * fderiv ℝ g x b) μ := by
    simp_rw [hg']
    exact ((regular v).continuous.mul (Complex.continuous_conj.comp (regular u').continuous)
      ).integrable_of_hasCompactSupport (compact v).mul_right
  have hk : Integrable (fun x => v.val x * g x) μ :=
    ((regular v).continuous.mul hg.continuous).integrable_of_hasCompactSupport (compact v).mul_right
  have res := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi hj hk
    (diff_of_smooth (regular v)) hg
  simp_rw [hg'] at res
  have H := congrArg Neg.neg res
  rw [neg_neg] at H
  exact H.symm

theorem symmetric (b : X) (h : ℝ) (u v : Test μ Ω) :
    ⟪Model.D (coord μ Ω b) h u,v⟫_ℂ = ⟪u,Model.D (coord μ Ω b) h v⟫_ℂ := by
  simp only [Model.D,LinearMap.smul_apply,inner_smul_left,inner_smul_right,
    map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,skew]
  ring

end
end OnePatch.Concrete
