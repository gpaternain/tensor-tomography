import TestDomain

/-! The L² structure and zero extension on actual spaces of test functions. -/
namespace OnePatch.Concrete
open Set MeasureTheory Curvature
open scoped ContDiff InnerProductSpace ComplexConjugate
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω Λ : Set X}

theorem square_mem (u : Test μ Ω) : MemLp u.val 2 μ :=
  (regular u).continuous.memLp_of_hasCompactSupport (compact u)

def incl (μ : Measure X) [μ.IsAddHaarMeasure] (Ω : Set X) :
    Test μ Ω →ₗ[ℂ] Lp ℂ 2 μ where
  toFun u := (square_mem u).toLp u.val
  map_add' u v := MemLp.toLp_add (square_mem u) (square_mem v)
  map_smul' z u := MemLp.toLp_const_smul z (square_mem u)

theorem incl_ae (u : Test μ Ω) : ⇑(incl μ Ω u) =ᵐ[μ] u.val := (square_mem u).coeFn_toLp

theorem incl_injective (μ : Measure X) [μ.IsAddHaarMeasure] (Ω : Set X) :
    Function.Injective (incl μ Ω) := by
  intro u v h
  exact Subtype.ext (((regular u).continuous.ae_eq_iff_eq μ (regular v).continuous).mp
    (((square_mem u).toLp_eq_toLp_iff (square_mem v)).mp h))

def coreL2 (μ : Measure X) [μ.IsAddHaarMeasure] (Ω : Set X) :
    InnerProductSpace.Core ℂ (Test μ Ω) where
  inner x y := ⟪incl μ Ω x, incl μ Ω y⟫_ℂ
  conj_inner_symm _ _ := inner_conj_symm _ _
  re_inner_nonneg _ := inner_self_nonneg
  add_left x y z := by rw [map_add, inner_add_left]
  smul_left x y r := by rw [map_smul, inner_smul_left]
  definite x hx := (incl_injective μ Ω) ((inner_self_eq_zero.mp hx).trans (map_zero _).symm)

instance testNorm : NormedAddCommGroup (Test μ Ω) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _ (coreL2 μ Ω)

instance testInner : InnerProductSpace ℂ (Test μ Ω) := InnerProductSpace.ofCore (coreL2 μ Ω)

theorem norm_incl (u : Test μ Ω) : ‖incl μ Ω u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
  rfl

theorem norm_integral (u : Test μ Ω) : ‖u‖^2 = ∫ x, ‖u.val x‖^2 ∂μ := by
  rw [← norm_incl, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [incl_ae u] with x hx
  change RCLike.re ⟪incl μ Ω u x, incl μ Ω u x⟫_ℂ = _
  rw [hx, norm_sq_eq_re_inner (𝕜 := ℂ)]

theorem inner_integral (u v : Test μ Ω) :
    ⟪u,v⟫_ℂ = ∫ x, v.val x * conj (u.val x) ∂μ := by
  change ⟪incl μ Ω u, incl μ Ω v⟫_ℂ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [incl_ae u,incl_ae v] with x hx hy
  change ⟪incl μ Ω u x, incl μ Ω v x⟫_ℂ = _
  rw [hx,hy,RCLike.inner_apply]

def extend (μ : Measure X) [μ.IsAddHaarMeasure] (h : Ω ⊆ Λ) : Test μ Ω →ₗᵢ[ℂ] Test μ Λ where
  toFun u := ⟨u.val,regular u,compact u,(inside u).trans h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by rw [← norm_incl, ← norm_incl u]; rfl

end
end OnePatch.Concrete
