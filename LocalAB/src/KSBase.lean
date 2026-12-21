import KConverse

/-! A scalar gives a pure trace tensor in an orthonormal frame.
A linear form whose square is constant on the sphere vanishes when
the dimension is at least two. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6500

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In an orthonormal frame the metric is the fixed inner product. -/
private def frameMetric (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E [×2]→L[ℝ] ℝ :=
  let D := (continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  ContinuousLinearMap.uncurryLeft (D.comp (innerSL ℝ))

private theorem frameMetric_diag (v : E) : diag (frameMetric E) v = ‖v‖^2 := by
  rw [← RankTwo.two,pair,frameMetric]
  rw [ContinuousLinearMap.curry_uncurryLeft]
  exact (congrArg (fun L : E →L[ℝ] ℝ => L v)
    ((continuousMultilinearCurryFin1 ℝ E ℝ).apply_symm_apply (innerSL ℝ v))).trans
      (real_inner_self_eq_norm_sq v)

def pureTrace (f : E → ℝ) (x : E) : E [×2]→L[ℝ] ℝ :=
  f x • Symmetrize.average (frameMetric E)

theorem pureTrace_diag (f : E → ℝ) (x v : E) :
    diag (pureTrace f x) v = f x * ‖v‖^2 := by
  change f x * diag (Symmetrize.average (frameMetric E)) v = _
  rw [Symmetrize.diagonal,frameMetric_diag]

theorem pureTrace_symmetric (f : E → ℝ) (x : E) : Polarization.Symmetric (pureTrace f x) := by
  intro v σ
  exact congrArg (fun t : ℝ => f x * t) (Symmetrize.symmetric (frameMetric E) v σ)

theorem pureTrace_smooth {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (pureTrace f) := hf.smul contDiff_const

theorem pureTrace_smoothOn {f : E → ℝ} {U : Set E} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (pureTrace f) U := hf.smul contDiffOn_const

theorem one_form_zero_of_square [FiniteDimensional ℝ E] (dim : 2 ≤ Module.finrank ℝ E)
    {a : E [×1]→L[ℝ] ℝ} {b : E [×0]→L[ℝ] ℝ}
    (h : ∀ v : E, ‖v‖ = 1 → diag a v ^ 2 = diag b v) : a = 0 := by
  let L := continuousMultilinearCurryFin1 ℝ E ℝ a
  have hi : ¬ Injective L := by
    intro hinj
    have hdim := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) hinj
    rw [Module.finrank_self] at hdim
    omega
  obtain ⟨x,y,hxy,hn⟩ := Function.not_injective_iff.mp hi
  have hnorm (v : E) (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hzero : diag b 0 = 0 := by
    let v := x-y
    have hv : v ≠ 0 := sub_ne_zero.mpr hn
    have hl : L v = 0 := by rw [show v = x-y from rfl,map_sub,hxy,sub_self]
    rw [diag_zero_degree b 0 (‖v‖⁻¹ • v),← h _ (hnorm v hv),← RankTwo.one]
    change L (‖v‖⁻¹ • v) ^ 2 = 0
    rw [map_smul,hl,smul_zero,zero_pow (by decide : 2 ≠ 0)]
  apply (continuousMultilinearCurryFin1 ℝ E ℝ).injective
  rw [map_zero]
  apply ContinuousLinearMap.ext
  intro v
  change L v = 0
  by_cases hv : v = 0
  · rw [hv,map_zero]
  have hz := h _ (hnorm v hv)
  rw [diag_zero_degree b _ 0,hzero,← RankTwo.one] at hz
  change L (‖v‖⁻¹ • v) ^ 2 = 0 at hz
  rw [map_smul,smul_eq_mul] at hz
  exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hz)).resolve_left
    (inv_ne_zero (norm_ne_zero_iff.mpr hv))


open Metric Glancing RayBall
variable [FiniteDimensional ℝ E] {A : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {f : E → ℝ}

/-- Scalar integrals over boundary chords in the original ball. -/
def I₀ (A : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) (f : E → ℝ) (z : E × E) (T : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..T, f (metricFlow A U (t,z)).1

theorem pureTrace_data (ho : IsOpen U) (hu : closedBall (0:E) 1 ⊆ U)
    (hA : SmoothMetric A U) (hz : ∀ z T, BoundaryChord A U z T → I₀ A U f z T = 0) :
    RayBall.TensorZeroData (metricFlow A U) (pureTrace f) := by
  let ψ := metricFlow A U
  have H := metricFlow_spec ho hu hA
  intro z _ hv a b h
  let u := ψ (a,z)
  let T := b-a
  have ht : 0 < T := sub_pos.mpr (h.1.trans h.2.1)
  have hw : ‖u.2‖ = 1 := (H.speed a z).trans hv
  have law (t : ℝ) : ψ (t,u) = ψ (t+a,z) := by
    exact (H.law a t z).trans (congrArg (fun s => ψ (s,z)) (add_comm a t))
  have last : ψ (T,u) = ψ (b,z) := by rw [law,show T + a = b from sub_add_cancel b a]
  have hc : BoundaryChord A U u T := by
    refine ⟨h.2.2.1,hw,ht,?_,?_⟩
    · change (ψ (T,u)).1 ∈ _
      rw [last]
      exact h.2.2.2.1
    · intro t h'
      change (ψ (t,u)).1 ∈ _
      rw [law]
      exact h.2.2.2.2 _ ⟨lt_add_of_pos_left _ h'.1,lt_sub_iff_add_lt.mp h'.2⟩
  let B := fun t : ℝ => diag (pureTrace f (ψ (t,z)).1) (ψ (t,z)).2
  change (∫ t in a..b, B t) = 0
  have eq := intervalIntegral.integral_comp_add_right B (a := 0) (b := T) a
  rw [zero_add,show T+a = b from sub_add_cancel b a] at eq
  rw [← eq]
  refine Eq.trans (intervalIntegral.integral_congr ?_) (hz u T hc)
  intro t _
  change diag (pureTrace f (ψ (t+a,z)).1) (ψ (t+a,z)).2 = f (ψ (t,u)).1
  rw [law,pureTrace_diag,(H.speed (t+a) z).trans hv,one_pow,mul_one]

/-- A vanishing potential has zero derivative in the open ball. -/
theorem pureTrace_zero_of_potential (dim : 2 ≤ Module.finrank ℝ E)
    {g : RankTwo.Frame E} {a : E → E [×1]→L[ℝ] ℝ}
    (ha : ∀ x ∈ ball (0:E) 1, a x = 0)
    (he : EqOn (pureTrace f) (Covariant.ds g a) (ball (0:E) 1)) :
    ∀ x ∈ ball (0:E) 1, f x = 0 := by
  obtain ⟨w,hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank ℝ E)
  let v := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    rw [show v = ‖w‖⁻¹ • w from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  intro x hx
  have hz : a =ᶠ[𝓝 x] (fun _ => 0) := (isOpen_ball.eventually_mem hx).mono fun y hy => ha y hy
  have hd : fderiv ℝ a x = 0 := by rw [hz.fderiv_eq,fderiv_const_apply]
  have h := pureTrace_diag f x v
  rw [hv,one_pow,mul_one,he hx,Covariant.ds,Symmetrize.diagonal] at h
  rw [← h]
  unfold diag
  rw [Covariant.formula]
  simp [hd,ha x hx]

end
end OnePatch.Physical.Geometry.Contour
