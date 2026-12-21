import JChartGerm

/-! The slope chart can have arbitrary operator norm. Rescaling the
complex variable and shrinking its ball preserves the joint germ. -/
namespace OnePatch.Midpoint
open OnePatch.Physical.Geometry.Contour
open Metric Filter
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 160000

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}
    {u : X × (Fin k → ℝ) → ℂ}

theorem Joint.rescale (h : Joint u) {c : ℝ} (hc : 1 ≤ c) :
    Joint (fun z : X × (Fin k → ℝ) => u (z.1,c • z.2)) := by
  obtain ⟨W,r,hr,hc₁,hhol,he⟩ := h
  have hcp : 0 < c := lt_of_lt_of_le one_pos hc
  have hy : ball (0 : X) (r/c) ⊆ ball 0 r :=
    ball_subset_ball (div_le_self hr.le hc)
  let L : (Fin k → ℂ) →L[ℂ] (Fin k → ℂ) := (c:ℂ) • ContinuousLinearMap.id ℂ _
  have hm : Set.MapsTo L (ball 0 (r/c)) (ball 0 r) := by
    intro z hz
    rw [mem_ball,dist_zero_right] at hz ⊢
    change ‖(c : ℂ) • z‖ < r
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hcp,mul_comm]
    exact (lt_div_iff₀ hcp).mp hz
  refine ⟨fun z => W (z.1,L z.2),r/c,div_pos hr hcp,?_,?_,?_⟩
  · intro x hx z hz
    exact (hc₁ x (hy hx) (L z) (hm hz)).comp (x,z)
      (contDiff_fst.prodMk ((L.restrictScalars ℝ).contDiff.comp contDiff_snd)).contDiffAt
  · intro x hx
    exact (hhol x (hy hx)).comp L.differentiable.differentiableOn hm
  · intro x hx y hya
    have ht : L (realAngles y) = realAngles (c • y) := by
      funext i
      change (c:ℂ) * y i = ↑(c*y i)
      rw [Complex.ofReal_mul]
    change W (x,L (realAngles y)) = u (x,c • y)
    rw [ht]
    apply he x (hy hx)
    rw [mem_ball,dist_zero_right] at hya ⊢
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hcp,mul_comm]
    exact (lt_div_iff₀ hcp).mp hya

theorem Joint.normalize_chart {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {F : Space Z → ℝ × Z → ℂ} (h : Joint u)
    (A : Space Z →L[ℝ] X) (B : (ℝ × Z) →L[ℝ] (Fin k → ℝ))
    (D : (Fin k → ℝ) →L[ℝ] (ℝ × Z)) (hD : ∀ y, D (B y) = y)
    {r b : ℝ}
    (he : ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 b, u (A x,B y) = F x y) :
    ∃ (v : X × (Fin k → ℝ) → ℂ) (B' : (ℝ × Z) →L[ℝ] (Fin k → ℝ))
      (D' : (Fin k → ℝ) →L[ℝ] (ℝ × Z)), Joint v ∧
      (∀ y, D' (B' y) = y) ∧ ‖B'‖ ≤ 1 ∧
      ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 b, v (A x,B' y) = F x y := by
  let c := max 1 ‖B‖
  have hc : 1 ≤ c := le_max_left _ _
  have hcp : 0 < c := lt_of_lt_of_le one_pos hc
  refine ⟨_,c⁻¹ • B,c • D,h.rescale hc,?_,?_,?_⟩
  · intro y
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      map_smul,hD,smul_inv_smul₀ hcp.ne']
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hcp),one_mul,inv_mul_le_iff₀ hcp]
    exact (B.le_opNorm y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · intro x hx y hy
    rw [ContinuousLinearMap.smul_apply,smul_inv_smul₀ hcp.ne']
    exact he x hx y hy

end
end OnePatch.Midpoint
