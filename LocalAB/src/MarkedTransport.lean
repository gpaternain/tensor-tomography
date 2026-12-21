import ChristoffelSpray

/-! Transport on a neighbourhood of the marked unit direction implies
the cone equation along every necessary real ray by homogeneous scaling. -/
namespace OnePatch.Physical.Geometry.Contour
open Frequency Filter Topology Set Metric
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 120000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : Space V → ℝ × V → ℂ} {r : ℝ}
  {Γ : Acceleration V} {B : Space V → Space V →ₗ[ℝ] Space V →ₗ[ℝ] ℂ}

theorem cone_scale {x v : Space V} {t : ℝ} (ht : t ≠ 0)
    (hd : DifferentiableAt ℝ (coneLift F) (x,t⁻¹ • v))
    (he : fderiv ℝ (coneLift F) (x,t⁻¹ • v)
      (t⁻¹ • v,diagonalAcceleration Γ x (t⁻¹ • v)) = B x (t⁻¹ • v) (t⁻¹ • v)) :
    DifferentiableAt ℝ (coneLift F) (x,v) ∧
    fderiv ℝ (coneLift F) (x,v) (v,diagonalAcceleration Γ x v) = B x v v := by
  let L := fun p : Space V × Space V => (p.1,t⁻¹ • p.2)
  have h : (fun p => t • coneLift F (L p)) = coneLift F := by
    funext p
    change t • Laurent.extend 2 (F p.1) (t⁻¹ * p.2.2.1)
      (t⁻¹ • (p.2.1,p.2.2.2)) = _
    simp [coneLift,Laurent.extend,mul_inv_rev,mul_smul,smul_inv_smul₀ ht,
      mul_inv_cancel_left₀ ht,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr ht)]
  have hL := (hasFDerivAt_id (𝕜 := ℝ) (x,v))
  have d := (hd.hasFDerivAt.comp (x,v) (hL.fst.prodMk (hL.snd.const_smul t⁻¹))).const_smul t
  change HasFDerivAt (fun p => t • coneLift F (L p)) _ (x,v) at d
  rw [h] at d
  refine ⟨d.differentiableAt,?_⟩
  rw [d.fderiv]
  change t • fderiv ℝ (coneLift F) (x,t⁻¹ • v) (v,t⁻¹ • diagonalAcceleration Γ x v) = _
  have hw : (v,t⁻¹ • diagonalAcceleration Γ x v) =
      t • (t⁻¹ • v,diagonalAcceleration Γ x (t⁻¹ • v)) := by
    simp [diagonalAcceleration,map_smul,smul_inv_smul₀ ht]
  rw [hw,map_smul,he]
  simp [map_smul,smul_inv_smul₀ ht,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr ht)]

def MarkedEquation (r : ℝ) (F : Space V → ℝ × V → ℂ) (Γ : Acceleration V)
    (B : Space V → Space V →ₗ[ℝ] Space V →ₗ[ℝ] ℂ) : Prop :=
  ∀ x ∈ ball (0 : Space V) r, ∀ᶠ v in 𝓝 ((0,1,0) : Space V),
    DifferentiableAt ℝ (coneLift F) (x,v) ∧
    fderiv ℝ (coneLift F) (x,v) (v,diagonalAcceleration Γ x v) = B x v v

theorem MarkedEquation.cone (h : MarkedEquation r F Γ B) :
    ConeEquation (ball 0 r) F (diagonalAcceleration Γ) B := by
  intro x hx
  have hb : x.1 ∈ ball 0 r := by
    simp only [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hx ⊢
    exact hx.1
  have hu : Tendsto (fun t : ℝ => t⁻¹ • ((1,t,x.2) : Space V))
      atTop (𝓝 ((0,1,0) : Space V)) := by
    have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
    have hb' : Tendsto (fun t : ℝ => t⁻¹ • x.2) atTop (𝓝 0) := by
      simpa using hi.smul (tendsto_const_nhds (x := x.2))
    apply (hi.prodMk_nhds ((tendsto_const_nhds (x := (1:ℝ))).prodMk_nhds hb')).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp [inv_mul_cancel₀ ht.ne']
  filter_upwards [hu.eventually (h x.1 hb),eventually_gt_atTop (0:ℝ)] with t hh ht
  exact cone_scale ht.ne' hh.1 hh.2

end
end OnePatch.Physical.Geometry.Contour
