import IAFlow

namespace OnePatch.Physical.Geometry.Contour

open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Metric Glancing RayBall
variable [Fact (Module.finrank ℝ E = 2 + 1)] {p : Vel E} {g : Frame E}
    {φ : ℝ × (E × E) → E × E} {ρ : E → ℝ} {R : ℝ}

omit [Fact (Module.finrank ℝ E = 2 + 1)] in
private theorem sphere_curve (v b : E) (hv : ‖v‖ = 1) (hb : ⟪v,b⟫ = 0) :
    ∃ c : ℝ → E, c 0 = v ∧ HasDerivAt c b 0 ∧ ∀ᶠ t in 𝓝 0, ‖c t‖ = 1 := by
  let f := fun t : ℝ => v + t • b
  have f0 : f 0 = v := by simp [f]
  have df : HasDerivAt f b 0 := by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add v
  have dn : HasDerivAt (fun t => ‖f t‖ ^ 2) 0 0 := by simpa only [f0,hb,mul_zero] using df.norm_sq
  have dr : HasDerivAt (fun t => (Real.sqrt (‖f t‖ ^ 2))⁻¹) 0 0 := by
    simpa only [zero_div,neg_zero] using (dn.sqrt (by simp [f0,hv])).inv (by simp [f0,hv])
  refine ⟨fun t => (Real.sqrt (‖f t‖ ^ 2))⁻¹ • f t,by simp [f0,hv],?_,?_⟩
  · simpa [f0,hv] using dr.smul df
  · filter_upwards [df.continuousAt.eventually_ne (show f 0 ≠ 0 by rw [f0]; exact norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero))] with t ht
    rw [Real.sqrt_sq (norm_nonneg _),norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht)]

theorem motion_lift (p : Vel E) (g : Frame E) (skew : ∀ x v, ⟪v,g.Γ x v v⟫ = 0) (z : E × Angles) :
    fderiv ℝ (phase p) z (motion p g z) = geodesicField g (phase p z) := by
  let y := phase p z
  let b := geodesicField g y
  have hv : ‖y.2‖ = 1 := (anglesTo p z.2).property
  have hn : y.2 ≠ p.val := angles_avoid p z.2
  obtain ⟨c,hc,dc,nc⟩ := sphere_curve y.2 b.2 hv (by change ⟪y.2,-g.Γ y.1 y.2 y.2⟫ = 0; rw [inner_neg_right,skew,neg_zero])
  let C := fun t : ℝ => (y.1 + t • b.1,c t)
  have C0 : C 0 = y := by simp [C,hc]
  have dC : HasDerivAt C b 0 :=
    (show HasDerivAt (fun t : ℝ => y.1 + t • b.1) b.1 0 by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const b.1).const_add y.1).prodMk dc
  have dr := ((read_smooth p hv hn).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 dC C0.symm
  have h0 : z = (readPhase p ∘ C) 0 := by rw [comp_apply,C0]; exact (read_phase p z).symm
  have dp := (((phase_smooth p).differentiable (by simp)) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 dr h0
  have he : phase p ∘ readPhase p ∘ C =ᶠ[𝓝 0] C := by
    filter_upwards [nc,dc.continuousAt.eventually_ne (hc.trans_ne hn)] with t ht hn'
    exact phase_read p (z := C t) ht hn'
  exact dp.unique (dC.congr_of_eventuallyEq he)

theorem motion_components (p : Vel E) (g : Frame E) (skew : ∀ x v, ⟪v,g.Γ x v v⟫ = 0) (z : E × Angles) :
    (motion p g z).1 = g.σ z.1 (anglesTo p z.2).val ∧
    fderiv ℝ (fun v => (anglesTo p v).val) z.2 (motion p g z).2 = -(g.Γ z.1 (anglesTo p z.2).val (anglesTo p z.2).val) := by
  have he := motion_lift p g skew z
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk ((((angles_analytic p).differentiable (by simp)) z.2).hasFDerivAt.comp z hasFDerivAt_snd)
  rw [show fderiv ℝ (phase p) z = _ from h.fderiv] at he
  exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

end
end OnePatch.Physical.Geometry.Contour
