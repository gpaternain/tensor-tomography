import RChartNormal

/-! At any marked direction we may take an initial affine support
coordinate. No one-sided support condition is used here. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology OnePatch.Boundary OnePatch.RankTwo
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {c : VelocityChart E V} {w : E × V → ℝ}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]

theorem FrameTransport.initial_normal (T : FrameTransport c w) (p : E × V)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x) (hi : (T.g.σ p.1).IsInvertible)
    (dim : Module.finrank ℝ E = 2 + Module.finrank ℝ Z) :
    ∃ (s : E → ℝ) (C : ContactChart Z c.ev p s), ContactChart.Adapted c p s T.g.σ C ∧
      T.NormalAt C.χ p.1 := by
  let v := T.g.σ p.1 (c.θ p.2).val
  have hv : v ≠ 0 := by
    obtain ⟨e,he⟩ := hi
    unfold v
    rw [← he,ContinuousLinearEquiv.coe_coe]
    exact (map_ne_zero_iff e e.injective).mpr
      (norm_ne_zero_iff.mp ((c.θ p.2).property.trans_ne one_ne_zero))
  obtain ⟨B,_,he⟩ := exists_dual_vector ℝ v hv
  let b : Form E := ‖v‖⁻¹ • B
  have hb : b v = 1 := by
    change ‖v‖⁻¹ * B v = 1
    rw [show B v = ‖v‖ from he,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let K := LinearMap.ker b.toLinearMap
  let S := ContactChart.splitAxis b v hb
  have d₁ : Module.finrank ℝ E = 1 + Module.finrank ℝ K := by
    simpa only [Module.finrank_prod,Module.finrank_self] using S.toLinearEquiv.finrank_eq
  let R : K ≃L[ℝ] ℝ × Z := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod,Module.finrank_self]
    omega)
  let A := S.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prod R)
  let D : E →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ Z).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × Z)).comp (A : E →L[ℝ] ℝ × ℝ × Z))
  have hd (x : E) : D x = (A x).2.1 := rfl
  have hn : D ≠ 0 := by
    have hu := hd (A.symm (0,1,0))
    rw [A.apply_symm_apply] at hu
    intro h
    rw [h] at hu
    exact zero_ne_one hu
  have ht : D v = 0 := by
    rw [hd]
    change (R (S v).2).1 = 0
    rw [show S v = (1,0) from ContactChart.splitAxis_unit b v hb]
    simp
  let s := fun x => D x - D p.1
  have hs : fderiv ℝ s p.1 = D := (D.hasFDerivAt.sub_const _).fderiv
  refine ⟨s,T.exists_normal p s hσ hi dim ?_ (sub_self _) ?_ ?_⟩
  · exact Eventually.of_forall fun _ => (D.contDiff.sub contDiff_const).contDiffAt
  · rw [hs]
    exact hn
  · rw [hs]
    exact ht

end
end OnePatch.Physical.Geometry.Contour
