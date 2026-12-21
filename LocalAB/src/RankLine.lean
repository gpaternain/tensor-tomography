import CirclePatch

/-! Real linear reconstruction in rank two. The neighbourhood used for the
samples may be arbitrarily small. No derivatives of the Taylor coefficients
with respect to the base variable are assumed. -/
namespace OnePatch.Physical.Geometry.Contour
open Laurent Set Filter Topology
open scoped ContDiff ComplexConjugate
noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
    {P : E → FormalMultilinearSeries ℝ (ℝ × V) ℂ} {F : E → ℝ × V → ℂ}

def line (A : FormalMultilinearSeries ℝ (ℝ × V) ℂ) : ℝ × (ℝ × V) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (term A 0 0).re).coprod
    (Complex.reCLM.comp (continuousMultilinearCurryFin1 ℝ (ℝ × V) ℂ (A 1)))

theorem line_eval (A : FormalMultilinearSeries ℝ (ℝ × V) ℂ) (y : ℝ) (z : ℝ × V) :
    line A (y,z) = y * (term A 0 z).re + (term A 1 z).re := by
  have h₀ : term A 0 0 = term A 0 z := by
    apply congrArg (A 0)
    funext i
    exact Fin.elim0 i
  have h₁ : continuousMultilinearCurryFin1 ℝ (ℝ × V) ℂ (A 1) z = term A 1 z := by
    rw [continuousMultilinearCurryFin1_apply]
    apply congrArg (A 1)
    funext i
    have hi : i = 0 := by omega
    rw [hi]
    rfl
  rw [line,ContinuousLinearMap.coprod_apply,ContinuousLinearMap.comp_apply,h₁,h₀]
  rfl

variable (h : ∀ᶠ w in 𝓝 (p,(0 : ℝ × V)), ∀ (y : ℝ) (z : ℝ × V), y ≠ 0 → y⁻¹ • z = w.2 →
    Laurent.extend 2 (F w.1) y z =
      ∑ n ∈ Finset.range 2, y^(2-1-n) • term (P w.1) n z)
include h

omit [NormedSpace ℝ E] in
theorem rank_line :
    ∀ᶠ w in 𝓝 (p,(0 : ℝ × V)), ∀ (y : ℝ) (z : ℝ × V), y ≠ 0 → y⁻¹ • z = w.2 →
      (Laurent.extend 2 (F w.1) y z).re = line (P w.1) (y,z) := by
  filter_upwards [h] with w hw
  intro y z hy hz
  rw [hw y z hy hz,line_eval]
  simp [Finset.sum_range_succ,Complex.smul_re]

omit h in
private theorem small_scalar {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (z : W) {Q : W → Prop} (hq : ∀ᶠ u in 𝓝 0, Q u) : ∃ t : ℝ, t ≠ 0 ∧ Q (t • z) := by
  have ht : Tendsto (fun t : ℝ => t • z) (𝓝 0) (𝓝 (0 : W)) := by
    simpa using (continuous_id.smul (continuous_const (y := z))).continuousAt
      (x := (0 : ℝ)) |>.tendsto
  have he : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 ∧ Q (t • z) := by
    filter_upwards [self_mem_nhdsWithin,(ht.eventually hq).filter_mono nhdsWithin_le_nhds]
      with t ht' hs
    exact ⟨ht',hs⟩
  exact he.exists

omit h in
private theorem split_apply (b : ℝ × (ℝ × V) →L[ℝ] ℝ) (y : ℝ) (z : ℝ × V)
    (t : ℝ) (ht : t ≠ 0) :
    b (y,z) = y * b (1,0) + t⁻¹ * (b (1,t • z) - b (1,0)) := by
  have he : (y,z) = y • ((1,0) : ℝ × (ℝ × V)) +
      t⁻¹ • (((1,t • z) : ℝ × (ℝ × V)) - (1,0)) := by
    ext <;> simp [inv_smul_smul₀ ht]
  rw [he,map_add,map_smul,map_smul,map_sub,smul_eq_mul,smul_eq_mul]

theorem rank_line_smooth [FiniteDimensional ℝ V]
    (hs : ∀ᶠ z in 𝓝 (0 : ℝ × V), ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ (fun u => (F u z).re) x) :
    ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ (fun u => line (P u)) x := by
  have hh : ∀ᶠ w in 𝓝 (p,(0 : ℝ × V)), (F w.1 w.2).re = line (P w.1) (1,w.2) := by
    filter_upwards [rank_line h] with w hw
    simpa [Laurent.extend] using hw 1 w.2 one_ne_zero (by simp)
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp hh
  have sample : ∀ᶠ z in 𝓝 (0 : ℝ × V), ∀ᶠ x in 𝓝 p,
      ContDiffAt ℝ ∞ (fun u => line (P u) (1,z)) x := by
    filter_upwards [hs,hB] with z hz hBz
    filter_upwards [hz,eventually_eventually_nhds.mpr hA] with x hx hAx
    apply hx.congr_of_eventuallyEq
    filter_upwards [hAx] with u hu
    exact (show (F u z).re = _ from hAB (show (u,z) ∈ A ×ˢ B from ⟨hu,hBz⟩)).symm
  have apply_smooth (v : ℝ × (ℝ × V)) :
      ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ (fun u => line (P u) v) x := by
    obtain ⟨t,ht,hz⟩ := small_scalar v.2 sample
    filter_upwards [sample.self_of_nhds,hz] with x h₁ h₂
    have he : (fun u => line (P u) v) = fun u =>
        v.1 * line (P u) (1,0) + t⁻¹ * (line (P u) (1,t • v.2) - line (P u) (1,0)) :=
      funext fun u => split_apply _ _ _ _ ht
    rw [he]
    exact (contDiffAt_const.mul h₁).add (contDiffAt_const.mul (h₂.sub h₁))
  let d := Module.finrank ℝ (ℝ × (ℝ × V))
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e₁ := ContinuousLinearEquiv.ofFinrankEq (E := ℝ × (ℝ × V)) hd
  let e₂ := (e₁.arrowCongr (1 : ℝ ≃L[ℝ] ℝ)).trans (ContinuousLinearEquiv.piRing (Fin d))
  let f := fun u => line (P u)
  have eval : ∀ᶠ x in 𝓝 p, ∀ i : Fin d, ContDiffAt ℝ ∞ (fun u => e₂ (f u) i) x :=
    eventually_all.mpr fun i => apply_smooth _
  filter_upwards [eval] with x hx
  change ContDiffAt ℝ ∞ f x
  rw [← Function.id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.contDiffAt.comp x (contDiffAt_pi.mpr hx)

end
end OnePatch.Physical.Geometry.Contour
