import ABPull
import ABTensor
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6500

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ}
    {c : VelocityChart E (Fin n → ℝ)} {u : E × (Fin n → ℝ) → ℝ}
    {p : E × (Fin n → ℝ)} {s : E → ℝ}
    {k : ℕ} {f : E → E [×(k+1)]→L[ℝ] ℝ}

variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {C : ContactChart Z c.ev p s} {σ : E → E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
theorem ContactChart.frame_smooth (C : ContactChart Z c.ev p s)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ σ x) :
    ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ (ContactChart.frameMap C.χ σ) x := by
  filter_upwards [C.smooth,hσ] with x hx hy
  exact (contDiffAt_const (c := (ContactChart.reorder Z : Space Z →L[ℝ] Velocity Z))).clm_comp
    ((hx.fderiv_right (m := ∞) (by simp)).clm_comp hy)

/-- From homogeneous projective coordinates to the original sphere.
The leading velocity component d is one at the mark. -/
theorem ContactChart.Adapted.angular_germ
    (h : ContactChart.Adapted c p s σ C)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ σ x)
    (hw : JointChart (C.weighted k u)) : Mixed u p := by
  obtain ⟨m,B,hb⟩ := hw.toMixed (fun _ _ => rfl)
  have hv : MixedMap C.v p := by
    have he : C.v = fun z => ContactChart.frameMap C.χ σ z.1 (c.θ z.2).val :=
      funext h.frame
    rw [he]
    exact (MixedMap.of_analytic (f := fun v => (c.θ v).val)
      (c.analytic p.2 (mem_univ _))).apply_smooth (C.frame_smooth hσ)
  let d := fun z => (C.v z).1
  let q := fun z => (d z)⁻¹ • (C.v z).2
  have hd : Mixed d p := hv (ContinuousLinearMap.fst ℝ ℝ (ℝ × Z))
  have hn : d p ≠ 0 := by simp [d,h.axis]
  have hq : MixedMap q p :=
    (hv.linear (ContinuousLinearMap.snd ℝ ℝ (ℝ × Z))).smul (hd.inv hn)
  have hc : (C.χ p.1,B (q p)) = 0 := by simp [h.center,q,h.axis]
  rw [← hc] at hb
  have hg := Mixed.pull (p := p) (a := C.χ) (g := fun z => B (q z)) hb C.smooth
    (fun i => (hq.linear B.toContinuousLinearMap) (ContinuousLinearMap.proj i))
  apply ((hd.pow k).mul hg).congr
  filter_upwards [C.weighted_inverse k u] with z hz
  rw [B.symm_apply_apply]
  rw [← Complex.ofReal_pow] at hz
  simpa only [d,q,Complex.re_ofReal_mul,Complex.ofReal_re] using congrArg Complex.re hz

end
end OnePatch.Physical.Geometry.Contour

