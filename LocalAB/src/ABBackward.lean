import ABForward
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


variable [FiniteDimensional ℝ Z]

/-- Apply the analytic radial inverse to the unnormalized slope lift.
The homogeneous factor is analytic off zero. -/
theorem FrameTransport.weighted_extension (T : FrameTransport c 0)
    (h : ContactChart.Adapted c p s T.g.σ C)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hi : (T.g.σ p.1).IsInvertible)
    (hc : AnalyticAt ℝ c.radial (c.θ p.2).val)
    (hu : Mixed u p) (k : ℕ) : SingleExtension (C.weighted k u) := by
  let m := Module.finrank ℝ (ℝ × Z)
  let B : (ℝ × Z) ≃L[ℝ] (Fin m → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [m])
  refine Mixed.singleExtension B ?_ (fun _ _ => rfl)
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L := ContactChart.frameMap C.χ T.g.σ
  let P : Space Z × (Fin m → ℝ) := 0
  let φ := fun z : Space Z × (Fin m → ℝ) => ContactChart.liftSlope L C.base (z.1,B.symm z.2)
  have hL := C.frame_smooth hσ
  have hiL : (L p.1).IsInvertible :=
    ContinuousLinearMap.isInvertible_equiv.comp (T.matrix_invertible h)
  have hinv := (ContactChart.inverse_near hL.self_of_nhds.continuousAt hiL).2
  have hbase := T.inverse_smooth h hi
  have hM : ∀ᶠ y in 𝓝 (0 : Space Z), ContDiffAt ℝ ∞ (fun x => (L (C.base x)).inverse) y := by
    filter_upwards [hbase,C.back.eventually hL,C.back.eventually hinv] with y hy hs hi'
    exact ((hi'.contDiffAt_map_inverse (n := ∞)).comp _ hs).comp y hy
  have hφ : MixedMap φ P := by
    have ha : AnalyticAt ℝ (fun q => ((1:ℝ),B.symm q)) P.2 :=
      analyticAt_const.prod ((B.symm.toContinuousLinearMap).analyticAt _)
    exact (MixedMap.of_analytic (p := P) ha).apply_smooth hM
  have hb : C.base 0 = p.1 := by rw [← h.center]; exact C.inverse.self_of_nhds.1
  have h0 : φ P = (c.θ p.2).val := by
    change (L (C.base 0)).inverse (1,B.symm 0) = _
    rw [hb,map_zero]
    exact hiL.inverse_apply_eq.mpr (h.axis.symm.trans (h.frame p))
  have hn : φ P ≠ 0 := by
    rw [h0]
    exact norm_ne_zero_iff.mp ((c.θ p.2).property.trans_ne one_ne_zero)
  have hr : AnalyticAt ℝ c.radial (φ P) := by rw [h0]; exact hc
  have hcenter : (C.base P.1,c.radial (φ P)) = p := by
    change (C.base 0,c.radial (φ P)) = p
    rw [hb,h0,show c.radial (c.θ p.2).val = p.2 by
      simpa using c.radial_smul p.2 one_pos]
  have hu' : Mixed u (C.base P.1,c.radial (φ P)) := by rw [hcenter]; exact hu
  have hw := Mixed.pull (p := P) (a := C.base) (g := fun z => c.radial (φ z)) hu' hbase
    (fun i => (hφ.post hr) (ContinuousLinearMap.proj i))
  have hh := ((hφ.analytic_comp (analytic_norm_nonzero hn)).pow k).mul hw
  simpa only [ContactChart.weighted,h.factor,h.slope,Complex.ofReal_re,φ,L,P] using hh

end
end OnePatch.Physical.Geometry.Contour

