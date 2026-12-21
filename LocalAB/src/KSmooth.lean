import KChart
import NProjective

/-! Smoothness of the degree-k homogeneous normalization and of
the acceleration in the chosen base coordinates. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 160000

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {c : VelocityChart E V} {w : E × V → ℝ} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s}

variable [FiniteDimensional ℝ E]

theorem FrameTransport.weighted_smooth (T : FrameTransport c 0) (k : ℕ)
    (h : ContactChart.Adapted c p s T.g.σ C)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hi : (T.g.σ p.1).IsInvertible)
    (hw : ∀ᶠ z : E × E in 𝓝 (p.1,(c.θ p.2).val),
      ContDiffAt ℝ ∞ (fun z : E × E => ‖z.2‖^k * w (z.1,c.radial z.2)) z) :
    ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ (uncurry (C.weighted k w)) z := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L := ContactChart.frameMap C.χ T.g.σ
  let φ := ContactChart.liftSlope L C.base
  have hL : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ L x := by
    filter_upwards [C.smooth,hσ] with x hx hy
    exact (contDiffAt_const (c := (ContactChart.reorder Z : Space Z →L[ℝ] Velocity Z))).clm_comp
      ((hx.fderiv_right (m := ∞) (by simp)).clm_comp hy)
  have hiL : (L p.1).IsInvertible :=
    ContinuousLinearMap.isInvertible_equiv.comp (T.matrix_invertible h)
  obtain ⟨ht,hlin⟩ := ContactChart.inverse_near hL.self_of_nhds.continuousAt hiL
  have hbase := T.inverse_smooth h hi
  have hv : Tendsto φ (𝓝 0) (𝓝 (c.θ p.2).val) := by
    have e : (L p.1).inverse (1,0) = (c.θ p.2).val :=
      hiL.inverse_apply_eq.mpr (h.axis.symm.trans (h.frame p))
    rw [← e]
    exact ContactChart.eval_tendsto (ht.tendsto.comp (C.back.comp continuousAt_fst.tendsto))
      (tendsto_const_nhds.prodMk_nhds continuousAt_snd.tendsto)
  have hb : Tendsto (fun z : Space Z × (ℝ × Z) => C.base z.1) (𝓝 0) (𝓝 p.1) :=
    C.back.comp continuousAt_fst.tendsto
  have he : uncurry (C.weighted k w) = Complex.ofRealCLM ∘
      (fun z : E × E => ‖z.2‖^k * w (z.1,c.radial z.2)) ∘
        (fun z : Space Z × (ℝ × Z) => (C.base z.1,φ z)) := by
    funext z
    simp [uncurry, ContactChart.weighted,h.factor,h.slope,φ,L]
  rw [he]
  filter_upwards [(hb.prodMk_nhds hv).eventually hw, hb.eventually hL, hb.eventually hlin,
    (continuousAt_fst (p := (0 : Space Z × (ℝ × Z)))).tendsto.eventually hbase]
      with z hz hl hin hβ
  change (L (C.base z.1)).IsInvertible at hin
  change ContDiffAt ℝ ∞ L (C.base z.1) at hl
  have hm₁ : ContDiffAt ℝ ∞ (fun x => (L x).inverse) (C.base z.1) :=
    (hin.contDiffAt_map_inverse (n := ∞)).comp _ hl
  have hm : ContDiffAt ℝ ∞ (fun y : Space Z × (ℝ × Z) => (L (C.base y.1)).inverse) z :=
    (hm₁.comp (f := C.base) z.1 hβ).comp z contDiffAt_fst
  have hv' : ContDiffAt ℝ ∞ φ z :=
    hm.clm_apply ((contDiffAt_const (c := (1:ℝ))).prodMk contDiffAt_snd)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
    (hz.comp z ((hβ.comp z contDiffAt_fst).prodMk hv'))


theorem FrameTransport.acceleration_germ [FiniteDimensional ℝ Z] (T : FrameTransport c 0)
    (h : ContactChart.Adapted c p s T.g.σ C)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hΓ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.Γ x)
    (hi : (T.g.σ p.1).IsInvertible) :
    SprayPatch.GermA (T.coordinateAcceleration C.χ ∘ C.base) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hm := T.matrix_invertible h
  have hM := T.smooth_matrix C.smooth.self_of_nhds hσ.self_of_nhds
  have hinv := (ContactChart.inverse_near (Z := Z) hM.continuousAt hm).2
  filter_upwards [T.inverse_smooth h hi, C.back.eventually C.smooth, C.back.eventually hσ,
    C.back.eventually hΓ,C.back.eventually hinv] with y hy hχ hs hg hi'
  exact (T.coordinateAcceleration_smooth hχ hs hg hi').comp y hy

end
end OnePatch.Physical.Geometry.Contour
