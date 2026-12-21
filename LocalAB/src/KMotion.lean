import KChart
import KPath

/-! The equation on the image of a lifted unit velocity.
The input is a general smooth function on a velocity chart. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open SprayPatch (field speed)
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {c : VelocityChart E V} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s} [FiniteDimensional ℝ E]

/-- Homogeneity k of the primitive induces homogeneity k+1 of the source.
The geodesic field is needed only on the original velocity chart. -/
theorem FrameTransport.degree_motion (T : FrameTransport c 0)
    (h : ContactChart.Adapted c p s T.g.σ C)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    {k : ℕ} {u g : E × V → ℝ}
    (hu : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z ∧ fderiv ℝ u z (T.X z) = g z)
    (hs : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ (uncurry (C.weighted k u)) z) :
    ∀ᶠ z in 𝓝 p,
      let A := T.coordinateAcceleration C.χ ∘ C.base
      let q := SprayPatch.normalize (T.forward C.χ z)
      fderiv ℝ (uncurry (C.weighted k u)) q (field A q) +
        ((k : ℂ) * (speed A q : ℂ)) * C.weighted k u q.1 q.2 =
        C.weighted (k+1) g q.1 q.2 := by
  let A := T.coordinateAcceleration C.χ ∘ C.base
  let ξ := T.forward C.χ
  let n := SprayPatch.normalize ∘ ξ
  have he (z : E × V) : ξ z = (C.χ z.1,(C.v z).2.1,(C.v z).1,(C.v z).2.2) := by
    rw [h.frame]
    rfl
  have ht : Tendsto n (𝓝 p) (𝓝 0) := by
    refine C.direction.congr' (Eventually.of_forall fun z => ?_)
    rw [show n z = SprayPatch.normalize (ξ z) from rfl,he]
    rfl
  have hw (j : ℕ) (w : E × V → ℝ) :
      ∀ᶠ z in 𝓝 p, ((ξ z).2.2.1 : ℂ)^j * uncurry (C.weighted j w) (n z) = ↑(w z) := by
    filter_upwards [C.weighted_inverse j w] with z hz
    rw [show n z = SprayPatch.normalize (ξ z) from rfl,he]
    exact hz
  have hn : ∀ᶠ z in 𝓝 p, (ξ z).2.2.1 ≠ 0 := by
    filter_upwards [C.inverse] with z hz
    rw [he]
    exact left_ne_zero_of_mul (hz.2.2.trans_ne one_ne_zero)
  have hm := T.smooth_matrix C.smooth.self_of_nhds hσ.self_of_nhds
  have hinv := (ContactChart.inverse_near (Z := Z) hm.continuousAt (T.matrix_invertible h)).2
  have hproj : Tendsto Prod.fst (𝓝 p) (𝓝 p.1) := continuousAt_fst.tendsto
  filter_upwards [hu,ht.eventually hs,(hw k u).eventually_nhds,hw (k+1) g,hn,
    hproj.eventually C.smooth,hproj.eventually hσ,hproj.eventually hinv,C.inverse]
    with z hz hf hi hsrc hne hχ hσ' hM hz'
  let v := fun t : ℝ => z + t • T.X z
  have hv : HasDerivAt v (T.X z) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (T.X z)).const_add z)
  have hv0 : v 0 = z := by simp [v]
  have vt : Tendsto v (𝓝 0) (𝓝 z) := hv0 ▸ hv.continuousAt.tendsto
  obtain ⟨hd,hd'⟩ := T.forward_derivative (z := z) hχ hσ'
  let x := ξ ∘ v
  have hx0 : x 0 = ξ z := congrArg ξ hv0
  have hx : HasDerivAt x ((x 0).2,A (x 0).1 (x 0).2 (x 0).2) 0 := by
    rw [hx0]
    have hd'' := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv hv0.symm
    rw [hd'] at hd''
    change HasDerivAt x ((ξ z).2,T.coordinateAcceleration C.χ (C.base (C.χ z.1))
      (T.matrix C.χ z.1 (c.θ z.2).val) (T.matrix C.χ z.1 (c.θ z.2).val)) 0
    rw [hz'.1,T.coordinateAcceleration_eval C.χ _ hM]
    exact hd''
  have hx' : (x 0).2.2.1 ≠ 0 := hx0 ▸ hne
  have hF : DifferentiableAt ℝ (uncurry (C.weighted k u)) (SprayPatch.normalize (x 0)) := by
    rw [hx0]
    exact hf.differentiableAt (by simp)
  have hD := SprayPatch.weighted_derivative hx hx' k hF
  have hU := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
    (hz.1.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv hv0.symm)
  rw [hz.2] at hU
  have hrat := hD.unique (hU.congr_of_eventuallyEq (vt.eventually hi))
  rw [hx0] at hrat
  exact mul_left_cancel₀ (pow_ne_zero (k+1) (Complex.ofReal_ne_zero.mpr hne))
    (hrat.trans hsrc.symm)

end
end OnePatch.Physical.Geometry.Contour

