import SCSmooth
import SCChain

/-! Transport in an arbitrary adapted contact chart without assuming any
complex slope regularity. The input is smoothness of the real homogeneous
lift before the change of chart, locally near the marked vector. -/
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

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]

theorem FrameTransport.projective_equation (T : FrameTransport c w)
    (h : ContactChart.Adapted c p s T.g.σ C)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hΓ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.Γ x)
    (hi : (T.g.σ p.1).IsInvertible)
    (hw : ∀ᶠ z : E × E in 𝓝 (p.1,(c.θ p.2).val),
      ContDiffAt ℝ ∞ (fun z : E × E => ‖z.2‖ * w (z.1,c.radial z.2)) z) :
    (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ (uncurry (C.difference w 0)) z) ∧
    (∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ (T.coordinateAcceleration C.χ ∘ C.base) x) ∧
    ∃ f : Space Z → Space Z →L[ℝ] Space Z →L[ℝ] ℂ,
      ∀ᶠ z : Space Z × (ℝ × Z) in 𝓝 0,
        let v : Space Z := (z.2.1,1,z.2.2)
        let a := T.coordinateAcceleration C.χ (C.base z.1) v v
        fderiv ℝ (uncurry (C.difference w 0)) z (v,(a.1,a.2.2) - a.2.1 • z.2) +
          (a.2.1:ℂ) * C.difference w 0 z.1 z.2 = f z.1 v v := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hF := T.projective_smooth h hσ hi hw
  have hd := real_cone_smooth hF
  have hm := T.matrix_invertible h
  have hM := T.smooth_matrix C.smooth.self_of_nhds hσ.self_of_nhds
  have hinv := (ContactChart.inverse_near (Z := Z) hM.continuousAt hm).2
  refine ⟨hF,?_,?_⟩
  · filter_upwards [T.inverse_smooth h hi, C.back.eventually C.smooth, C.back.eventually hσ,
      C.back.eventually hΓ,C.back.eventually hinv] with y hy hχ hs hg hi'
    exact (T.coordinateAcceleration_smooth hχ hs hg hi').comp y hy
  obtain ⟨B,hsrc⟩ := T.cone_source h 0 hσ hm
  let F := C.difference w 0
  let Γ : Acceleration Z := T.coordinateAcceleration C.χ ∘ C.base
  let U := {z | DifferentiableAt ℝ (coneLift F) (T.forward C.χ z) ∧
      fderiv ℝ (coneLift F) (T.forward C.χ z)
        ((T.forward C.χ z).2,diagonalAcceleration Γ (T.forward C.χ z).1 (T.forward C.χ z).2) =
      B (T.forward C.χ z).1 (T.forward C.χ z).2 (T.forward C.χ z).2}
  have hu : U ∈ 𝓝 p := by
    have e : T.forward C.χ p = (0,(0,1,0)) := by
      have r : T.forward C.χ p = (C.χ p.1,(C.v p).2.1,(C.v p).1,(C.v p).2.2) := by
        rw [h.frame]
        rfl
      rw [r,h.center,h.axis]
      rfl
    have ht : Tendsto (T.forward C.χ) (𝓝 p) (𝓝 (0,(0,1,0))) := by
      rw [← e]
      exact (T.forward_derivative (z := p) C.smooth.self_of_nhds
        hσ.self_of_nhds).1.continuousAt.tendsto
    change ∀ᶠ z in 𝓝 p, z ∈ U
    filter_upwards [C.inverse,(continuousAt_fst (p := p)).tendsto.eventually hinv,
      hsrc,T.cone_motion h 0 contDiff_const hσ,ht.eventually hd]
        with z hz hmx h₂ h₃ hz'
    have d := hz'.differentiableAt (by simp)
    refine ⟨d,?_⟩
    change fderiv ℝ (coneLift F) (T.forward C.χ z)
      ((T.forward C.χ z).2, T.coordinateAcceleration C.χ (C.base (C.χ z.1))
        (T.matrix C.χ z.1 (c.θ z.2).val) (T.matrix C.χ z.1 (c.θ z.2).val)) =
      B (C.χ z.1) (T.matrix C.χ z.1 (c.θ z.2).val) (T.matrix C.χ z.1 (c.θ z.2).val)
    rw [hz.1,T.coordinateAcceleration_eval C.χ _ hmx,h₂]
    exact h₃ d
  have ht : ∀ᶠ y in 𝓝 ((0 : Space Z),((0,1,0) : Space Z)),
      DifferentiableAt ℝ (coneLift F) y ∧
      fderiv ℝ (coneLift F) y (y.2,diagonalAcceleration Γ y.1 y.2) = B y.1 y.2 y.2 := by
    filter_upwards [T.cone_cover h hσ hm hu] with y hy
    obtain ⟨z,hz,t,ht,eq⟩ := hy
    dsimp only [U,Set.mem_setOf_eq] at hz
    rw [eq] at hz
    exact cone_scale ht.ne' hz.1 hz.2
  refine ⟨fun x => continuous_source (B x),?_⟩
  have it : Tendsto (fun z : Space Z × (ℝ × Z) => (z.1,z.2.1,1,z.2.2)) (𝓝 0)
      (𝓝 ((0 : Space Z),((0,1,0) : Space Z))) :=
    continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.fst.tendsto.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds continuousAt_snd.snd.tendsto))
  filter_upwards [it.eventually ht] with z hz
  exact (slope_chain_rule (q := z.2) (x := z.1) hz.1
    (diagonalAcceleration Γ z.1 (z.2.1,1,z.2.2))).trans hz.2

end
end OnePatch.Physical.Geometry.Contour

