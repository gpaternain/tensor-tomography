import KSBase

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000
variable {E V Z : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {c : VelocityChart E V} {u : E × V → ℝ} {p : E × V} {s : E → ℝ}
  {C : ContactChart Z c.ev p s} [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]
  {f : E → ℝ}

theorem FrameTransport.scalar_local_joint (T : FrameTransport c 0)
    (h : ContactChart.Adapted c p s T.g.σ C)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hΓ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.Γ x)
    (hi : (T.g.σ p.1).IsInvertible)
    (hw : ∀ᶠ z : E × E in 𝓝 (p.1,(c.θ p.2).val),
      ContDiffAt ℝ ∞ (fun z : E × E => u (z.1,c.radial z.2)) z)
    (hu : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z ∧ fderiv ℝ u z (T.X z) = f z.1)
    {γ₀ : ℝ → E × V} {a : ℝ} (hp : γ₀ a = p)
    (vel : ∀ᶠ t in 𝓝 a, HasDerivAt γ₀ (T.X (γ₀ t)) t)
    (his : ∀ᶠ t in 𝓝 a, t ≠ a → ∀ᶠ z in 𝓝 (γ₀ t), u z = 0) :
    JointChart (C.weighted 1 u) := by
  have hn : ∀ᶠ z : E × E in 𝓝 (p.1,(c.θ p.2).val), z.2 ≠ 0 :=
    (continuousAt_snd (p := (p.1,(c.θ p.2).val))).eventually_ne
      (norm_ne_zero_iff.mp ((c.θ p.2).property.trans_ne one_ne_zero))
  refine T.tensor_joint_at_mark (k := 1) (f := pureTrace f) h hσ hΓ hi ?_ ?_ hp vel ?_
  · filter_upwards [hw,hn] with z hz hz'
    exact ((contDiffAt_snd.norm ℝ hz').pow 1).mul hz
  · filter_upwards [hu] with z hz
    refine ⟨hz.1,hz.2.trans ?_⟩
    change f z.1 = diag (pureTrace f z.1) (c.θ z.2).val
    rw [pureTrace_diag,(c.θ z.2).property,one_pow,mul_one]
  · filter_upwards [his] with t ht
    intro ht'
    refine ⟨0,⟨fun _ => 0,contDiff_const,?_⟩,ht ht'⟩
    rfl


/-- Constancy of the square on a velocity germ suffices. -/
theorem one_form_zero_of_square_germ (dim : 2 ≤ Module.finrank ℝ E)
    {v : Vel E} {a : E [×1]→L[ℝ] ℝ} {b : E [×0]→L[ℝ] ℝ}
    (h : ∀ᶠ z in 𝓝 v, diag a z.val ^ 2 = diag b z.val) : a = 0 := by
  let L := continuousMultilinearCurryFin1 ℝ E ℝ a
  let A : E [×2]→L[ℝ] ℝ := ContinuousLinearMap.uncurryLeft (L.smulRight a)
  let B := pureTrace (fun _ : E => diag b 0) (0 : E)
  have he (x : E) : diag A x = diag a x ^ 2 := by
    change L x * diag a x = _
    simp only [sq, ← RankTwo.one, L]
  have hb (x : E) (hx : ‖x‖ = 1) : diag B x = diag b x := by
    unfold B
    rw [pureTrace_diag,hx,one_pow,mul_one,diag_zero_degree b 0 x]
  have H : diag A = diag B := by
    apply OnePatch.Fibre.determine A B v
    filter_upwards [h] with z hz
    rw [he,hb _ z.property,hz]
  apply one_form_zero_of_square dim (b := b)
  intro x hx
  rw [← he,H,hb x hx]

/-- The two positive-rank local conclusions needed in the scalar case. -/
theorem scalar_zero_of_regular_pair (dim : 2 ≤ Module.finrank ℝ E)
    (h : Regular (c.tensorFields 1) u p)
    (hsq : Regular (c.tensorFields 0) (fun z => u z ^ 2) p) :
    ∀ᶠ z in 𝓝 p, u z = 0 := by
  obtain ⟨_,⟨a,_,rfl⟩,ha⟩ := h
  obtain ⟨_,⟨b,_,rfl⟩,hb⟩ := hsq
  filter_upwards [ha.eventuallyEq_nhds,hb.eventuallyEq_nhds] with z hz hzs
  have HH : a z.1 = 0 := by
    refine one_form_zero_of_square_germ dim (v := c.θ z.2) (b := b z.1) ?_
    rw [← c.chart.map_nhds_eq,eventually_map]
    have ht : Tendsto (fun v : V => (z.1,v)) (𝓝 z.2) (𝓝 z) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually hz,ht.eventually hzs] with v hv he
    exact (congrArg (fun t : ℝ => t ^ 2) hv.symm).trans he
  change u z = 0
  have he : u z = diag (a z.1) (c.θ z.2).val := hz.eq_of_nhds
  rw [he,HH]; rfl

#print axioms FrameTransport.scalar_local_joint
#print axioms scalar_zero_of_regular_pair
end
end OnePatch.Physical.Geometry.Contour

