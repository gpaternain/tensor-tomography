import ContactBaseMotion

/-! The positive radial cone over the sphere chart contains a
neighbourhood of the marked vector. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {c : VelocityChart E V} {w : E × V → ℝ} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s}

namespace VelocityChart

/-- Open image of the angular chart ensures local radial coverage.
The inverse angular map only needs to be continuous. -/
theorem radial_image (c : VelocityChart E V) (v : V) :
    ∀ᶠ u in 𝓝 (c.θ v).val, 0 < ‖u‖ ∧ (c.θ (c.radial u)).val = ‖u‖⁻¹ • u := by
  classical
  let N : E → Vel E := fun u => if h : u = 0 then c.θ 0 else
    ⟨‖u‖⁻¹ • u, by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
  have hn : ‖(c.θ v).val‖ = 1 := (c.θ v).property
  have nz : (c.θ v).val ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have ht : Tendsto N (𝓝 (c.θ v).val) (𝓝 (c.θ v)) := by
    rw [tendsto_subtype_rng]
    have hid : Tendsto (fun x : E => x) (𝓝 (c.θ v).val) (𝓝 (c.θ v).val) := tendsto_id
    have hh := (hid.norm.inv₀ (hn.trans_ne one_ne_zero)).smul hid
    simp only [hn,inv_one,one_smul] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ne_nhds nz] with u hu
    simp only [N,dif_neg hu]
  have hr : range c.θ ∈ 𝓝 (c.θ v) := c.chart.isOpen_range.mem_nhds (mem_range_self _)
  filter_upwards [eventually_ne_nhds nz,ht.eventually (eventually_mem_set.mpr hr)] with u hu hm
  obtain ⟨a,ha⟩ := hm
  have he : (c.θ a).val = ‖u‖⁻¹ • u := by rw [ha]; simp only [N,dif_neg hu]
  have eq : u = ‖u‖ • (c.θ a).val := by
    rw [he,smul_inv_smul₀ (norm_ne_zero_iff.mpr hu)]
  have hpos := norm_pos_iff.mpr hu
  have hrad : c.radial u = a := (congrArg c.radial eq).trans (c.radial_smul a hpos)
  exact ⟨hpos,by rw [hrad,he]⟩

end VelocityChart

namespace FrameTransport

variable [FiniteDimensional ℝ E] (T : FrameTransport c w)

/-- Every neighbourhood of the original mark reaches an open cone
neighbourhood in the adapted tangent coordinates. -/
theorem cone_cover (h : ContactChart.Adapted c p s T.g.σ C)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hi : (T.matrix C.χ p.1).IsInvertible)
    {U : Set (E × V)} (hu : U ∈ 𝓝 p) :
    ∀ᶠ y in 𝓝 ((0 : Space Z),((0,1,0) : Space Z)),
      ∃ z ∈ U, ∃ t : ℝ, 0 < t ∧ T.forward C.χ z = (y.1,t⁻¹ • y.2) := by
  let m := ((0 : Space Z),((0,1,0) : Space Z))
  have hM : ContinuousAt (T.matrix C.χ) p.1 :=
    ((C.smooth.self_of_nhds.fderiv_right (m := ∞) (by simp)).clm_comp
      hσ.self_of_nhds).continuousAt
  obtain ⟨hinv,hlocal⟩ := ContactChart.inverse_near (Z := Z) hM hi
  let u := fun y : Space Z × Space Z => (T.matrix C.χ (C.base y.1)).inverse y.2
  have hx : Tendsto (fun y : Space Z × Space Z => C.base y.1) (𝓝 m) (𝓝 p.1) :=
    C.back.comp continuousAt_fst.tendsto
  have hq : Tendsto u (𝓝 m) (𝓝 (c.θ p.2).val) := by
    have hmark : T.matrix C.χ p.1 (c.θ p.2).val = m.2 := by
      apply (ContactChart.reorder Z).injective
      exact (h.frame p).symm.trans h.axis
    have he : (T.matrix C.χ p.1).inverse m.2 = (c.θ p.2).val :=
      hi.inverse_apply_eq.mpr hmark.symm
    rw [← he]
    exact ContactChart.eval_tendsto (hinv.tendsto.comp hx) continuousAt_snd.tendsto
  have ht : Tendsto (fun y : Space Z × Space Z => (C.base y.1,c.radial (u y)))
      (𝓝 m) (𝓝 p) :=
    hx.prodMk_nhds ((c.tends_radial p.2).comp hq)
  filter_upwards [ht.eventually (eventually_mem_set.mpr hu),hx.eventually hlocal,
    hq.eventually (c.radial_image p.2),
    (continuousAt_fst (p := m)).tendsto.eventually h.right] with y hy hi' hr hb
  refine ⟨(C.base y.1,c.radial (u y)),hy,‖u y‖,hr.1,Prod.ext hb ?_⟩
  have hw : y.2 = T.matrix C.χ (C.base y.1) (u y) := hi'.inverse_apply_eq.mp rfl
  change T.matrix C.χ (C.base y.1) (c.θ (c.radial (u y))).val = ‖u y‖⁻¹ • y.2
  rw [hr.2,map_smul,← hw]

end FrameTransport
end
end OnePatch.Physical.Geometry.Contour
