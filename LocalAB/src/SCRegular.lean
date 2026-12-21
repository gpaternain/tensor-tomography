import SBase
import SCProject

/-! At each regular point close to the mark, the projective solution is
affine in slope throughout a neighbourhood. The neighbourhood may shrink
with that point. -/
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

theorem FrameTransport.projective_inverse (T : FrameTransport c w)
    (h : ContactChart.Adapted c p s T.g.σ C)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hi : (T.g.σ p.1).IsInvertible) :
    ∀ᶠ y in 𝓝 (0 : Space Z × (ℝ × Z)),
      ContinuousAt (fun z => (C.base z.1,C.dir z)) y ∧
      C.scale y • (c.θ (C.dir y)).val =
        ContactChart.liftSlope (ContactChart.frameMap C.χ T.g.σ) C.base y := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let M := ContactChart.frameMap C.χ T.g.σ
  let φ := ContactChart.liftSlope M C.base
  have hM : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ M x := by
    filter_upwards [C.smooth,hσ] with x hx hσ'
    exact (contDiffAt_const (c := (ContactChart.reorder Z : Space Z →L[ℝ] Velocity Z))).clm_comp
      (T.smooth_matrix hx hσ')
  have h0 : (M p.1).IsInvertible := ContinuousLinearMap.isInvertible_equiv.comp (T.matrix_invertible h)
  obtain ⟨ht,hinv⟩ := ContactChart.inverse_near hM.self_of_nhds.continuousAt h0
  have hq : Tendsto φ (𝓝 0) (𝓝 (c.θ p.2).val) := by
    have he : (M p.1).inverse (1,0) = (c.θ p.2).val :=
      h0.inverse_apply_eq.mpr (h.axis.symm.trans (h.frame p))
    rw [← he]
    exact ContactChart.eval_tendsto (ht.tendsto.comp (C.back.comp continuousAt_fst.tendsto))
      (tendsto_const_nhds.prodMk_nhds continuousAt_snd.tendsto)
  have hb : Tendsto (fun y : Space Z × (ℝ × Z) => C.base y.1) (𝓝 0) (𝓝 p.1) :=
    C.back.comp continuousAt_fst.tendsto
  have he : (fun y => (c.θ (C.dir y)).val) =ᶠ[𝓝 0] fun y => ‖φ y‖⁻¹ • φ y := by
    filter_upwards [hq.eventually (c.radial_image p.2)] with y hy
    rw [h.slope]
    exact hy.2
  filter_upwards [he.eventuallyEq_nhds,hq.eventually (c.radial_image p.2),
    hb.eventually hM,hb.eventually hinv,
    (continuousAt_fst (p := (0 : Space Z × (ℝ × Z)))).tendsto.eventually (T.inverse_smooth h hi)]
      with y hy hn hm hin hb'
  have hc : ContinuousAt (fun z : Space Z × (ℝ × Z) => C.base z.1) y :=
    hb'.continuousAt.comp continuousAt_fst
  have hm' : ContinuousAt (fun x => (M x).inverse) (C.base y.1) :=
    (hin.contDiffAt_map_inverse (n := ∞)).continuousAt.comp hm.continuousAt
  have hd : ContinuousAt φ y :=
    ContactChart.eval_tendsto (hm'.tendsto.comp hc.tendsto)
      (tendsto_const_nhds.prodMk_nhds continuousAt_snd.tendsto)
  have hr : ContinuousAt C.dir y := by
    rw [ContinuousAt,c.chart.tendsto_nhds_iff,tendsto_subtype_rng]
    exact (((hd.norm.inv₀ hn.1.ne').smul hd).congr_of_eventuallyEq hy).tendsto
  refine ⟨hc.prodMk hr,?_⟩
  rw [h.factor,h.slope,hn.2,smul_inv_smul₀ hn.1.ne']

theorem FrameTransport.projective_regular (T : FrameTransport c w)
    (h : ContactChart.Adapted c p s T.g.σ C)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hi : (T.g.σ p.1).IsInvertible) :
    ∀ᶠ x in 𝓝 p, Regular c.fields w x →
      SprayPatch.normalize (T.forward C.χ x) ∈ interior {z | SprayPatch.affine (C.difference w 0) z} := by
  let n := fun x : E × V => (C.χ x.1,(C.v x).1⁻¹ • (C.v x).2)
  let b := fun z : Space Z × (ℝ × Z) => (C.base z.1,C.dir z)
  have hn (x : E × V) : SprayPatch.normalize (T.forward C.χ x) = n x := by
    dsimp only [n]
    rw [h.frame]
    rfl
  have ht : Tendsto n (𝓝 p) (𝓝 0) := C.direction
  have hi' := T.projective_inverse h hσ hi
  filter_upwards [C.inverse,ht.eventually hi',ht.eventually hi'.eventually_nhds]
    with x hx hc he
  rintro ⟨_,⟨a,_,rfl⟩,ha⟩
  rw [hn,mem_interior_iff_mem_nhds]
  have hb : Tendsto b (𝓝 (n x)) (𝓝 x) := by
    have eq : b (n x) = x := Prod.ext hx.1 hx.2.1
    have htx := (show ContinuousAt b (n x) from hc.1).tendsto
    rw [eq] at htx
    exact htx
  let M := ContactChart.frameMap C.χ T.g.σ
  let L := fun y => Complex.ofRealCLM.comp ((a (C.base y)).comp (M (C.base y)).inverse)
  have eq : ∀ᶠ z in 𝓝 (n x), C.difference w 0 z.1 z.2 = L z.1 (1,z.2) := by
    filter_upwards [ha.comp_tendsto hb,he] with z hz hz'
    change w (C.base z.1,C.dir z) = a (C.base z.1) (c.θ (C.dir z)).val at hz
    simp only [ContactChart.difference,Pi.zero_apply,map_zero,sub_zero,hz]
    rw [← smul_eq_mul,← map_smul,hz'.2]
    rfl
  filter_upwards [eq.eventually_nhds] with z hz
  refine ⟨L z.1,?_⟩
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hz

end
end OnePatch.Physical.Geometry.Contour
