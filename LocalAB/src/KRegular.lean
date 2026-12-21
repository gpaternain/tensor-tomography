import KChart
import KScale

/-! In an adapted chart the inverse frame applied to the affine slope
vector is the unit frame direction multiplied by the normalizing scale.
Evaluation of a tensor in all slots absorbs exactly the required power. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 160000

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {c : VelocityChart E V} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s}

namespace FrameTransport

variable (T : FrameTransport c 0)

def chartTensor (C : ContactChart Z c.ev p s) {m : ℕ} (f : E → E [×m]→L[ℝ] ℝ)
    (x : Space Z) : Space Z [×m]→L[ℝ] ℂ :=
  Complex.ofRealCLM.compContinuousMultilinearMap
    ((f (C.base x)).compContinuousLinearMap (fun _ => (T.matrix C.χ (C.base x)).inverse))

private theorem tensor_value {z : Space Z × (ℝ × Z)} (hv : C.scale z • (c.θ (C.dir z)).val =
      (T.matrix C.χ (C.base z.1)).inverse (SprayPatch.dir z.2))
    {m : ℕ} (f : E → E [×m]→L[ℝ] ℝ) :
    C.weighted m (fun x => f x.1 (fun _ => (c.θ x.2).val)) z.1 z.2 =
      T.chartTensor C f z.1 (fun _ => SprayPatch.dir z.2) := by
  change ((C.scale z ^ m * f (C.base z.1) (fun _ => (c.θ (C.dir z)).val) : ℝ) : ℂ) =
    (f (C.base z.1) (fun _ =>
      (T.matrix C.χ (C.base z.1)).inverse (SprayPatch.dir z.2)) : ℂ)
  rw [← hv,(f (C.base z.1)).map_smul_univ (fun _ => C.scale z)
    (fun _ => (c.θ (C.dir z)).val)]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

variable [FiniteDimensional ℝ E]

private theorem weighted_forward (h : ContactChart.Adapted c p s T.g.σ C)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hi : (T.g.σ p.1).IsInvertible) :
    ∀ᶠ z : Space Z × (ℝ × Z) in 𝓝 0,
      C.scale z • T.matrix C.χ (C.base z.1) (c.θ (C.dir z)).val = SprayPatch.dir z.2 ∧
      (T.matrix C.χ (C.base z.1)).IsInvertible := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hM := T.smooth_matrix C.smooth.self_of_nhds hσ.self_of_nhds
  have hinv := (ContactChart.inverse_near (Z := Z) hM.continuousAt (T.matrix_invertible h)).2
  have ht : Tendsto (fun z : Space Z × (ℝ × Z) => C.base z.1) (𝓝 0) (𝓝 p.1) :=
    C.back.comp continuousAt_fst.tendsto
  filter_upwards [T.projective_inverse h hσ hi,ht.eventually hinv] with z hz hz'
  refine ⟨?_,hz'⟩
  have hL : (ContactChart.frameMap C.χ T.g.σ (C.base z.1)).IsInvertible :=
    ContinuousLinearMap.isInvertible_equiv.comp hz'
  have e := hz.2.symm
  rw [ContactChart.liftSlope,hL.inverse_apply_eq,map_smul] at e
  apply (ContactChart.reorder Z).injective
  rw [map_smul]
  exact e.symm

theorem weighted_vector (h : ContactChart.Adapted c p s T.g.σ C)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hi : (T.g.σ p.1).IsInvertible) :
    ∀ᶠ z : Space Z × (ℝ × Z) in 𝓝 0, C.scale z • (c.θ (C.dir z)).val =
      (T.matrix C.χ (C.base z.1)).inverse (SprayPatch.dir z.2) := by
  filter_upwards [T.weighted_forward h hσ hi] with z hz
  symm
  rw [hz.2.inverse_apply_eq,map_smul]
  exact hz.1.symm

theorem weighted_recover (h : ContactChart.Adapted c p s T.g.σ C)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hi : (T.g.σ p.1).IsInvertible) :
    ∀ᶠ z : Space Z × (ℝ × Z) in 𝓝 0,
      SprayPatch.normalize (T.forward C.χ (C.base z.1,C.dir z)) = z := by
  filter_upwards [T.weighted_forward h hσ hi,
    (continuousAt_fst (p := (0 : Space Z × (ℝ × Z)))).tendsto.eventually h.right] with z hz he
  let v := T.matrix C.χ (C.base z.1) (c.θ (C.dir z)).val
  have hscale : C.scale z * v.2.1 = 1 := congrArg (fun r : Space Z => r.2.1) hz.1
  have hq : C.scale z • (v.1,v.2.2) = z.2 := congrArg (fun r : Space Z => (r.1,r.2.2)) hz.1
  exact Prod.ext he (show v.2.1⁻¹ • (v.1,v.2.2) = z.2 by
    rw [inv_eq_of_mul_eq_one_left hscale,hq])

theorem weighted_source (h : ContactChart.Adapted c p s T.g.σ C)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hi : (T.g.σ p.1).IsInvertible) {m : ℕ} (f : E → E [×m]→L[ℝ] ℝ) :
    ∀ᶠ z : Space Z × (ℝ × Z) in 𝓝 0,
      C.weighted m (fun x => f x.1 (fun _ => (c.θ x.2).val)) z.1 z.2 =
        T.chartTensor C f z.1 (fun _ => SprayPatch.dir z.2) :=
  (T.weighted_vector h hσ hi).mono fun _ hz => T.tensor_value hz f

/-- Local tensor regularity gives polynomial end patches for the normalized solution. -/
theorem projective_regular_tensor (h : ContactChart.Adapted c p s T.g.σ C)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hi : (T.g.σ p.1).IsInvertible) (k : ℕ) (w : E × V → ℝ) :
    ∀ᶠ x in 𝓝 p, Regular (c.tensorFields k) w x →
      SprayPatch.normalize (T.forward C.χ x) ∈ interior
        {z | SprayPatchND.tensorEnd (k+1) (C.weighted k w) z} := by
  let n := fun x : E × V => (C.χ x.1,(C.v x).1⁻¹ • (C.v x).2)
  let b := fun z : Space Z × (ℝ × Z) => (C.base z.1,C.dir z)
  have hn (x : E × V) : SprayPatch.normalize (T.forward C.χ x) = n x := by
    dsimp only [n]
    rw [h.frame]
    rfl
  have ht : Tendsto n (𝓝 p) (𝓝 0) := C.direction
  filter_upwards [C.inverse,ht.eventually (T.projective_inverse h hσ hi),
    ht.eventually (T.weighted_vector h hσ hi).eventually_nhds] with x hx hc he
  rintro ⟨_,⟨a,_,rfl⟩,ha⟩
  rw [hn,mem_interior_iff_mem_nhds]
  have hb : Tendsto b (𝓝 (n x)) (𝓝 x) := by
    have eq : b (n x) = x := Prod.ext hx.1 hx.2.1
    have htx := (show ContinuousAt b (n x) from hc.1).tendsto
    rw [eq] at htx
    exact htx
  have eq : ∀ᶠ z in 𝓝 (n x), C.weighted k w z.1 z.2 =
      T.chartTensor C a z.1 (fun _ => SprayPatch.dir z.2) := by
    filter_upwards [ha.comp_tendsto hb,he] with z hz hz'
    change w (C.base z.1,C.dir z) = a (C.base z.1) (fun _ => (c.θ (C.dir z)).val) at hz
    rw [← T.tensor_value hz' a,ContactChart.weighted,ContactChart.weighted,hz]
  filter_upwards [eq.eventually_nhds] with z hz
  refine ⟨T.chartTensor C a z.1,?_⟩
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hz

end FrameTransport
end
end OnePatch.Physical.Geometry.Contour
