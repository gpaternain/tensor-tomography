import ChordAngular
import NormalizedChart

/-! Construction of the projective chart from a base diffeomorphism
and a smooth change of frame. Only pointwise invertibility is required.
Velocities are in the order (y,s,z), with slopes (s/y,z/y). -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology OnePatch.Boundary OnePatch.RankTwo
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace VelocityChart

/-- Positive radial projection into the original sphere chart.
Its value at zero is irrelevant to all the local assertions below. -/
def radial (c : VelocityChart E V) (u : E) : V := by
  classical
  exact if h : u = 0 then 0 else Function.invFun c.θ
    ⟨‖u‖⁻¹ • u, by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

theorem radial_smul (c : VelocityChart E V) (v : V) {a : ℝ} (ha : 0 < a) :
    c.radial (a • (c.θ v).val) = v := by
  have he : ‖a • (c.θ v).val‖ = a := by
    rw [norm_smul,(c.θ v).property,Real.norm_eq_abs,abs_of_pos ha,mul_one]
  have hn := norm_ne_zero_iff.mp (he.trans_ne ha.ne')
  rw [radial,dif_neg hn]
  refine Eq.trans (congrArg (Function.invFun c.θ) (Subtype.ext ?_))
    (Function.leftInverse_invFun c.chart.injective v)
  exact show ‖a • (c.θ v).val‖⁻¹ • a • (c.θ v).val = (c.θ v).val by
    rw [he,inv_smul_smul₀ ha.ne']

theorem tends_radial (c : VelocityChart E V) (v : V) :
    Tendsto c.radial (𝓝 (c.θ v).val) (𝓝 v) := by
  classical
  let N : E → Vel E := fun u => if h : u = 0 then c.θ 0 else
    ⟨‖u‖⁻¹ • u, by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
  have hn : ‖(c.θ v).val‖ = 1 := (c.θ v).property
  have nz : (c.θ v).val ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have ht : Tendsto N (𝓝 (c.θ v).val) (𝓝 (c.θ v)) := by
    rw [tendsto_subtype_rng]
    have hid : Tendsto (fun x : E => x) (𝓝 (c.θ v).val) (𝓝 (c.θ v).val) := tendsto_id
    have hh := (hid.norm.inv₀ (show ‖id (c.θ v).val‖ ≠ 0 from hn.trans_ne one_ne_zero)).smul hid
    simp only [hn,inv_one,one_smul] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ne_nhds nz] with u hu
    simp only [N,dif_neg hu]
  have hi : Tendsto (Function.invFun c.θ) (𝓝 (c.θ v)) (𝓝 v) := by
    rw [← c.chart.map_nhds_eq,tendsto_map'_iff]
    have e : Function.invFun c.θ ∘ c.θ = id := funext (Function.leftInverse_invFun c.chart.injective)
    rw [e]
    exact tendsto_id
  refine (hi.comp ht).congr' ?_
  filter_upwards [eventually_ne_nhds nz] with u hu
  simp only [Function.comp_apply,radial,N,dif_neg hu]

end VelocityChart

namespace ContactChart

theorem eval_tendsto {α : Type} {l : Filter α} {f : α → E →L[ℝ] Z} {w : α → E}
    {a : E →L[ℝ] Z} {b : E} (hf : Tendsto f l (𝓝 a)) (hw : Tendsto w l (𝓝 b)) :
    Tendsto (fun i => f i (w i)) l (𝓝 (a b)) := by
  have hc : Continuous (fun x : (E →L[ℝ] Z) × E => x.1 x.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto (a,b)).comp (hf.prodMk_nhds hw)

variable [CompleteSpace E]

/-- Invertibility near the centre follows even from continuity of the
totalized inverse, since it vanishes at singular operators. -/
theorem inverse_near {p : E} {L : E → E →L[ℝ] Velocity Z}
    (hs : ContinuousAt L p) (hi : (L p).IsInvertible) :
    ContinuousAt (fun x => (L x).inverse) p ∧
      ∀ᶠ x in 𝓝 p, (L x).IsInvertible := by
  have ht : ContinuousAt (fun x => (L x).inverse) p :=
    (hi.contDiffAt_map_inverse (n := ∞)).continuousAt.comp hs
  have hn : (L p).inverse ≠ 0 := by
    obtain ⟨e,he⟩ := hi
    rw [← he,ContinuousLinearMap.inverse_equiv]
    intro h
    have hh : e.symm (1,0) = e.symm 0 := by
      change (e.symm : Velocity Z →L[ℝ] E) (1,0) = (e.symm : Velocity Z →L[ℝ] E) 0
      rw [h]
      rfl
    exact one_ne_zero (congrArg Prod.fst (e.symm.injective hh))
  refine ⟨ht,?_⟩
  filter_upwards [ht.tendsto.eventually_ne hn] with x hx
  by_contra h
  exact hx (ContinuousLinearMap.inverse_of_not_isInvertible h)

/-- Unnormalized lift to the orthonormal frame. -/
def liftSlope (L : E → E →L[ℝ] Velocity Z) (base : Space Z → E)
    (y : Space Z × (ℝ × Z)) :=
  (L (base y.1)).inverse (1,y.2)

omit [CompleteSpace E] in
theorem liftSlope_forward {L : E → E →L[ℝ] Velocity Z} {base : Space Z → E}
    {x : E} {u : E} {b : Space Z} (hb : base b = x)
    (hi : (L x).IsInvertible) (hn : (L x u).1 ≠ 0) :
    liftSlope L base (b,(L x u).1⁻¹ • (L x u).2) = (L x u).1⁻¹ • u := by
  unfold liftSlope
  dsimp only
  rw [hb,hi.inverse_apply_eq,map_smul]
  exact Prod.ext (inv_mul_cancel₀ hn).symm rfl

/-- The chart uses the actual base differential times the frame as L
(in the order y,s,z). Its pull is precomposition by L. -/
def ofLinear (c : VelocityChart E V) (p : E × V) (s : E → ℝ)
    (χ : E → Space Z) (base : Space Z → E) (L : E → E →L[ℝ] Velocity Z)
    (hχ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ χ x) (hz : χ p.1 = 0)
    (hb : Tendsto base (𝓝 0) (𝓝 p.1)) (hl : ∀ᶠ y in 𝓝 0, s (base y) = y.1)
    (hinv : ∀ᶠ x in 𝓝 p.1, base (χ x) = x)
    (hL : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ L x) (hi : (L p.1).IsInvertible)
    (hdir : L p.1 (c.θ p.2).val = (1,0)) : ContactChart Z c.ev p s := by
  have ht := (inverse_near hL.self_of_nhds.continuousAt hi).1
  have hh := (inverse_near hL.self_of_nhds.continuousAt hi).2
  have hq : Tendsto (liftSlope L base) (𝓝 0) (𝓝 (c.θ p.2).val) := by
    have e : (L p.1).inverse (1,0) = (c.θ p.2).val := hi.inverse_apply_eq.mpr hdir.symm
    rw [← e]
    exact eval_tendsto (ht.tendsto.comp (hb.comp continuousAt_fst.tendsto))
      (tendsto_const_nhds.prodMk_nhds continuousAt_snd.tendsto)
  let v := fun x : E × V => L x.1 (c.θ x.2).val
  have hv : Tendsto v (𝓝 p) (𝓝 ((1,0) : Velocity Z)) := by
    rw [← hdir]
    exact eval_tendsto (hL.self_of_nhds.continuousAt.tendsto.comp continuousAt_fst.tendsto)
      ((c.analytic p.2 (mem_univ _)).continuousAt.tendsto.comp continuousAt_snd.tendsto)
  refine {
    χ := χ
    v := v
    pull := fun x => (ContinuousLinearMap.compL ℝ E (Velocity Z) ℝ).flip (L x)
    base := base
    dir := c.radial ∘ liftSlope L base
    scale := fun y => ‖liftSlope L base y‖
    back := hb
    backDir := (c.tends_radial _).comp hq
    level := hl
    smooth := hχ
    smoothPull := ?_
    direction := ?_
    action := Eventually.of_forall (fun _ _ => rfl)
    inverse := ?_ }
  · filter_upwards [hL] with x hx
    let B : (E →L[ℝ] Velocity Z) →L[ℝ] (Velocity Z →L[ℝ] ℝ) →L[ℝ] Form E :=
      (ContinuousLinearMap.compL ℝ E (Velocity Z) ℝ).flip
    exact (ContinuousLinearMap.contDiff (F := (Velocity Z →L[ℝ] ℝ) →L[ℝ] Form E) B).contDiffAt.comp x hx
  · have hs := (hv.fst_nhds.inv₀ (show (1:ℝ) ≠ 0 from one_ne_zero)).smul hv.snd_nhds
    have hy := hχ.self_of_nhds.continuousAt.tendsto.comp (continuousAt_fst (p := p)).tendsto
    rw [hz] at hy
    simpa only [inv_one,one_smul] using hy.prodMk_nhds hs
  · filter_upwards [(continuousAt_fst (p := p)).tendsto.eventually hinv,(continuousAt_fst (p := p)).tendsto.eventually hh,
      hv.fst_nhds.eventually_const_lt zero_lt_one] with x hx hi' hp
    have e := liftSlope_forward (u := (c.θ x.2).val) hx hi' hp.ne'
    change liftSlope L base (χ x.1,(v x).1⁻¹ • (v x).2) = (v x).1⁻¹ • (c.θ x.2).val at e
    refine ⟨hx,?_,?_⟩
    · rw [Function.comp_apply,e,c.radial_smul _ (inv_pos.mpr hp)]
    · rw [e,norm_smul,(c.θ x.2).property,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
        mul_one,mul_inv_cancel₀ hp.ne']

end ContactChart
end
end OnePatch.Physical.Geometry.Contour
