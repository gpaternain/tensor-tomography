import KSubtract
import SCTransport

/-! Smoothness of the real homogeneous primitive passes to its normalized
remainder in every angular chart, even if the inverse angular chart is
only continuous. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Projection OnePatch.Ray
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 160000

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {u : E × Vel E → ℝ}

/-- Smoothness of the positive homogeneous extension away from zero. -/
structure TensorPrimitive (k : ℕ) (u : E × Vel E → ℝ) where
  U : E × E → ℝ
  smooth : ∀ z : E × E, z.2 ≠ 0 → ContDiffAt ℝ ∞ U z
  homogeneous : ∀ x : E, ∀ v : Vel E, ∀ r : ℝ, 0 < r → U (x,r • v.val) = r^k * u (x,v)

namespace TensorPrimitive

variable {k : ℕ} (P : TensorPrimitive k u)

theorem unit (x : E) (v : Vel E) : P.U (x,v.val) = u (x,v) := by
  simpa using P.homogeneous x v 1 one_pos

omit [NormedSpace ℝ E] in
private theorem nz (v : Vel E) : v.val ≠ 0 :=
  norm_ne_zero_iff.mp ((show ‖v.val‖ = 1 from v.property).trans_ne one_ne_zero)

include P in
theorem continuous : Continuous u := by
  have he : u = P.U ∘ (fun z : E × Vel E => (z.1,z.2.val)) :=
    funext fun z => (P.unit _ _).symm
  rw [he,continuous_iff_continuousAt]
  intro z
  exact (P.smooth _ (nz z.2)).continuousAt.comp
    (continuousAt_fst.prodMk (continuous_subtype_val.continuousAt.comp continuousAt_snd))

include P in
theorem samples (v : Vel E) : ContDiff ℝ ∞ (fun x => u (x,v)) := by
  have he : (fun x => u (x,v)) = P.U ∘ (fun x => (x,v.val)) :=
    funext fun x => (P.unit _ _).symm
  rw [he,contDiff_iff_contDiffAt]
  intro x
  exact (P.smooth _ (nz v)).comp x (contDiffAt_id.prodMk contDiffAt_const)

def normalize (s : Sampler E k) : TensorPrimitive k (Ray.remainder s u) := by
  let a : E → E [×k]→L[ℝ] ℝ := fun x => s.coeff (fun w => u (x,w))
  have ha : ContDiff ℝ ∞ a :=
    contDiff_iff_contDiffAt.mpr fun _ => s.smooth (w := u) fun r => (P.samples r).contDiffAt
  refine ⟨fun z => P.U z - diag (a z.1) z.2,?_,?_⟩
  · intro z hz
    exact (P.smooth z hz).sub (VelocityChart.tensor_diagonal_smooth ha).contDiffAt
  · intro x v r hr
    dsimp only
    rw [P.homogeneous x v r hr,diag_smul,smul_eq_mul,← mul_sub]
    rfl

include P in
theorem local_chart (c : VelocityChart E V) (p : E × V) :
    ∀ᶠ z : E × E in 𝓝 (p.1,(c.θ p.2).val),
      ContDiffAt ℝ ∞ (fun z : E × E => ‖z.2‖^k * (u ∘ c.lift) (z.1,c.radial z.2)) z := by
  have he : (fun z : E × E => ‖z.2‖^k * (u ∘ c.lift) (z.1,c.radial z.2)) =ᶠ[𝓝
      (p.1,(c.θ p.2).val)] P.U := by
    filter_upwards [continuousAt_snd.tendsto.eventually (c.radial_image p.2)] with z hz
    have ht := P.homogeneous z.1 (c.θ (c.radial z.2)) ‖z.2‖ hz.1
    rw [hz.2,smul_inv_smul₀ hz.1.ne'] at ht
    exact ht.symm
  filter_upwards [he.eventuallyEq_nhds,continuousAt_snd.tendsto.eventually
    (eventually_ne_nhds (nz (c.θ p.2)))] with z he' hn
  exact (P.smooth z hn).congr_of_eventuallyEq he'

include P in
theorem chart (s : Sampler E k) (c : VelocityChart E V) (p : E × V) :
    ∀ᶠ z : E × E in 𝓝 (p.1,(c.θ p.2).val),
      ContDiffAt ℝ ∞ (fun z : E × E =>
        ‖z.2‖^k * (Ray.remainder s u ∘ c.lift) (z.1,c.radial z.2)) z :=
  (P.normalize s).local_chart c p

end TensorPrimitive

variable {k : ℕ} {Q : Type} {c : VelocityChart E V} {w : E × V → ℝ}
    {f : E → E [×(k+1)]→L[ℝ] ℝ}
    {γ : Ray.Family E Q} {g : RankTwo.Frame E} {O : Set E}

namespace TensorPrimitive

variable (P : TensorPrimitive k u)

theorem ray_deriv (hg : Geodesic γ g) (cover : Covers γ O)
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hp : Ray.Primitive γ (Ray.eval f) u) {x : E} (hx : x ∈ O) (v : Vel E) :
    fderiv ℝ P.U (x,v.val) (g.σ x v.val,-g.Γ x v.val v.val) = diag (f x) v.val := by
  obtain ⟨q,t,ht,he⟩ := cover x hx v
  obtain ⟨hx,hv⟩ := hg q t ht
  have h₁ := Ray.derivative hp hc q ht
  let z := fun r => ((γ.path q r).1,(γ.path q r).2.val)
  have hz : (fun r => u (γ.path q r)) = P.U ∘ z :=
    funext fun _ => (P.unit _ _).symm
  have hn : (z t).2 ≠ 0 :=
    norm_ne_zero_iff.mp ((γ.path q t).2.property.trans_ne one_ne_zero)
  have h₂ := ((P.smooth (z t) hn).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    t (hx.prodMk hv)
  rw [hz] at h₁
  have h := h₂.unique h₁
  simp only [z,he,Ray.eval] at h
  exact h

theorem ray_closure (hg : Geodesic γ g) (cover : Covers γ O)
    (hf : Continuous f) (hσ : Continuous g.σ) (hΓ : Continuous g.Γ)
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hp : Ray.Primitive γ (Ray.eval f) u) {x : E} (hx : x ∈ closure O) (v : Vel E) :
    fderiv ℝ P.U (x,v.val) (g.σ x v.val,-g.Γ x v.val v.val) = diag (f x) v.val := by
  let D := fun y => fderiv ℝ P.U (y,v.val) (g.σ y v.val,-g.Γ y v.val v.val)
  let B := fun y => diag (f y) v.val
  have hd : Continuous D := by
    have h₁ : Continuous (fun y => fderiv ℝ P.U (y,v.val)) := by
      rw [continuous_iff_continuousAt]
      intro y
      have hn : v.val ≠ 0 := norm_ne_zero_iff.mp (v.property.trans_ne one_ne_zero)
      have h₂ := ((P.smooth (y,v.val) hn).fderiv_right (m := ∞) (by simp)).continuousAt
      exact h₂.comp (f := fun y => (y,v.val)) (continuousAt_id.prodMk continuousAt_const)
    exact h₁.clm_apply ((hσ.clm_apply continuous_const).prodMk
      (((hΓ.clm_apply continuous_const).clm_apply continuous_const).neg))
  have hb : Continuous B :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k+1) => E) ℝ (fun _ => v.val)).continuous.comp hf
  exact closure_minimal (s := O) (t := {y | D y = B y})
    (fun _ hy => P.ray_deriv hg cover hc hp hy v) (isClosed_eq hd hb) hx

theorem chart_chain (T : FrameTransport c w) (z : E × V) :
    DifferentiableAt ℝ (u ∘ c.lift) z ∧
      fderiv ℝ (u ∘ c.lift) z (T.X z) =
        fderiv ℝ P.U (z.1,(c.θ z.2).val)
          (T.g.σ z.1 (c.θ z.2).val,-T.g.Γ z.1 (c.θ z.2).val (c.θ z.2).val) := by
  let j := fun y : E × V => (y.1,(c.θ y.2).val)
  have he : u ∘ c.lift = P.U ∘ j := funext fun _ => (P.unit _ _).symm
  have hn : (j z).2 ≠ 0 := norm_ne_zero_iff.mp ((c.θ z.2).property.trans_ne one_ne_zero)
  have d := ((P.smooth (j z) hn).differentiableAt (by simp)).hasFDerivAt.comp z
    (hasFDerivAt_fst.prodMk ((c.analytic z.2 (mem_univ _)).differentiableAt.hasFDerivAt.comp z
      hasFDerivAt_snd))
  rw [he]
  refine ⟨d.differentiableAt,?_⟩
  change HasFDerivAt (P.U ∘ j) _ z at d
  rw [d.fderiv]
  change fderiv ℝ P.U (j z) ((T.X z).1,
    fderiv ℝ (fun v => (c.θ v).val) z.2 (T.X z).2) = _
  rw [T.base,T.turn]

include P in
theorem differentiable (s : Sampler E k) (T : FrameTransport c 0) :
    Differentiable ℝ (Ray.remainder s u ∘ c.lift) :=
  fun z => ((P.normalize s).chart_chain T z).1

include P in
theorem equation [FiniteDimensional ℝ E] (T : FrameTransport c 0)
    (he : T.g = g) (s : Sampler E k)
    (hg : Geodesic γ g) (cover : Covers γ O)
    (hf : Continuous f) (hσ : Continuous g.σ) (hΓ : Continuous g.Γ)
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hp : Ray.Primitive γ (Ray.eval f) u)
    (hzero : ∀ x ∉ closure O, ∀ v, Ray.remainder s u (x,v) = 0) :
    ∃ b : E → E [×(k+1)]→L[ℝ] ℝ, ∀ z, T.op (Ray.remainder s u ∘ c.lift) z =
      b z.1 (fun _ => (c.θ z.2).val) := by
  let a : E → E [×k]→L[ℝ] ℝ := fun x => s.coeff (fun v => u (x,v))
  have ha : ContDiff ℝ ∞ a :=
    contDiff_iff_contDiffAt.mpr fun _ => s.smooth (w := u) fun v => (P.samples v).contDiffAt
  refine ⟨(closure O).indicator (f - Covariant.nabla g a),?_⟩
  intro z
  unfold FrameTransport.op
  by_cases hx : z.1 ∈ closure O
  · have eq : Ray.remainder s u ∘ c.lift = u ∘ c.lift - c.tensorTrace a := rfl
    obtain ⟨du,hdu⟩ := P.chart_chain T z
    obtain ⟨da,hda⟩ := T.tensor_chain z (ha.differentiable (by simp) _)
    unfold FrameTransport.op at hda
    rw [he] at hdu hda
    rw [eq,fderiv_sub' du da,ContinuousLinearMap.sub_apply,hdu,hda,
      P.ray_closure hg cover hf hσ hΓ hc hp hx,Set.indicator_of_mem hx]
    rfl
  · have eq : Ray.remainder s u ∘ c.lift =ᶠ[𝓝 z] (fun _ => (0:ℝ)) := by
      filter_upwards [continuousAt_fst.tendsto.eventually
        (isClosed_closure.isOpen_compl.eventually_mem hx)] with y hy
      exact hzero _ hy _
    rw [eq.fderiv_eq,fderiv_const_apply,Set.indicator_of_not_mem hx]
    rfl

end TensorPrimitive
end
end OnePatch.Physical.Geometry.Contour
