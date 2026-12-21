import KChart
import Covariant

/-! Differentiating a tensor representative and propagating its germ on
a velocity chart. The transport of a rank-k tensor has degree k+1. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology OnePatch.Boundary OnePatch.Geometry OnePatch.RankTwo
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- Tensor evaluation in the frame velocity. -/
def VelocityChart.tensorTrace (c : VelocityChart E V) (a : E → E [×k]→L[ℝ] ℝ)
    (z : E × V) := a z.1 (fun _ => (c.θ z.2).val)

namespace FrameTransport
variable {c : VelocityChart E V} (T : FrameTransport c 0)
    {u : E × V → ℝ} {a : E → E [×k]→L[ℝ] ℝ}
    {f : E → E [×(k+1)]→L[ℝ] ℝ} [FiniteDimensional ℝ E]

theorem tensor_chain (z : E × V) (ha : DifferentiableAt ℝ a z.1) :
    DifferentiableAt ℝ (c.tensorTrace a) z ∧
      T.op (c.tensorTrace a) z = c.tensorTrace (Covariant.nabla T.g a) z := by
  have hd := ha.hasFDerivAt.comp z hasFDerivAt_fst
  have hv := ((c.analytic z.2 (mem_univ _)).differentiableAt.hasFDerivAt.comp z hasFDerivAt_snd)
  have hh := hd.linear_multilinear_comp (fun _ : Fin k => hv)
    (ContinuousLinearMap.id ℝ (Covariant.T E k))
  refine ⟨hh.differentiableAt,?_⟩
  change HasFDerivAt (c.tensorTrace a) _ z at hh
  rw [op,hh.fderiv]
  unfold VelocityChart.tensorTrace
  rw [Covariant.formula]
  simp only [Function.comp_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd',T.base,T.turn,map_neg,Finset.sum_neg_distrib, ← sub_eq_add_neg]
  rfl

/-- A local tensor may be subtracted before the angular regularity argument.
The differentiated tensor need not be symmetrized for diagonal evaluation. -/
theorem tensor_difference {p : E × V}
    (hu : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z ∧
      fderiv ℝ u z (T.X z) = f z.1 (fun _ => (c.θ z.2).val))
    (ha : ∀ᶠ x in 𝓝 p.1, DifferentiableAt ℝ a x) :
    ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ (u - c.tensorTrace a) z ∧
      fderiv ℝ (u - c.tensorTrace a) z (T.X z) =
        (f - Covariant.nabla T.g a) z.1 (fun _ => (c.θ z.2).val) := by
  filter_upwards [hu,(continuousAt_fst (p := p)).tendsto.eventually ha] with z hz h
  obtain ⟨hd,he⟩ := T.tensor_chain z h
  refine ⟨hz.1.sub hd,?_⟩
  unfold op at he
  rw [fderiv_sub' hz.1 hd,ContinuousLinearMap.sub_apply,hz.2,he]
  rfl

theorem tensor_analytic
    (hu : ∀ z, T.op u z = f z.1 (fun _ => (c.θ z.2).val))
    (b : E × V → ℝ) (hb : b ∈ insert u (c.tensorFields k)) (x : E) :
    AnalyticOnNhd ℝ (fun v => T.op b (x,v)) univ := by
  intro v hv
  have h := c.analytic v hv
  rcases mem_insert_iff.mp hb with rfl | ⟨a,ha,rfl⟩
  · simp only [hu]
    exact (Fibre.analytic (f x) _ (mem_univ _)).comp h
  · change AnalyticAt ℝ (fun v => T.op (c.tensorTrace a) (x,v)) v
    simp only [(T.tensor_chain _ (ha.differentiable (by simp) _)).2]
    exact (Fibre.analytic (Covariant.nabla T.g a x) _ (mem_univ _)).comp h

theorem tensor_unique (hu : ∀ z, T.op u z = f z.1 (fun _ => (c.θ z.2).val)) :
    FibreUnique (T.op '' insert u (c.tensorFields k)) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ x v h w
  exact congrFun ((T.tensor_analytic hu _ ha x).eq_of_eventuallyEq
    (T.tensor_analytic hu _ hb x) h) w

/-- Germ propagation from the local flow and the tensor transport law. -/
def tensor_motion
    (hd : Differentiable ℝ u)
    (hu : ∀ z, T.op u z = f z.1 (fun _ => (c.θ z.2).val))
    {γ : ℝ → E × V} {t : ℝ} (ψ : ℝ → E × V → E × V)
    (start : ψ t = id) (centre : ∀ᶠ s in 𝓝 t, ψ s (γ t) = γ s)
    (joint : ContinuousAt (fun z : ℝ × (E × V) => ψ z.1 z.2) (t,γ t))
    (slice : ∀ᶠ s in 𝓝 t, ContinuousAt (ψ s) (γ t))
    (ode : ∀ᶠ z : ℝ × (E × V) in 𝓝 (t,γ t),
      HasDerivAt (fun s => ψ s z.2) (T.X (ψ z.1 z.2)) z.1) :
    TransportAt (c.tensorFields k) u γ t where
  X := T.op
  locality := fun _ _ p h => DFunLike.congr_fun h.fderiv_eq (T.X p)
  source := T.tensor_unique hu
  ψ := ψ
  start := start
  centre := centre
  joint := joint
  slice := slice
  equation := by
    intro b hb
    have d : Differentiable ℝ b := by
      rcases mem_insert_iff.mp hb with rfl | ⟨a,ha,rfl⟩
      · exact hd
      · exact fun z => (T.tensor_chain z (ha.differentiable (by simp) _)).1
    filter_upwards [ode] with z hz
    exact (d _).hasFDerivAt.comp_hasDerivAt z.1 hz

end FrameTransport
end
end OnePatch.Physical.Geometry.Contour

