import ChordAngular

/-! A frame geodesic equation and the transport equation with quadratic
right hand side imply fibrewise uniqueness of the sources. In particular
we only need smoothness of the coefficients in the base. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology OnePatch.Boundary OnePatch.Geometry OnePatch.RankTwo
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 120000


variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The coordinate geodesic field and the diagonal of the source tensor.
The velocity chart is in the orthonormal frame. -/
structure FrameTransport (c : VelocityChart E V) (w : E × V → ℝ) where
  g : Frame E
  f : E → Tensor E
  X : E × V → E × V
  base : ∀ z, (X z).1 = g.σ z.1 (c.θ z.2).val
  turn : ∀ z, fderiv ℝ (fun v => (c.θ v).val) z.2 (X z).2 =
    -(g.Γ z.1 (c.θ z.2).val (c.θ z.2).val)
  smooth : Differentiable ℝ w
  equation : ∀ z, fderiv ℝ w z (X z) = diag (f z.1) (c.θ z.2).val

namespace FrameTransport
variable {c : VelocityChart E V} {w : E × V → ℝ} (T : FrameTransport c w)

def op (a : E × V → ℝ) (z : E × V) := fderiv ℝ a z (T.X z)

theorem chain (a : E → Form E) (ha : ContDiff ℝ ∞ a) (z : E × V) :
    DifferentiableAt ℝ (c.trace a) z ∧
    T.op (c.trace a) z = cov T.g a z.1 (c.θ z.2).val (c.θ z.2).val := by
  have h := ((ha.differentiable (by simp) z.1).hasFDerivAt.comp z hasFDerivAt_fst).clm_apply
    ((c.analytic z.2 (mem_univ _)).differentiableAt.hasFDerivAt.comp z hasFDerivAt_snd)
  refine ⟨h.differentiableAt,?_⟩
  unfold op VelocityChart.trace cov
  simp only [Function.comp_apply] at h
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  change a z.1 (fderiv ℝ (fun v => (c.θ v).val) z.2 (T.X z).2) +
    (fderiv ℝ a z.1 (T.X z).1) (c.θ z.2).val = _
  rw [T.turn,T.base,map_neg,add_comm,sub_eq_add_neg]

theorem analytic (b : E × V → ℝ) (hb : b ∈ insert w c.fields) (x : E) :
    AnalyticOnNhd ℝ (fun v => T.op b (x,v)) univ := by
  intro v hv
  have h := c.analytic v hv
  rcases mem_insert_iff.mp hb with rfl | ⟨a,ha,rfl⟩
  · simp only [op,T.equation]
    exact (Fibre.analytic (T.f x) _ (mem_univ _)).comp h
  · simp only [(T.chain a ha _).2,cov]
    have h₁ := (((fderiv ℝ a x).comp (T.g.σ x)).analyticAt_bilinear _).comp₂ h h
    have h₂ := ((T.g.Γ x).analyticAt_bilinear _).comp₂ h h
    exact h₁.sub (((a x).analyticAt _).comp h₂)

theorem unique : FibreUnique (T.op '' insert w c.fields) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ x v h u
  exact congrFun ((T.analytic _ ha x).eq_of_eventuallyEq (T.analytic _ hb x) h) u

include T in
theorem differential (a : E × V → ℝ) (ha : a ∈ insert w c.fields) :
    Differentiable ℝ a := by
  rcases mem_insert_iff.mp ha with rfl | ⟨b,hb,rfl⟩
  · exact T.smooth
  · exact fun z => (T.chain _ hb z).1

/-- A local flow for the frame field gives the exact germ propagation
hypothesis in the global argument. -/
def motion {γ : ℝ → E × V} {t : ℝ} (ψ : ℝ → E × V → E × V)
    (start : ψ t = id) (centre : ∀ᶠ s in 𝓝 t, ψ s (γ t) = γ s)
    (joint : ContinuousAt (fun z : ℝ × (E × V) => ψ z.1 z.2) (t,γ t))
    (slice : ∀ᶠ s in 𝓝 t, ContinuousAt (ψ s) (γ t))
    (ode : ∀ᶠ z : ℝ × (E × V) in 𝓝 (t,γ t),
      HasDerivAt (fun s => ψ s z.2) (T.X (ψ z.1 z.2)) z.1) :
    TransportAt c.fields w γ t where
  X := T.op
  locality := fun _ _ p h => DFunLike.congr_fun h.fderiv_eq (T.X p)
  source := T.unique
  ψ := ψ
  start := start
  centre := centre
  joint := joint
  slice := slice
  equation := by
    intro a ha
    filter_upwards [ode] with z hz
    exact (T.differential a ha _).hasFDerivAt.comp_hasDerivAt z.1 hz

end FrameTransport
end
end OnePatch.Physical.Geometry.Contour
