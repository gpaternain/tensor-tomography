import SCDeriv

/-! A single collection of geometric charts works for every primitive.
First derive the normalized transport law from the integrals on the
original rays and the support condition. Then reuse the paths, flow
charts and shooting maps without modification. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Projection OnePatch.Ray OnePatch.Elimination
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

variable {E V Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : VelocityChart E V} {w : E × V → ℝ}
    {u : E × Vel E → ℝ} {f : E → RankTwo.Tensor E}
    {γ : Ray.Family E Q} {g : RankTwo.Frame E} {O : Set E}

def FrameTransport.ofPrimitive (T : FrameTransport c w)
    (he : T.g = g) (s : Sampler E 1) (P : SmoothPrimitive u)
    (hg : Geodesic γ g) (cover : Covers γ O)
    (hf : Continuous f) (hσ : Continuous g.σ) (hΓ : Continuous g.Γ)
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hp : Ray.Primitive γ (Ray.eval f) u)
    (hzero : ∀ x ∉ closure O, ∀ v, Ray.remainder s u (x,v) = 0) :
    FrameTransport c (Ray.remainder s u ∘ c.lift) := by
  let b : E → E [×1]→L[ℝ] ℝ := fun x => s.coeff (fun v => u (x,v))
  let a := (continuousMultilinearCurryFin1 ℝ E ℝ) ∘ b
  have hb : ContDiff ℝ ∞ b :=
    contDiff_iff_contDiffAt.mpr fun _ => s.smooth (w := u) fun v => (P.samples v).contDiffAt
  have ha : ContDiff ℝ ∞ a :=
    (continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hb
  refine {
    g := g
    f := (closure O).indicator (fun x => f x - connectionTensor g a x)
    X := T.X
    base := by rw [← he]; exact T.base
    turn := by rw [← he]; exact T.turn
    smooth := fun z => ((P.normalize s).chart_chain T z).1
    equation := ?_ }
  intro z
  by_cases hx : z.1 ∈ closure O
  · have eq : Ray.remainder s u ∘ c.lift = u ∘ c.lift - c.trace a := by
      funext y
      change u (c.lift y) - diag (b y.1) (c.θ y.2).val =
        u (c.lift y) - continuousMultilinearCurryFin1 ℝ E ℝ (b y.1) (c.θ y.2).val
      rw [RankTwo.one]
    obtain ⟨du,hdu⟩ := P.chart_chain T z
    obtain ⟨da,hda⟩ := T.chain a ha z
    unfold FrameTransport.op at hda
    rw [he] at hdu hda
    rw [eq,fderiv_sub' du da,ContinuousLinearMap.sub_apply,hdu,hda,
      P.ray_closure hg cover hf hσ hΓ hc hp hx,Set.indicator_of_mem hx]
    change _ = diag (f z.1) (c.θ z.2).val - diag (connectionTensor g a z.1) (c.θ z.2).val
    rw [connection_diag]
  · have eq : Ray.remainder s u ∘ c.lift =ᶠ[𝓝 z] (fun _ => (0:ℝ)) := by
      filter_upwards [continuousAt_fst.tendsto.eventually
        (isClosed_closure.isOpen_compl.eventually_mem hx)] with y hy
      exact hzero _ hy _
    rw [eq.fderiv_eq,fderiv_const_apply,Set.indicator_of_not_mem hx]
    rfl

variable {G H : Type} [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {κ : E × Vel E → G} {p q : G} {a : Atlas.Patch G H p} {K : Set E}

def GeodesicSegment.ofPrimitive (S : GeodesicSegment K c 0 κ a q)
    (he : S.transport.g = g) (s : Sampler E 1) (P : SmoothPrimitive u)
    (hg : Geodesic γ g) (cover : Covers γ O)
    (hf : Continuous f) (hσ : Continuous g.σ) (hΓ : Continuous g.Γ)
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hp : Ray.Primitive γ (Ray.eval f) u)
    (hzero : ∀ x ∉ closure O, ∀ v, Ray.remainder s u (x,v) = 0) :
    GeodesicSegment K c (Ray.remainder s u) κ a q where
  start := S.start
  stop := S.stop
  path := S.path
  transport := S.transport.ofPrimitive he s P hg cover hf hσ hΓ hc hp hzero
  cover := S.cover
  enters := S.enters
  leaves := S.leaves
  velocity := S.velocity
  chord := S.chord
  smooth := S.smooth
  cont := S.cont
  dim := S.dim
  charts t ht := {
    toTimeChart := (S.charts t ht).toTimeChart
    ode := (S.charts t ht).ode
    cont := (S.charts t ht).cont
    elapsed := (S.charts t ht).elapsed }
  shooting := S.shooting

end
end OnePatch.Physical.Geometry.Contour
