import SliceJets
import TraceLeft

namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Laurent.Circle Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] {a₀ c q T δ d B A M σ₀ K C₁ K₁ K₂ rank : ℝ}
    {U : Site V → ℝ →ᵇ ℂ}

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]
    {C D : ℝ}

def Cap (μ : Measure (Coord V)) (c d B r : ℝ) (F : Phase V → Data ι) : Prop :=
  ∃ M : ℝ, M^2 * μ.real (closedQ V (3*c)) ≤ (B*Real.exp (d/r⁻¹))^2 ∧
    ∀ u : V, ‖u‖ ≤ 1 → ∀ z ∈ closedBall (0:ℂ) c,
      ∀ x ∈ closedQ V (3*c), ‖BoxMass.line F u z x‖ ≤ M

structure TupleData (c C D r : ℝ) (f : Phase V → Data ι) : Prop where
  smooth : ContDiffOn ℝ 1 f (omega V c c 7)
  cr : ∀ x ∈ omega V c c 7, ∀ u : V, ‖u‖ ≤ 1 →
    fderiv ℝ f x (0,u) = Complex.I • fderiv ℝ f x (shift 0 u,0)
  growth : ∀ x ∈ omega V c c 7, ‖f x‖ ≤ C * Real.exp (D*r)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem closed_thin {J : ℝ} (p : Parameters c q (8*T) δ d B J)
    (ha : A ≤ 8*T) : closedOmega V c (δ*A) 3 ⊆ omega V c c 7 := by
  have h := mul_le_mul_of_nonneg_left ha p.delta.le
  exact Set.prod_mono (closedBall_subset_ball (by linarith only [p.cpos] : 3*c < 7*c))
    (closedBall_subset_ball (by linarith only [p.cpos,p.width,h] : 3*(δ*A) < 7*c))

theorem tuple_input {J : ℝ} (par : Parameters c q (8*T) δ d B J) (ha : A ≤ 8*T)
    (s : Signals V) (j : ℕ) (i : Index V a₀) (f : Phase V → Data ι)
    (hf : TupleData c C D (R i) f) (hcap : Cap μ c d B (R i) f)
    (hol : BoxMass.regular f c)
    (h : ∀ x ∈ Q V (6*c), ‖f (x,0)‖^2 = massFn s δ j i x) :
    Input μ s c δ d B A j i f := by
  have he : ContinuousOn (fun x : Coord V => f (x,0)) (closedQ V (6*c)) :=
    hf.smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx => fixed_real par.cpos hx)
  exact ⟨hol,hf.smooth.continuousOn.mono (closed_thin par ha),
    (he.norm.pow 2 |>.integrableOn_compact (compact_Q _)).mono_set ball_subset_closedBall,
    h,hcap⟩

end
end OnePatch.Physical.Geometry.Contour
