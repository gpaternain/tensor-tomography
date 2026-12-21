import PMGerm
import PMFinite

/-! Only the transport derivative of one ordinary cutoff needs to be
supported in the regular region. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6200
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] {Ψ : ℝ → Type*}
variable {P Q : Family E Ψ} {U : (Family E Ψ)ˣ} {w : Setting Ψ}
open OnePatch.Midpoint Metric
variable {n : ℕ}

variable {ι : Type*}
def LocalSpray.field (R : LocalSpray E ι) (ε : ℝ) (z : (ℝ × E) × E) :
    (ℝ × E) × E := ((1,z.2), R.g ε z.1 z.2)

def LocalSpray.derivative (R : LocalSpray E ι) (ε : ℝ)
    (a : (ℝ × E) × E → ℝ) (z : (ℝ × E) × E) : ℝ :=
  fderiv ℝ a z (R.field ε z)

structure ChartTube (R : LocalSpray E ι) (ε : ℝ) (u : (ℝ × E) × E → ℂ)
    (D O : Set ((ℝ × E) × E)) (a : (ℝ × E) × E → ℝ) : Prop where
  domain : IsOpen D
  ends : IsOpen O
  sub : O ⊆ D
  slab : ∃ s : ℝ, s < 1/4 ∧ ∀ z ∈ D, |z.1.1| ≤ s
  smooth : ContDiffOn ℝ ∞ u D
  source : ∀ z ∈ D, QuadraticSlope (driftSource (fun _ _ => 1) (R.g ε)
    (R.lower ε) (curry u)) z.1 z.2
  regular : ∀ z ∈ O, QuadraticSlope (curry u) z.1 z.2
  range : ∀ y q, R.χ y q ∈ Set.Icc (0:ℝ) 1
  one : ∀ z ∈ D, R.χ z.1 z.2 = 1
  bump : ContDiff ℝ ∞ a
  compact : HasCompactSupport a
  support : tsupport a ⊆ D
  values : ∀ z, a z ∈ Set.Icc (0:ℝ) 1
  plateau : ∀ᶠ z in 𝓝 0, a z = 1
  transition : tsupport (R.derivative ε a) ⊆ O

variable {R : LocalSpray E ι} {ε : ℝ} {u : (ℝ × E) × E → ℂ}
    {D O : Set ((ℝ × E) × E)} {a : (ℝ × E) × E → ℝ}
    (h : ChartTube R ε u D O a)
include h
omit [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem ChartTube.transition_compact :
    IsCompact (tsupport (R.derivative ε a)) := by
  refine IsCompact.of_isClosed_subset h.compact (isClosed_tsupport _) ?_
  refine closure_minimal ?_ (isClosed_tsupport a)
  intro z hz
  by_contra hn
  apply hz
  rw [LocalSpray.derivative, fderiv_of_not_mem_tsupport ℝ hn]
  rfl

omit [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem ChartTube.product (b : OrthonormalBasis (Fin n) ℝ E) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, a (y,slopeFrame b x) = 1 := by
  let F : (ℝ × E) × (Fin n → ℝ) → (ℝ × E) × E := fun z => (z.1,slopeFrame b z.2)
  have hf : Continuous F := continuous_fst.prodMk ((slopeFrame_cont b).comp continuous_snd)
  have h0 : F 0 = 0 := by
    change ((0 : ℝ × E),b.repr.symm (0 : EuclideanSpace ℝ (Fin n))) = _
    rw [map_zero]
    rfl
  have ht : Tendsto F (𝓝 0) (𝓝 0) := by simpa only [h0] using hf.tendsto 0
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (ht.eventually h.plateau)
  refine ⟨r,hr,fun x hx y hy => hh (a := (y,x)) ?_⟩
  change (y,x) ∈ ball ((0 : ℝ × E),(0 : Fin n → ℝ)) r
  rw [← ball_prod_same]
  exact ⟨hy,hx⟩

end
end OnePatch.Angular.Calculus.Realization
