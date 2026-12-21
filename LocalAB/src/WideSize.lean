import WideInput

/-! The scalar restrictions for the larger estimate follow from the
existing width and radius choices in geometric_exclusion. -/
namespace OnePatch.Physical.Geometry
open Concrete MeasureTheory Boxes Set Metric
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {c q A₀ δ d B J D A : ℝ}

theorem upper_sizes (p : Parameters c q A₀ δ d B J) (hc : c ≤ 1/20000000)
    (hd : δ ≤ q*c^2) (ha : A ≤ A₀) :
    7*c ≤ 1/8 ∧ 7*δ ≤ 2 ∧ 7*(δ*A) ≤ 1/2 := by
  have h₁ : c^2 ≤ c := by simpa only [sq] using mul_le_of_le_one_left p.cpos.le p.cmax
  have h₂ := hd.trans ((mul_le_of_le_one_left (sq_nonneg c) p.qmax).trans h₁)
  have h₃ := mul_le_mul_of_nonneg_left ha p.delta.le
  exact ⟨by linarith only [hc], by linarith only [h₂,hc],
    by linarith only [h₃,p.width,hc]⟩

theorem graphShift_pos (ι : Type*) [Fintype ι] (C : ℝ) : 0 ≤ graphShift ι C :=
  Real.sqrt_nonneg _

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [Fintype ι] [DecidableEq ι]
  {μ : Measure (Phase V)} {Λ : Set (Phase V)} {s : Form (Phase V) ι}
  {β : ι → Phase V} {a : Chart μ Λ s β}
  {S Y : Coef (Phase V)} {Z : ι → Coef (Phase V)}
  {u₀ z₀ : ι → ℝ} {y₀ d₀ M σ : ℝ} {e : V → ι → ℝ}

theorem WideInput.from_parameters (p : Parameters c q A₀ δ d B J)
    (hc : c ≤ 1/20000000) (hd : δ ≤ q*c^2) (ha : 0 ≤ A) (ha' : A ≤ A₀)
    (h₃ : omega V c (δ*A) 3 ⊆ Λ) (h₇ : Λ ⊆ omega V c (δ*A) 7)
    (u : BoxCoordinates a S Y Z e)
    (b : PhaseBox a.a (full s β) S Y Z u₀ z₀ y₀ d₀ 12 M σ)
    (hset : PhaseSetup a S Y Z) (hr : Jet Λ (full s β) 12 s.r M)
    (hR : Normal.conjugate s.r = s.r) (hu : ∀ i, Normal.conjugate (a.a.u i) = a.a.u i)
    (hv : ∀ i, Normal.conjugate (a.a.β i) = a.a.β i) :
    WideInput a S Y Z u₀ z₀ y₀ d₀ c M σ δ A e := by
  obtain ⟨h₁,h₂,h₄⟩ := upper_sizes p hc hd ha'
  exact of_seven u b hset hr hR hu hv p.cpos.le ha h₃ h₇ h₁ h₂ h₄

omit [MeasurableSpace V] [NormedSpace ℝ V] in
theorem seven_contains (p : Parameters c q A₀ δ d B J) (ha : 0 ≤ A) :
    omega V c (δ*A) 3 ⊆ omega V c (δ*A) 7 :=
  Set.prod_mono (ball_subset_ball (mul_le_mul_of_nonneg_right (by norm_num) p.cpos.le))
    (ball_subset_ball (mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg p.delta.le ha)))

end
end OnePatch.Physical.Geometry
