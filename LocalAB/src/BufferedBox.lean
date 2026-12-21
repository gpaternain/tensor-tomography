import FromSpray


namespace OnePatch.Physical.Geometry.Contour
open Concrete MeasureTheory Curvature Complex Boxes Set Metric Filter Topology
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [Fintype ι] [DecidableEq ι]
  {μ : Measure (Phase V)} {Λ : Set (Phase V)} {s : Form (Phase V) ι}
  {β : ι → Phase V} {a : Chart μ Λ s β}
  {S Y φ φ₀ W : Coef (Phase V)} {Z : ι → Coef (Phase V)}
  {u₀ z₀ : ι → ℝ} {y₀ d₀ c M σ q δ A h rank : ℝ} {e : V → ι → ℝ}
  {Γ : SprayPoly.Gamma (Phase V) ι}

/-- Coordinate bounds on an ambient box larger than the one used for
the CR identities. -/
theorem of_eight (u : BoxCoordinates a S Y Z e)
    (b : PhaseBox a.a (full s β) S Y Z u₀ z₀ y₀ d₀ 12 M σ)
    (p : PhaseSetup a S Y Z) (hr : Jet Λ (full s β) 12 s.r M)
    (hR : Normal.conjugate s.r = s.r) (hu : ∀ i, Normal.conjugate (a.a.u i) = a.a.u i)
    (hv : ∀ i, Normal.conjugate (a.a.β i) = a.a.β i)
    (hc : 0 ≤ c) (h₃ : omega V c (δ*A) 3 ⊆ Λ)
    (h₈ : Λ ⊆ omega V c c 8) (h₁ : 8*c ≤ 1/8) :
    WideInput a S Y Z u₀ z₀ y₀ d₀ c M σ δ A e := by
  have outer : Λ ⊆ omega V c (c*1) 8 := by rwa [mul_one]
  refine ⟨u,b,p,hr,hR,hu,hv,hc,h₃,fun _ hx => (u.scalar hx (outer hx)).trans h₁,?_,?_,?_⟩
  · exact fun _ hx => (u.radius hx (outer hx)).trans (by linarith only [h₁])
  · exact fun i _ hx => (u.slope hx (outer hx) i).trans (by linarith only [h₁])
  · exact fun i _ hx => (u.imag hx (outer hx) i).trans (by linarith only [h₁])

variable [FiniteDimensional ℝ V]

/-- The cutoff is identically one near the entire closed seven-box.
Local smoothness of the uncut function suffices. -/
theorem buffered_test (μ : Measure (Phase V)) (hc : 0 < c)
    (f : Phase V → ℂ) (hf : ∀ x ∈ omega V c c 8, ContDiffAt ℝ ∞ f x) :
    ∃ k : Test μ (omega V c c 8), ∀ x ∈ closedOmega V c c 7, k.val =ᶠ[𝓝 x] f := by
  let p : Phase V := (centre V, 0)
  have h₈ : omega V c c 8 = ball p (8*c) := ball_prod_same _ _ _
  have h₇ : closedOmega V c c 7 = closedBall p (7*c) := closedBall_prod_same _ _ _
  let b : ContDiffBump p := ⟨29*c/4,31*c/4,by positivity,by linarith⟩
  let g : Phase V → ℂ := fun x => b x • f x
  have hb : tsupport g ⊆ closedBall p (31*c/4) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hn
    have h : b x = 0 := b.zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr hn)).le
    exact hx (by simp only [g,h,zero_smul])
  have hs : closedBall p (31*c/4) ⊆ omega V c c 8 := by
    rw [h₈]
    exact closedBall_subset_ball (by linarith)
  have sm : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ closedBall p (31*c/4)
    · exact b.contDiff.contDiffAt.smul (hf x (hs hx))
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      have hz : b y = 0 := b.zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr hy)).le
      exact (congrArg (· • f y) hz).trans (zero_smul ℝ _)
  have hcompact : HasCompactSupport g :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport g) hb
  refine ⟨⟨g,sm,hcompact,hb.trans hs⟩,?_⟩
  intro x hx
  rw [h₇] at hx
  have h : x ∈ ball p b.rIn :=
    closedBall_subset_ball (show 7*c < 29*c/4 by linarith) hx
  filter_upwards [b.eventuallyEq_one_of_mem_ball h] with y hy
  exact (congrArg (· • f y) (show b y = 1 from hy)).trans (one_smul ℝ _)

end
end OnePatch.Physical.Geometry.Contour
