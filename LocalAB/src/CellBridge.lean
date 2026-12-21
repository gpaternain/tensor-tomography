import CellSelection
import Combined

/-! A quantitative interface between the analytic and algebraic parts.
A box includes its measure, squared size of data, weight and exponent at scale 0.
Closeness to the supremum is required only in the analytic localization hypothesis.
The finite selection, doubling and contradiction are theorems here. -/
open Real MeasureTheory
namespace OnePatch.Bridge
open Selection Combined
noncomputable section

variable {Ω ι H J : Type*} [MeasurableSpace Ω] [Nonempty ι]
   [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype J] [DecidableEq J]

structure Boxes (Ω ι : Type*) [MeasurableSpace Ω] (C T : ℝ) where
  μ : ι → Measure Ω
  g : ι → Ω → ℝ
  W : ι → Ω → ℝ
  R : ι → ℝ
  L : ℕ → ι → ℝ
  scale : ∀ j i, L j i = 2 * L (j+1) i
  pos : ∀ j i, 0 ≤ L j i
  data : ∀ i x, 0 ≤ g i x
  weight : ∀ i x, W i x ∈ Set.Icc (1/4:ℝ) 4
  int : ∀ i, Integrable (g i) (μ i)
  wint : ∀ j i, Integrable (fun x => exp (-2*L j i*W i x) * g i x) (μ i)
  expType : ∀ i, Real.sqrt (∫ x, g i x ∂(μ i)) ≤ C * exp (2*T*R i)
  uniform : ∀ j, BddAbove (Set.range (fun i => mass (μ i) (g i) (W i) (L j i)))

variable {C T : ℝ} (b : Boxes Ω ι C T)

def score (j : ℕ) (i : ι) := mass (b.μ i) (b.g i) (b.W i) (b.L j i)
def M (j : ℕ) := top C (score b j)

/-- No box meeting the selection conditions survives. This is the
interface for scale-dependent operators and varying test spaces. -/
def NoSelected (L₀ R₀ : ℝ) :=
  ∀ (j : ℕ) (i : ι), M b j / 2 < score b j i → L₀ < b.L j i →
    R₀ < b.R i → b.L j i < 8*T*b.R i → False

theorem doubling_of_exclusion {L₀ R₀ : ℝ}
    (hc : 0 < C) (ht : 0 ≤ T) (hr : 8*T*R₀ ≤ L₀) (h₀ : 0 ≤ L₀)
    (hnone : NoSelected b L₀ R₀) (j : ℕ) :
    M b (j+1) ≤ 2 * exp (4*L₀) * M b j := by
  apply le_of_not_gt
  intro hbad
  have hc' (i : ι) : score b (j+1) i ≤ C * exp (2*T*b.R i-b.L (j+1) i/4) :=
    contour_mass _ _ _ (b.pos _ i) (b.data i) (fun x => (b.weight i x).1)
      (b.int i) (b.expType i)
  have hcomp (i : ι) : score b (j+1) i ≤ exp (4*b.L (j+1) i) * score b j i := by
    unfold score
    rw [b.scale j i]
    apply compare_mass _ _ _ (b.pos _ i) (b.data i) (fun x => (b.weight i x).2)
    rw [← b.scale j i]
    exact b.wint _ _
  obtain ⟨i, hi, hL, hR, hA⟩ := Selection.select (score b (j+1)) (score b j)
    (b.L (j+1)) b.R hc ht hr h₀ (b.uniform j) hc' hcomp hbad
  exact hnone _ i hi hL hR hA

/-- At frequency R we bound the weighted mass on a dyadic level
where the weight is bounded below on fixed interior patches. -/
theorem polynomial_of_exclusion {L₀ R₀ : ℝ}
    (hc : 0 < C) (ht : 0 ≤ T) (hr : 8*T*R₀ ≤ L₀) (h₀ : 0 ≤ L₀)
    (hnone : NoSelected b L₀ R₀) :
    ∃ k : ℕ, ∀ R : ℝ, 1 ≤ R → ∃ j : ℕ,
      R^2 ≤ (2:ℝ)^j ∧ (2:ℝ)^j ≤ 2*R^2 ∧ M b j ≤ M b 0 * (2*R^2)^k := by
  have hM : 0 ≤ M b 0 := hc.le.trans (le_max_left _ _)
  exact Selection.dyadic (M b) (by positivity : 0 ≤ 2 * exp (4*L₀)) hM
    (doubling_of_exclusion b hc ht hr h₀ hnone)

/-- This assumption isolates precisely what has to be supplied by
rescaling, complex strip estimates, cutoff estimates and the differential
operator calculation. It does not assume a lower bound for the mass or
a coercivity estimate. -/
def Localizes (H J : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype J] [DecidableEq J] (L₀ R₀ K δ q G : ℝ) :=
  ∀ (j : ℕ) (i : ι), M b j / 2 < score b j i → L₀ < b.L j i →
    R₀ < b.R i → b.L j i < 8*T*b.R i →
    ∃ s : Cell H J K δ q, s.A / s.h = b.L j i ∧ ‖s.P s.w‖ ≤ G*s.h

omit [Nonempty ι] in
theorem Localizes.noSelected {b : Boxes Ω ι C T} {L₀ R₀ K δ q G : ℝ}
    (loc : Localizes b H J L₀ R₀ K δ q G)
    (hlarge : max (threshold (Fintype.card J) K δ q) (5*G^2) ≤ L₀) :
    NoSelected b L₀ R₀ := by
  intro j i hi hL hR hA
  obtain ⟨s, ht', hs⟩ := loc j i hi hL hR hA
  exact s.no_small_residual G (ht'.symm ▸ hlarge.trans_lt hL) hs

theorem doubling {L₀ R₀ K δ q G : ℝ}
    (hc : 0 < C) (ht : 0 ≤ T) (hr : 8*T*R₀ ≤ L₀) (h₀ : 0 ≤ L₀)
    (hlarge : max (threshold (Fintype.card J) K δ q) (5*G^2) ≤ L₀)
    (loc : Localizes b H J L₀ R₀ K δ q G) (j : ℕ) :
    M b (j+1) ≤ 2 * exp (4*L₀) * M b j := by
  exact doubling_of_exclusion b hc ht hr h₀ (loc.noSelected hlarge) j

/-- At frequency R we bound the weighted mass on a dyadic level
where the weight is bounded below on fixed interior patches. -/
theorem polynomial {L₀ R₀ K δ q G : ℝ}
    (hc : 0 < C) (ht : 0 ≤ T) (hr : 8*T*R₀ ≤ L₀) (h₀ : 0 ≤ L₀)
    (hlarge : max (threshold (Fintype.card J) K δ q) (5*G^2) ≤ L₀)
    (loc : Localizes b H J L₀ R₀ K δ q G) :
    ∃ k : ℕ, ∀ R : ℝ, 1 ≤ R → ∃ j : ℕ,
      R^2 ≤ (2:ℝ)^j ∧ (2:ℝ)^j ≤ 2*R^2 ∧ M b j ≤ M b 0 * (2*R^2)^k := by
  exact polynomial_of_exclusion b hc ht hr h₀ (loc.noSelected hlarge)

end
end OnePatch.Bridge
