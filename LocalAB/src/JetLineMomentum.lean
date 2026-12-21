import JetLineWeight
import Selection

/-! The common bound applies to the weighted test and both momentum
terms. Only the phase and its derivative need their own line formulas. -/
namespace OnePatch.Physical.Geometry.Contour
open Recenter Boxes Topology Laurent Laurent.Circle Concrete Filter Set Metric MeasureTheory Reflected
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V Y X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    [TopologicalSpace X] {D : Set ℂ}
    {T ρ r a c : ℝ} {F : Space V → ℝ × V → ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {L : (ℝ × V) →L[ℝ] Y} {W : Space V × Y → ℂ}
    {U : CSite V → ℝ →ᵇ ℂ}


variable {ι : Type*} [Fintype ι] {s : Set (Phase V)}
    {b q h C B L₀ τ A : ℝ} {u : V} {φ : Coef (Phase V)}
    [MeasurableSpace V] {μ : Measure (Phase V)} {Ω : Set (Phase V)}
    {k : Test μ Ω}

theorem weighted_test_lines (hc : 0 < c) (hc' : c ≤ 1) (hb : b ≤ c)
    (ht : 0 < T) (hh : 0 < h) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (ht' : |τ| ≤ 1) (hu : ‖u‖ ≤ 1) (hs : s ⊆ closedOmega V c b (33/16))
    (hp : PhaseTranslation ι s c q φ (Boxes.shift τ u,0))
    (hk : JetLines c T h C k.val) :
    TranslatedInput ι s c q L₀ h (2*B*C) T (mult μ Ω (weight L₀ φ) k).val (Boxes.shift τ u,0) := by
  apply weighted_jet_lines hc hc' hb ht hh (zero_le_one.trans hB) hC ht' hu hs hp hk hk
    (regularMultiplier_const (d := 1) (by simpa using hB))
    (regularMultiplier_const (d := 0) (by simpa using (zero_le_one.trans hB)))
  intro p
  change (weight L₀ φ).val p * k.val p = _
  simp

variable [FiniteDimensional ℝ V] [BorelSpace V] [μ.IsAddHaarMeasure]

theorem weighted_momentum_lines (hc : 0 < c) (hc' : c ≤ 1) (hb : b ≤ c)
    (ht : 0 < T) (hh : 0 < h) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ht' : |τ| ≤ 1) (hu : ‖u‖ ≤ 1) (hs : s ⊆ closedOmega V c b (33/16))
    (hp : PhaseTranslation ι s c q φ (Boxes.shift τ u,0))
    (hk : JetLines c T h C k.val)
    {e : Phase V} (hd : JetLines c T h C (partialD e k.val))
    (hA : A = h*L₀) (d : ℂ) (hsz : ‖d‖*h ≤ B)
    (hg : RegularMultiplier s c B
      (fun p => d * (Complex.I * (A:ℂ) * partialD e φ.val p)) (Boxes.shift τ u,0)) :
    TranslatedInput ι s c q L₀ h (2*B*C) T
      (d • CoreNorm.momentum h e (mult μ Ω (weight L₀ φ) k)).val (Boxes.shift τ u,0) := by
  have hm : ‖d * (-Complex.I * (h:ℂ))‖ ≤ B := by
    rwa [norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_of_nonneg hh.le]
  apply weighted_jet_lines hc hc' hb ht hh hB hC ht' hu hs hp hd hk
    (regularMultiplier_const hm) hg
  intro p
  let w := mult μ Ω (weight L₀ φ) k
  have hw := CoreNorm.deriv_at (p := p) (w := w) (k := raw k) (φ := φ) hA
    (Filter.EventuallyEq.refl _ _) e
  change d * (CoreNorm.momentum h e w).val p = _
  rw [hw]
  change d * ((weight L₀ φ).val p * ((-Complex.I * (h:ℂ)) * partialD e k.val p) +
    ((weight L₀ φ).val p * k.val p) * (Complex.I * (A:ℂ) * partialD e φ.val p)) = _
  ring

end
end OnePatch.Physical.Geometry.Contour
