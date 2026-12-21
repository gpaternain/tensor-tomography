import LocalizationEstimate
import CREstimate
import JetEstimate

/-! Simultaneous estimates for one and the same localized function.
The threshold is uniform in the varying form, extensions and orders. -/
namespace OnePatch.Concrete
open Set MeasureTheory Boxes Filter CoreNorm
noncomputable section

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {c q A₀ δ d B J T : ℝ}
  (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]

set_option maxHeartbeats 2400000 in
theorem cutoff_estimate (p : Parameters c q A₀ δ d B J) (hδ : δ ≤ 1) (C₀ K C C₁ : ℝ) (hT : 0 ≤ T) :
    ∀ᶠ L : ℝ in atTop, ∀ {h A M : ℝ} (hh : 0 < h), h ≤ c/8 → A = h*L → A ≤ A₀ → 1 ≤ M →
    let ρ := BoxMass.scaled μ ν h
    letI := BoxMass.scaled_haar μ ν hh
    ∀ (Λ : Set (Phase V)) (s : Form (Phase V) ι) (k : Test ρ Λ) (φ χ P P₁ : Coef (Phase V)) (W₀ : Phase V → ℂ),
      let Ω := omega V c (δ*A) 2
      let v := mult ρ Λ (weight L φ) k
      Ω ⊆ Λ → ∀ (hχ : tsupport χ.val ⊆ Ω),
      (∀ x ∈ omega V c (δ*A) 1, χ.val x = 1) →
      Function.support P.val ⊆ collar V c (δ*A) →
      (∀ x ∈ collar V c (δ*A), ‖P.val x‖ ≤ 1) →
      Selection μ c δ d B A h M (initial δ h L s.Y s.Z (raw k) W₀) →
      PhaseBounds c q δ A J s φ W₀ →
      family s (LineInput ι c (δ*A) q L h C₁ T v.val) →
      LineInput ι c (δ*A) q L h C₁ T (CoreNorm.momentum h s.Y v).val s.T →
      Profile s Λ P χ K → WeightBounds s Λ φ A C → Bounded s Λ C₀ →
      (∀ x ∈ Function.support χ.val, ((spray s ρ Λ).operator h k).val x = 0) →
      Function.support P₁.val ⊆ closedOmega V c (δ*A) (33/16) →
      (∀ x ∈ closedOmega V c (δ*A) (33/16), ‖P₁.val x‖ ≤ 1) →
      FullInput ι c (δ*A) q L h C₁ T v.val s.T →
      FullInput ι c (δ*A) q L h C₁ T (CoreNorm.momentum h s.Y v).val s.T →
      (∀ i, FullInput ι c (δ*A) q L h C₁ T
        ((δ:ℂ) • CoreNorm.momentum h (s.Z i) v).val s.T) →
      (∀ i, ∀ t : ℝ, |t| ≤ 1 → FullInput ι c (δ*A) q L h C₁ T v.val (s.T + t • s.U i)) →
      ∀ (β : ι → Phase V), holOn s β χ k →
      let w := localized φ χ hχ L k
      let Nw := N δ h s.Y s.Z w
      let decay := Real.exp (-4*Collars.rate q c*L)
      0 < Nw ∧ M * Real.exp (-Collars.rate q c * L) ≤ Nw ∧
      ‖physical s ρ Ω h A φ w‖ / Nw ≤
        h * Residual.factor ι C₀ K C (c/8) (loss ι A₀ T) * decay ∧
      (∀ (j : ℕ) (Kj : ℝ), FullProfile s Λ P₁ χ j Kj →
        fullNorm s δ h j w ≤ jetCost ι j Kj c A₀ T * Nw) ∧
      (∀ (j : ℕ) (Kj : ℝ), 0 ≤ Kj → CRProfile s β Λ P χ j (Kj/(δ*A)) →
        crError s β h A φ j w / Nw ≤ crLoss ι j Kj δ (c/8) (loss ι A₀ T) * (h/A) * decay) := by
  filter_upwards [localization (ι := ι) μ ν p C₀ K C C₁ hT,
    jet_estimate (ι := ι) μ ν p hδ C₁ hT,
    cr_estimate (ι := ι) μ ν p C₁ hT] with L ht hj hb
  intro h A M hh hs ha hA hm ρ
  letI := BoxMass.scaled_haar μ ν hh
  intro Λ s k φ χ P P₁ W₀ Ω v e hχ hi hP hP' a g f y hp hwb hco he hQ hQ' fv fy fz fu β hol w Nw decay
  have h₁ := ht hh hs ha hA hm Λ s k φ χ P W₀ e hχ hi hP hP' a g f y hp hwb hco he
  have h₂ := hj hh hs ha hA hm Λ s k φ χ P₁ W₀ e hχ hi hQ hQ' a g fv fy fz fu
  have h₃ := hb hh hs ha hA hm Λ s k φ χ P W₀ e hχ hi hP hP' a g f.1 β hol
  exact ⟨h₁.1,h₁.2.1,h₁.2.2,h₂,fun j Kj hj₀ hj₁ => (h₃ j Kj hj₀ hj₁).2.2⟩

end
end OnePatch.Concrete
