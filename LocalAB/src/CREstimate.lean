import CRNormalized
import SlopeMass

/-! Arbitrary radial order and the full transverse matrix. The threshold L
does not depend on n. The derivative bounds for the cutoff may depend on n. -/
namespace OnePatch.Concrete
open Set MeasureTheory Boxes Filter CoreNorm
noncomputable section

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {c q A₀ δ d B J T : ℝ}
  (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]

set_option maxHeartbeats 1500000 in
theorem cr_estimate (p : Parameters c q A₀ δ d B J) (C₁ : ℝ) (hT : 0 ≤ T) :
    ∀ᶠ L : ℝ in atTop, ∀ {h A M : ℝ} (hh : 0 < h), h ≤ c/8 → A = h*L → A ≤ A₀ → 1 ≤ M →
    let ρ := BoxMass.scaled μ ν h
    letI := BoxMass.scaled_haar μ ν hh
    ∀ (Λ : Set (Phase V)) (s : Form (Phase V) ι) (k : Test ρ Λ) (φ χ P : Coef (Phase V)) (W₀ : Phase V → ℂ),
      let Ω := omega V c (δ*A) 2
      let v := mult ρ Λ (weight L φ) k
      Ω ⊆ Λ → ∀ (hχ : tsupport χ.val ⊆ Ω),
      (∀ x ∈ omega V c (δ*A) 1, χ.val x = 1) →
      Function.support P.val ⊆ collar V c (δ*A) →
      (∀ x ∈ collar V c (δ*A), ‖P.val x‖ ≤ 1) →
      Selection μ c δ d B A h M (initial δ h L s.Y s.Z (raw k) W₀) →
      PhaseBounds c q δ A J s φ W₀ →
      LineInput ι c (δ*A) q L h C₁ T v.val s.T →
      ∀ (β : ι → Phase V), holOn s β χ k →
      ∀ (n : ℕ) (K : ℝ), 0 ≤ K → CRProfile s β Λ P χ n (K/(δ*A)) →
      let w := localized φ χ hχ L k
      let z := N δ h s.Y s.Z w
      0 < z ∧ M * Real.exp (-Collars.rate q c * L) ≤ z ∧
      crError s β h A φ n w / z ≤
        crLoss ι n K δ (c/8) (loss ι A₀ T) * (h/A) * Real.exp (-4*Collars.rate q c*L) := by
  have hq : ‖q‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_pos p.qpos]; exact p.qmax
  have hc := p.cpos
  have hr : Collars.rate q c ≤ 1 := by
    unfold Collars.rate
    have h := mul_le_one₀ p.qmax (sq_nonneg c) (pow_le_one₀ hc.le p.cmax (n := 2))
    linarith only [h]
  filter_upwards [masses (ι := ι) μ ν p, on_lines (ι := ι) μ ν hc p.qpos hq hr A₀ C₁ T,
    slope_masses (ι := ι) μ ν p, eventually_gt_atTop 0] with L hmasses hlines hz hL
  intro h A M hh hs ha hA hm ρ
  letI := BoxMass.scaled_haar μ ν hh
  intro Λ s k φ χ P W₀ Ω v e hχ hinner hP hP' a g f β he n K hk hp w z
  have hδ := p.delta
  have hb₀ : 0 < δ*A := by rw [ha]; positivity
  have hb₁ : δ*A ≤ c := by
    linarith only [p.width,mul_le_mul_of_nonneg_left hA hδ.le,hb₀]
  have hlo := hmasses hh (by linarith only [hs,hc]) ha hA (zero_lt_one.trans_le hm)
    Λ s e k φ χ hχ W₀ a g hinner
  have win := hlines hh ha hA hb₀ hb₁ hm (Λ := Λ) hP hP'
  have hloss : 0 ≤ loss ι A₀ T := by
    have hpos := p.apos
    unfold loss Reflected.cost
    positivity
  have hz' := hz hh (by linarith only [hs,hc]) ha hA (zero_lt_one.trans_le hm) Λ s k φ W₀ a g
  have hpos : 0 < A := by rw [ha]; positivity
  exact ⟨hlo.1,hlo.2.1,cr_normalized e hχ ha he hp hh hs (by linarith only [hs,p.cmax])
    hloss (zero_le_one.trans hm) hk hpos hδ hlo.1 hlo.2.1
    (win v hlo.2.2.1 s.T f n).some
    (fun i => slope_mult hc hb₀ hδ (zero_le_one.trans hm) (hz' i) hP hP')⟩

end
end OnePatch.Concrete
