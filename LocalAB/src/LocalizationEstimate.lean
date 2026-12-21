import Selection

/-! The normalized spray estimate on compactly supported smooth functions.
The constants and the threshold are independent of the varying cell,
its coefficients, the cutoff, the extension and the solution. -/
namespace OnePatch.Concrete
open Set MeasureTheory Boxes Filter CoreNorm
noncomputable section

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {c q A₀ δ d B J T : ℝ}
  (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]

/-- The physical equation is only needed where the cutoff is nonzero. -/
theorem equation {ρ : Measure (Phase V)} [ρ.IsAddHaarMeasure] {Λ : Set (Phase V)}
    {s : Form (Phase V) ι} {χ : Coef (Phase V)} {h : ℝ} {k : Test ρ Λ}
    (he : ∀ x ∈ Function.support χ.val, ((spray s ρ Λ).operator h k).val x = 0) :
    mult ρ Λ χ ((spray s ρ Λ).operator h k) = 0 := by
  apply Subtype.ext
  funext x
  change χ.val x * ((spray s ρ Λ).operator h k).val x = 0
  by_cases h0 : χ.val x = 0
  · exact mul_eq_zero_of_left h0 _
  · exact mul_eq_zero_of_right _ (he x h0)

set_option maxHeartbeats 1500000 in
theorem localization (p : Parameters c q A₀ δ d B J) (C₀ K C C₁ : ℝ) (hT : 0 ≤ T) :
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
      family s (LineInput ι c (δ*A) q L h C₁ T v.val) →
      LineInput ι c (δ*A) q L h C₁ T (CoreNorm.momentum h s.Y v).val s.T →
      Profile s Λ P χ K → WeightBounds s Λ φ A C → Bounded s Λ C₀ →
      (∀ x ∈ Function.support χ.val, ((spray s ρ Λ).operator h k).val x = 0) →
      let w := localized φ χ hχ L k
      let n := N δ h s.Y s.Z w
      0 < n ∧ M * Real.exp (-Collars.rate q c * L) ≤ n ∧
      ‖physical s ρ Ω h A φ w‖ / n ≤
        h * Residual.factor ι C₀ K C (c/8) (loss ι A₀ T) * Real.exp (-4*Collars.rate q c*L) := by
  have hq : ‖q‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_pos p.qpos]; exact p.qmax
  have hc := p.cpos
  have hr : Collars.rate q c ≤ 1 := by
    unfold Collars.rate
    have h := mul_le_one₀ p.qmax (sq_nonneg c) (pow_le_one₀ hc.le p.cmax (n := 2))
    linarith only [h]
  filter_upwards [masses (ι := ι) μ ν p, on_lines (ι := ι) μ ν hc p.qpos hq hr A₀ C₁ T,
    eventually_gt_atTop 0] with L hmasses hlines hL
  intro h A M hh hs ha hA hm ρ
  letI := BoxMass.scaled_haar μ ν hh
  intro Λ s k φ χ P W₀ Ω v e hχ hinner hP hP' a g f y hp hb hco he w n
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
  exact ⟨hlo.1,hlo.2.1,from_windows e hχ ha hh hs (by linarith only [hs,p.cmax])
    hloss (zero_le_one.trans hm) hp hb hco (equation he) hlo.1 hlo.2.1
    (f.imp fun x hx => win v hlo.2.2.1 x hx 3)
    (win _ hlo.2.2.2 s.T y 1)⟩

end
end OnePatch.Concrete
