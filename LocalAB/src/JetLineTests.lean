import JetLineCell
import JetLineHol

/-! Simultaneous choice of the test and the line constant for a whole
family of centres. No individual analytic line hypotheses occur here. -/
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

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem Extension.cell_line_tests (g : Extension T ρ r F P L W) (ι : Type*) [Fintype ι]
    [DecidableEq ι] (M : ℝ) :
    ∃ (U : CSite V → ℝ →ᵇ ℂ) (C₁ : ℝ), 0 ≤ C₁ ∧
      ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧
      (∀ x ∈ ball 0 (r/2), ∀ θ, U x θ = continued L W (x,point (T/2) θ)) ∧
      ∀ {a c : ℝ}, a ≤ 1/100 → 0 < c → c ≤ 1/200 → 2*a < (r/4)^2 →
        ∀ (i : Index V a) (μ : Measure (Phase V)) [μ.IsAddHaarMeasure],
        ∃ k : Test μ (omega V c c 8),
          Restriction k.val T (uncut g.positive P) i c ∧
          (∀ x ∈ closedOmega V c c 7, k.val =ᶠ[𝓝 x] unbuffered T U i) ∧
          ∀ (s : Form (Phase V) ι) (β : ι → Phase V) (E : ι → V),
            (∀ j, s.U j = Boxes.slope (E j)) → (∀ j, β j = (0,E j)) →
            (∀ χ : Coef (Phase V), Function.support χ.val ⊆ omega V c c 7 → holOn s β χ k) ∧
            (s.T = Boxes.radial V → s.Y = baseAxis 1 (0:V) → (∀ j, s.Z j = baseAxis 0 (E j)) →
            (∀ j, ‖E j‖ ≤ 1) →
            ∀ (b : Chart μ (omega V c c 8) s β) (S Y : Coef (Phase V)) (Z : ι → Coef (Phase V))
              (u₀ z₀ : ι → ℝ) (y₀ d₀ σ q δ L₀ : ℝ) (e : V →ₗ[ℝ] (ι → ℝ)),
              let h := (R i)⁻¹
              let A := h*L₀
              WideInput b S Y Z u₀ z₀ y₀ d₀ c M σ δ A e →
              FrameSize ι c M σ q δ h A → 0 < δ*A → δ*A ≤ c →
              ∀ φstar φ₀ : Coef (Phase V),
              PhaseResult b S Y Z u₀ z₀ y₀ d₀ φstar φ₀ q →
              let φ := b.a.weight (q*c^2 : ℝ) δ A φ₀
              let v := mult μ (omega V c c 8) (weight L₀ φ) k
              family s (LineInput ι c (δ*A) q L₀ h C₁ T v.val) ∧
              LineInput ι c (δ*A) q L₀ h C₁ T (CoreNorm.momentum h s.Y v).val s.T ∧
              FullInput ι c (δ*A) q L₀ h C₁ T v.val s.T ∧
              FullInput ι c (δ*A) q L₀ h C₁ T (CoreNorm.momentum h s.Y v).val s.T ∧
              (∀ j, FullInput ι c (δ*A) q L₀ h C₁ T
                ((δ:ℂ) • CoreNorm.momentum h (s.Z j) v).val s.T) ∧
              ∀ j, ∀ t : ℝ, |t| ≤ 1 → FullInput ι c (δ*A) q L₀ h C₁ T v.val (s.T + t • s.U j)) := by
  obtain ⟨U,C,hC,hu,hs,he,test⟩ := g.jet_tests
  have hB : 0 ≤ jetMultiplierBound ι M := zero_le_one.trans (le_max_left _ _)
  refine ⟨U,2*jetMultiplierBound ι M*C,by positivity,hu,hs,he,?_⟩
  intro a c ha hc hc' h i μ _
  obtain ⟨k,hr,hk,hf,hd⟩ := test ha hc hc' h i μ
  refine ⟨k,hr,hk,?_⟩
  intro s β E hU hβ
  refine ⟨fun χ hχ => buffered_holOn (g.affine_analytic hu he).1 g.positive i ha hc hc'
    g.patch h hk hU hβ hχ,?_⟩
  intro hT hY hZ hE b S Y Z u₀ z₀ y₀ d₀ σ q δ L₀ e h' A wide t hb hb' φstar φ₀ hp
  have hΛ : omega V c c 7 ⊆ omega V c c 8 :=
    prod_mono (ball_subset_ball (by linarith : 7*c ≤ 8*c))
      (ball_subset_ball (by linarith : 7*c ≤ 8*c))
  have hh : 0 < (R i)⁻¹ := inv_pos.mpr (by linarith [R_ge i])
  exact actual_cell_lines (k := k) (L₀ := L₀) wide hp rfl t hc hc' hb hb' hΛ
    rfl hh g.positive hC hT hU hY hZ hE hf hd

end
end OnePatch.Physical.Geometry.Contour
