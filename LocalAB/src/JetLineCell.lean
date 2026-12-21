import JetLineMultiplier

/-! The six translated line conditions in Cell use the original phase,
the original test and one constant fixed before the centre is selected. -/
namespace OnePatch.Physical.Geometry.Contour
open Boxes Topology Concrete Filter Set Metric MeasureTheory Reflected Complex
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [Fintype ι] [DecidableEq ι]
  {μ : Measure (Phase V)} {Λ : Set (Phase V)} {s : Form (Phase V) ι}
  {β : ι → Phase V} {a : Chart μ Λ s β}
  {S Y φ φ₀ W : Coef (Phase V)} {Z : ι → Coef (Phase V)}
  {u₀ z₀ : ι → ℝ} {y₀ d₀ c M σ q δ A h τ : ℝ} {e : V →ₗ[ℝ] (ι → ℝ)}
  {u : V} {D : Set (Phase V)}

variable [FiniteDimensional ℝ V] [BorelSpace V] [μ.IsAddHaarMeasure]
    {C T L₀ : ℝ} {k : Test μ Λ} {E : ι → V}

theorem actual_cell_lines (r : WideInput a S Y Z u₀ z₀ y₀ d₀ c M σ δ A (e : V → ι → ℝ))
    (hp : PhaseResult a S Y Z u₀ z₀ y₀ d₀ φ φ₀ q)
    (hw : W = a.a.weight (q*c^2 : ℝ) δ A φ₀)
    (t : FrameSize ι c M σ q δ h A)
    (hc : 0 < c) (hc' : c ≤ 1/200) (hb : 0 < δ*A) (hb' : δ*A ≤ c)
    (hΛ : omega V c c 7 ⊆ Λ)
    (hA : A = h*L₀) (hh : 0 < h) (ht : 0 < T) (hC : 0 ≤ C)
    (hT : s.T = Boxes.radial V) (hU : ∀ i, s.U i = Boxes.slope (E i))
    (hY : s.Y = baseAxis 1 (0:V)) (hZ : ∀ i, s.Z i = baseAxis 0 (E i))
    (hE : ∀ i, ‖E i‖ ≤ 1)
    (hk : JetLines c T h C k.val)
    (hd : ∀ y : ℝ, ∀ b : V, |y| ≤ 1 → ‖b‖ ≤ 1 →
      JetLines c T h C (partialD (baseAxis y b) k.val)) :
    let v := mult μ Λ (weight L₀ W) k
    let C₁ := 2 * jetMultiplierBound ι M * C
    family s (LineInput ι c (δ*A) q L₀ h C₁ T v.val) ∧
    LineInput ι c (δ*A) q L₀ h C₁ T (CoreNorm.momentum h s.Y v).val s.T ∧
    FullInput ι c (δ*A) q L₀ h C₁ T v.val s.T ∧
    FullInput ι c (δ*A) q L₀ h C₁ T (CoreNorm.momentum h s.Y v).val s.T ∧
    (∀ i, FullInput ι c (δ*A) q L₀ h C₁ T
      ((δ:ℂ) • CoreNorm.momentum h (s.Z i) v).val s.T) ∧
    (∀ i, ∀ t : ℝ, |t| ≤ 1 → FullInput ι c (δ*A) q L₀ h C₁ T v.val (s.T + t • s.U i)) := by
  intro v C₁
  have hB : 1 ≤ jetMultiplierBound ι M := le_max_left _ _
  have lines {D : Set (Phase V)} (hD : D ⊆ closedOmega V c (δ*A) (33/16))
      {τ : ℝ} {u : V} (ht' : |τ| ≤ 1) (hu : ‖u‖ ≤ 1) :
      TranslatedInput ι D c q L₀ h C₁ T v.val (Boxes.shift τ u,0) :=
    weighted_test_lines (L₀ := L₀) (k := k) hc (by linarith) hb' ht hh hB hC ht' hu hD
      (phase_translation r hp hw hc hc' hb hb' t.hq hΛ hD ht' hu) hk
  have moms {D : Set (Phase V)} (hD : D ⊆ closedOmega V c (δ*A) (33/16))
      {x : Phase V} (hx : x ∈ tang s) (hj : JetLines c T h C (partialD x k.val))
      {d : ℂ} (hd' : ‖d‖ ≤ 1) :
      TranslatedInput ι D c q L₀ h C₁ T (d • CoreNorm.momentum h x v).val s.T := by
    rw [hT]
    exact weighted_momentum_lines (k := k) hc (by linarith) hb' ht hh
      (zero_le_one.trans hB) hC (τ := 1) (u := (0:V)) (by simp) (by simp) hD
      (phase_translation r hp hw hc hc' hb hb' t.hq hΛ hD (by simp) (by simp))
      hk hj hA d ((mul_le_of_le_one_left hh.le hd').trans (t.hh'.trans hB))
      (actual_multiplier r hp hw t hc hb hb' hΛ hD hx hd')
  have momY {D : Set (Phase V)} (hD : D ⊆ closedOmega V c (δ*A) (33/16)) :
      TranslatedInput ι D c q L₀ h C₁ T (CoreNorm.momentum h s.Y v).val s.T := by
    have hj : JetLines c T h C (partialD s.Y k.val) := hY.symm ▸ hd 1 0 (by simp) (by simp)
    simpa only [one_smul] using moms hD (tangY s) hj (d := 1) (by simp)
  have hcol : collar V c (δ*A) ⊆ closedOmega V c (δ*A) (33/16) := diff_subset
  have hfull : closedOmega V c (δ*A) (33/16) ⊆ closedOmega V c (δ*A) (33/16) := subset_rfl
  refine ⟨⟨?_,?_⟩,(momY hcol).line,?_,(momY hfull).full,?_,?_⟩
  · rw [hT]
    exact (lines hcol (τ := 1) (u := (0:V)) (by simp) (by simp)).line
  · intro i
    rw [hT,hU i,show Boxes.radial V + Boxes.slope (E i) = (Boxes.shift 1 (E i),0) by
      simp [Boxes.radial,Boxes.slope,Boxes.shift],
      show Boxes.radial V - Boxes.slope (E i) = (Boxes.shift 1 (-E i),0) by
      simp [Boxes.radial,Boxes.slope,Boxes.shift]]
    exact ⟨(lines hcol (τ := 0) (by simp) (hE i)).line,
      (lines hcol (τ := 1) (by simp) (hE i)).line,
      (lines hcol (τ := 1) (u := -E i) (by simp) (by rw [norm_neg]; exact hE i)).line⟩
  · rw [hT]
    exact (lines hfull (τ := 1) (u := (0:V)) (by simp) (by simp)).full
  · intro i
    have hj : JetLines c T h C (partialD (s.Z i) k.val) := by
      rw [hZ]
      exact hd 0 (E i) (by simp) (hE i)
    exact (moms hfull (tangZ s i) hj (d := (δ:ℂ))
      (by rw [norm_real,Real.norm_of_nonneg t.hd]; exact t.hd')).full
  intro i z hz
  rw [hT,hU,show Boxes.radial V + z • Boxes.slope (E i) = (Boxes.shift 1 (z • E i),0) by
    simp [Boxes.radial,Boxes.slope,Boxes.shift]]
  refine (lines hfull (τ := 1) (u := z • E i) (by simp) ?_).full
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg z) (hE i)).trans hz

end
end OnePatch.Physical.Geometry.Contour
