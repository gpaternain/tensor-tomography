import RCellSymbol
import MarkedTransport

/-! Analyticity of the rescaled spray symbol in the radial parameter. -/
namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] {a₀ c q T δ d B A M σ₀ K C₁ K₁ K₂ rank h L : ℝ}
    {E : ι → V}

variable {U : CSite V → ℝ →ᵇ ℂ} {H : Site V → ℂ → ℂ} {r ρ : ℝ}
    {F : Space V → ℝ × V → ℂ} {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {s : Form (Phase V) ι} {i : Index V a₀} {x : Coord V}
    {y : Site V} {z : ℂ}
open Laurent.Circle
open scoped ENat

def projectedAxis (i : Index V a₀) (v : Phase V) : Site V :=
  ((siteAxis i v).1,(siteAxis i v).2.1)

def exteriorSymbol (s : Form (Phase V) ι) (i : Index V a₀) (x : Coord V)
    (H : Site V → ℂ → ℂ) (y : Site V) (z : ℂ) : ℂ :=
  cellSymbol s i (x,0) z (H y z) (deriv (H y) z)
    (fun v => fderiv ℝ (fun p => H p z) y (projectedAxis i v))

theorem SlopeData.symbol_analytic (g : SlopeData T ρ r F P H)
    (s : Form (Phase V) ι) (i : Index V a₀) (x : Coord V)
    (hy : y ∈ ball 0 r) (hz : T/2 ≤ ‖z‖) :
    AnalyticAt ℂ (exteriorSymbol s i x H y) z := by
  have ha := exterior_of_joint isOpen_ball (by linarith [g.positive] : T/4 < T/2)
    (fun x hx z hz => (g.smooth x hx z hz).of_le
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) g.holo
  obtain ⟨h,d⟩ := ha y hy z hz
  have hb : AnalyticAt ℂ (fun w : ℂ => -w) z := analyticAt_id.neg
  unfold exteriorSymbol cellSymbol
  dsimp only
  apply AnalyticAt.fun_add
  · apply AnalyticAt.fun_add
    · apply AnalyticAt.fun_add
      · apply AnalyticAt.fun_add
        · apply AnalyticAt.fun_add
          · exact analyticAt_const.fun_mul (d _)
          · exact analyticAt_const.fun_mul (analyticAt_const.fun_mul (hb.fun_mul (d _)))
        · apply Finset.univ.analyticAt_sum
          intro j _
          exact analyticAt_const.fun_mul (analyticAt_const.fun_mul (d _))
      · apply Finset.univ.analyticAt_sum
        intro j _
        exact analyticAt_const.fun_mul (analyticAt_const.fun_mul ((hb.fun_pow _).fun_mul h.deriv))
    · apply Finset.univ.analyticAt_sum
      intro j _
      exact analyticAt_const.fun_mul (analyticAt_const.fun_mul ((hb.fun_pow _).fun_mul (d _)))
  · apply Finset.univ.analyticAt_sum
    intro j _
    exact analyticAt_const.fun_mul ((hb.fun_pow _).fun_mul h)

theorem SlopeData.symbol_extend (g : SlopeData T ρ r F P H)
    (hy : y ∈ ball 0 r) {N : ℕ} {c : ℕ → ℂ}
    (hs : ∀ᶠ t : ℝ in atTop, exteriorSymbol s i x H y t =
        ∑ n ∈ Finset.range N, (t:ℂ)^((N:ℤ)-1-n) * c n) :
    ∀ z : ℂ, T/2 ≤ ‖z‖ → exteriorSymbol s i x H y z =
      ∑ n ∈ Finset.range N, z^((N:ℤ)-1-n) * c n := by
  apply exterior_unique (g := fun z => ∑ n ∈ Finset.range N, z^((N:ℤ)-1-n) * c n)
    (fun _ hz => g.symbol_analytic s i x hy hz) _ hs
  intro z _
  refine (Finset.range N).analyticAt_sum
    (f := fun (n : ℕ) (z : ℂ) => z^((N:ℤ)-1-n) * c n) ?_
  intro n hn
  have hid : AnalyticAt ℂ (fun z : ℂ => z) z := analyticAt_id
  have h : (0:ℤ) ≤ (N:ℤ)-1-n := by
    have := Finset.mem_range.mp hn
    omega
  exact (hid.fun_zpow_nonneg h).fun_mul analyticAt_const

end
end OnePatch.Physical.Geometry.Contour
