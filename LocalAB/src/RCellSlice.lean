import RCellExterior

/-! Restrict to the real slice before taking the radial continuation. -/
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

def cellEmbed : Site V →L[ℝ] CSite V :=
  (ContinuousLinearMap.fst ℝ (Space V) V).prod
    ((ContinuousLinearMap.snd ℝ (Space V) V).prod 0)

theorem cellPlace_embed (i : Index V a₀) (x : Coord V) :
    complexPlace i (x,0) = cellEmbed (spatial (place a₀ i.val x)) := by
  simp [complexPlace,cellEmbed]

theorem cell_site_partial (hu : ContDiff ℝ ∞ U)
    (he : ∀ᶠ p in 𝓝 y, ∀ θ, U (cellEmbed p) θ = H p (point (T/2) θ))
    (v : Phase V) (hv : v.2 = 0) (i : Index V a₀) (θ : ℝ) :
    fderiv ℝ U (cellEmbed y) (siteAxis i v) θ =
      fderiv ℝ (fun p => H p (point (T/2) θ)) y (projectedAxis i v) := by
  let L := (BoundedContinuousFunction.evalCLM (β := ℂ) ℂ θ).restrictScalars ℝ
  have h : L ∘ (U ∘ cellEmbed) =ᶠ[𝓝 y] fun p => H p (point (T/2) θ) :=
    he.mono fun _ h => h θ
  have heq : cellEmbed (projectedAxis i v) = siteAxis i v := by
    simp [cellEmbed,projectedAxis,siteAxis,hv]
  rw [← h.fderiv_eq,fderiv_comp y L.differentiableAt
    ((hu.comp cellEmbed.contDiff).differentiable (by simp) _),
    fderiv_comp y (hu.differentiable (by simp) _) cellEmbed.differentiableAt,L.fderiv,
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,heq]
  rfl

theorem cell_site_eval (ht : 0 < T) (hu : ContDiff ℝ ∞ U)
    (he : ∀ᶠ p in 𝓝 y, ∀ θ, U (cellEmbed p) θ = H p (point (T/2) θ))
    (hy : spatial (place a₀ i.val x) = y)
    (hS : s.S.2 = 0) (hY : s.Y.2 = 0) (hZ : ∀ j, (s.Z j).2 = 0) (hU : ∀ j, (s.U j).2 = 0)
    {W : ℝ →ᵇ ℂ} (hw : ∀ θ, W θ = deriv (H y) (point (T/2) θ)) (θ : ℝ) :
    cellAction ht s i (x,0) U W θ = exteriorSymbol s i x H y (point (T/2) θ) := by
  have h (v : Phase V) (hv : v.2 = 0) := cell_site_partial hu he v hv i θ
  rw [cellAction_eval,cellPlace_embed,hy,he.self_of_nhds,hw]
  simp only [exteriorSymbol,cellSymbol,h _ hS,h _ hY,fun j => h _ (hZ j),fun j => h _ (hU j)]

end
end OnePatch.Physical.Geometry.Contour
