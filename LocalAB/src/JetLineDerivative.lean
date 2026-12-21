import JetLineQuadratic

/-! A locally quadratic dependence survives a transverse derivative.
The proof differentiates a three-sample identity in the base point,
without choosing differentiable polynomial coefficients. -/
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


omit [MeasurableSpace V] [DecidableEq ι] [Fintype ι] in
theorem translated_partialD {f : Phase V → ℂ} (hf : ContDiff ℝ ∞ f)
    (v p z : Phase V) :
    partialD v (fun x => f (x+z)) p = partialD v f (p+z) := by
  have h := (hf.differentiable (by simp) _).hasFDerivAt.comp p
    ((hasFDerivAt_id p).add_const z)
  exact DFunLike.congr_fun h.fderiv v

omit [MeasurableSpace V] [DecidableEq ι] [Fintype ι] in
theorem translated_partialD_quadratic {f : Phase V → ℂ} (hf : ContDiff ℝ ∞ f)
    (v p w : Phase V) (hc : 0 < c)
    (hp : ∀ y : ℝ, |y| < c/4 → ∀ᶠ x in 𝓝 p,
      ∃ a b d : ℂ, ∀ t ∈ ({0,c/8,-(c/8),y} : Set ℝ),
        f (x + t • w) = a + b * (t:ℂ) + d * (t:ℂ)^2) :
    ∃ a b d : ℂ, ∀ y : ℝ, |y| < c/4 →
      partialD v f (p + y • w) = a + b * (y:ℂ) + d * (y:ℂ)^2 := by
  let t := c/8
  let F := fun (y : ℝ) (x : Phase V) => f (x + y • w)
  let b := ((1:ℂ)/(2*(t:ℂ))) • F t + (-(1:ℂ)/(2*(t:ℂ))) • F (-t)
  let d := ((1:ℂ)/(2*(t:ℂ)^2)) • F t + ((1:ℂ)/(2*(t:ℂ)^2)) • F (-t) +
    (-(1:ℂ)/(t:ℂ)^2) • F 0
  have hF (y : ℝ) : ContDiff ℝ ∞ (F y) := hf.comp (contDiff_id.add contDiff_const)
  have hs (z : ℂ) (y : ℝ) : ContDiff ℝ ∞ (z • F y) :=
    (contDiff_const (c := z)).mul (hF y)
  have hb : ContDiff ℝ ∞ b :=
    (hs ((1:ℂ)/(2*(t:ℂ))) t).add (hs (-(1:ℂ)/(2*(t:ℂ))) (-t))
  have hd : ContDiff ℝ ∞ d :=
    ((hs ((1:ℂ)/(2*(t:ℂ)^2)) t).add (hs ((1:ℂ)/(2*(t:ℂ)^2)) (-t))).add
      (hs (-(1:ℂ)/(t:ℂ)^2) 0)
  refine ⟨partialD v (F 0) p,partialD v b p,partialD v d p,?_⟩
  intro y hy
  have ht : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold t; positivity)
  have eq : F y =ᶠ[𝓝 p] (F 0 + (y:ℂ) • b + (y:ℂ)^2 • d) := by
    filter_upwards [hp y hy] with x hx
    obtain ⟨a,B,D,h⟩ := hx
    have h' (r : ℝ) (hr : r ∈ ({0,t,-t,y} : Set ℝ)) : F r x =
        a + B * (r:ℂ) + D * (r:ℂ)^2 := h r hr
    simp only [b,d,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h' y (by simp),
      h' t (by simp),h' (-t) (by simp),h' 0 (by simp),ofReal_neg,ofReal_zero]
    field_simp [ht]
    ring_nf
  rw [← translated_partialD hf]
  change partialD v (F y) p = _
  have e := DFunLike.congr_fun (eq.fderiv_eq (𝕜 := ℝ)) v
  change partialD v (F y) p = partialD v (F 0 + (y:ℂ) • b + (y:ℂ)^2 • d) p at e
  have hb' : ContDiff ℝ ∞ ((y:ℂ) • b) := (contDiff_const (c := (y:ℂ))).mul hb
  have hd' : ContDiff ℝ ∞ ((y:ℂ)^2 • d) := (contDiff_const (c := (y:ℂ)^2)).mul hd
  have hh : ContDiff ℝ ∞ (F 0 + (y:ℂ) • b) := (hF 0).add hb'
  rw [e,partial_add hh hd',partial_add (hF 0) hb',partial_smul hb,partial_smul hd]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end
end OnePatch.Physical.Geometry.Contour
