import SGPair
import SGBox

namespace OnePatch.Physical.Geometry.Contour.Glancing
open Set Filter Topology Function
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6800

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

open OnePatch.Boundary OnePatch.RankTwo OnePatch.Ray OnePatch.Geometry
variable {V Q : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {O : Set V} {γ : Ray.Family V Q} {R : ℝ} {ρ : V → ℝ} {g : RankTwo.Frame V}

def geodesicField (g : RankTwo.Frame V) (z : V × V) : V × V :=
  (g.σ z.1 z.2,-g.Γ z.1 z.2 z.2)

def along (g : RankTwo.Frame V) (ρ : V → ℝ) (z : V × V) :=
  fderiv ℝ ρ z.1 (g.σ z.1 z.2)

/-- A global defining function, negative in the interior, with positive
second derivative on every unit tangency. -/
def StrictBoundary (g : RankTwo.Frame V) (ρ : V → ℝ) (O : Set V) : Prop :=
  ContDiff ℝ ∞ ρ ∧ (∀ x, x ∈ O ↔ ρ x < 0) ∧ (∀ x, x ∈ closure O ↔ ρ x ≤ 0) ∧
  (∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) ∧
  ∀ z : V × V, ρ z.1 = 0 → ‖z.2‖ = 1 → along g ρ z = 0 →
    0 < fderiv ℝ (along g ρ) z (geodesicField g z)

theorem strict_zeros (hd : StrictBoundary g ρ O) (hσ : ContDiff ℝ ∞ g.σ)
    {φ : ℝ × (V × V) → V × V} (hφ : ContDiff ℝ ∞ φ) {p : V × V}
    (hu : ∀ s, ‖(φ (s,p)).2‖ = 1)
    (hODE : ∀ s, (φ (s,p)).1 ∈ closure O → ∀ᶠ r in 𝓝 s,
      HasDerivAt (fun t => φ (t,p)) (geodesicField g (φ (r,p))) r) :
    StrictZeros (fun z => ρ (φ z).1) p := by
  let B := fun z => ρ (φ z).1
  have hs : ContDiff ℝ ∞ B := hd.1.comp hφ.fst
  have hL : ContDiff ℝ ∞ (along g ρ) :=
    ((hd.1.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply
      ((hσ.comp contDiff_fst).clm_apply contDiff_snd)
  intro s hz h0
  have hx := hODE s ((hd.2.2.1 _).mpr (le_of_eq hz))
  have he : (fun t => normal B (t,p)) =ᶠ[𝓝 s] fun t => along g ρ (φ (t,p)) := by
    filter_upwards [hx] with r hr
    have d := (hd.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hr.fst
    exact (deriv_normal hs r p).unique d
  have hh := (hL.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hx.self_of_nhds
  have heq := (deriv_normal (normal_smooth hs) s p).unique (hh.congr_of_eventuallyEq he)
  change 0 < normal (normal B) (s,p)
  rw [heq]
  exact hd.2.2.2.2 _ hz (hu s) (he.self_of_nhds.symm.trans h0)

end
end OnePatch.Physical.Geometry.Contour.Glancing
