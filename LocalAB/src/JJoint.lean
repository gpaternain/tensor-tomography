import JInversion
import JMixed
import JSmooth
import JTarget

/-! Joint smoothness on one fixed complex slope ball follows from the
rapid decay of the localized base Fourier transform there. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Function Module Metric Real OnePatch.Physical.Geometry.Contour
open scoped ContDiff Topology FourierTransform RealInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6800
variable {p : ℕ} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

variable {G : X → (Fin p → ℂ) → ℂ} {R : ℝ} {u : X × (Fin p → ℝ) → ℂ}

theorem JointSymbol.smooth (h : JointSymbol u G R) :
    ContDiffOn ℝ ∞ (synthesize G) (ball 0 (R/2)) := by
  refine smooth_integral (F := wave G) ?_ (fun y _ => h.measurable y) ?_
  · intro ξ y hy
    have hz : y.2 ∈ ball 0 R := by
      rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff] at hy
      exact mem_ball_zero_iff.mpr (hy.2.trans (half_lt_self h.pos))
    have hg : ContDiffAt ℝ ∞ (fun w : X × (Fin p → ℂ) => G ξ w.2) y :=
      (complex_smooth (h.holo ξ) hz).comp y contDiffAt_snd
    have he : ContDiff ℝ ∞ (fun w : X × (Fin p → ℂ) =>
        Complex.exp (2 * ↑Real.pi * Complex.I * ↑⟪ξ,w.1⟫)) := by
      exact (phaseLinear ξ).contDiff.cexp.comp contDiff_fst
    exact he.contDiffAt.mul hg
  · intro n
    obtain ⟨C,_,bound⟩ := mixed_bound (X := X) (Z := Fin p → ℂ) h.pos n
    obtain ⟨M,hM,hm,hi⟩ := h.rapid.majorant n
    refine ⟨fun ξ => C * ((1+‖ξ‖)^n * M ξ),hi.const_mul C,?_⟩
    intro ξ y hy
    exact (bound ξ (G ξ) (M ξ) (hM ξ) (h.holo ξ) (hm ξ) y hy).trans_eq (mul_assoc _ _ _)

theorem JointSymbol.joint (h : JointSymbol u G R) : Joint u := by
  have hsub : ball (0 : X) (R/2) ⊆ ball 0 R := ball_subset_ball (half_le_self h.pos.le)
  refine ⟨synthesize G,R/2,half_pos h.pos,?_,fun y _ => h.analytic_slope y,?_⟩
  · intro y hy z hz
    apply h.smooth.contDiffAt
    apply isOpen_ball.mem_nhds
    change (y,z) ∈ ball ((0 : X),(0 : Fin p → ℂ)) (R/2)
    rw [← ball_prod_same]
    exact ⟨hy,hz⟩
  · exact fun _ hy _ hx => h.agree (hsub hy) (ball_subset_ball (half_le_self h.pos.le) hx)

theorem joint_of_lp {V : (Fin p → ℂ) → Lp ℂ 2 (volume : Measure X)} {r : ℝ}
    (hr : 0 < r) (hR : 0 < R)
    (hd : DifferentiableOn ℂ V (ball 0 R))
    (hu : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ u z)
    (hv : ∀ᶠ x : Fin p → ℝ in 𝓝 0, ∀ᵐ y ∂volume, y ∈ ball 0 r →
      V (realAngles x) y = u (y,x)) : Joint u := by
  obtain ⟨_,_,h⟩ := joint_symbol hr hR hd hu hv
  exact h.joint

end
end OnePatch.Midpoint
