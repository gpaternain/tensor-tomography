import MFPhysical
import MALift
import MBTransfer

/-! Real periodic data for the original function suffice to pass from the
physical germ to the uniform extension used at contact. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Real OnePatch.Packets
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6500
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
variable {Ψ : ℝ → Type*} {C : Coefficients E Ψ}
    {U : (Family E Ψ)ˣ} {P F χ D : Family E Ψ}

open OnePatch.Midpoint OnePatch.Physical.Geometry.Contour Metric
variable {p m : ℕ} {μ : Measure (Fin p → ℝ)} [IsProbabilityMeasure μ]
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {v : Test E} {b : OrthonormalBasis (Fin p) ℝ E} {s : ℝ}
  {F₀ : Space Z → ℝ × Z → ℂ}

theorem PhysicalGerm.uniform (h : PhysicalGerm b v s)
    {u : (Fin m → ℝ) → (Fin p → ℝ) → ℂ}
    (w : (Fin p → ℝ) → Lp ℂ 2 (volume : Measure (ℝ × E)))
    (hw : ∀ᶠ x : Fin p → ℝ in 𝓝 0, (fun y => w x y) =ᵐ[volume]
      (ball (0 : ℝ × E) s).indicator (fun y => physical v y (slopeFrame b x)))
    (data : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ c : OnePatch.Physical.Geometry.Contour.Spectrum m p → ℂ,
       RealFourierData μ (fun z => w (fun i => (z i).re)) u t c)
    (A : Space Z →L[ℝ] (Fin m → ℝ)) (B : (ℝ × Z) →L[ℝ] (Fin p → ℝ))
    (hB : ‖B‖ ≤ 1) {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (he : ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 a, u (A x) (B y) = F₀ x y) :
    ∃ (ρ : ℝ) (P : Space Z → FormalMultilinearSeries ℝ (ℝ × Z) ℂ)
      (G : Space Z × (Fin p → ℂ) → ℂ), 0 < ρ ∧ ρ ≤ a ∧
      ∀ T : ℝ, 8 / ρ ≤ T → Extension T ρ (min r 1) F₀ P (chartSlope B) G := by
  obtain ⟨V,δ,hδ,hhol,hreal⟩ := h
  refine uniform_extension_of_ball hδ hhol (real_data_transfer ?_ data) A B hB hr ha he
  filter_upwards [hreal,hw] with x hx hx'
  exact Lp.ext (hx.trans hx'.symm)

end
end OnePatch.Angular.Calculus.Realization
