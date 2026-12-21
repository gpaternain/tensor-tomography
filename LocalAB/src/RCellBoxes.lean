import RCellOperator
import RCellCutScale
import JetLineTests

/-! The pointwise input left after cutoff, contour and analytic estimates. -/
namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] {a₀ c q T δ d B A M σ₀ K C₁ K₁ K₂ rank h L : ℝ}
    {E : ι → V}


variable [MeasurableSpace V] [DecidableEq ι]

def PhysicalBoxes (μ : Measure (Coord V)) (ν : Measure V) (E : ι → V)
    (U : CSite V → ℝ →ᵇ ℂ) (a₀ c q δ T rank M σ₀ : ℝ) : Prop :=
  ∃ R₀ : ℝ, ∀ (j : ℕ) (i : Index V a₀),
    R₀ < R i → (R i)⁻¹ ≤ c/8 → Recenter.L j i < 8*T*R i →
    let h := (R i)⁻¹
    let A := h*Recenter.L j i
    let Λ := omega V c c 8
    let ρ := BoxMass.scaled μ ν h
    ∃ (s : Form (Phase V) ι) (β : ι → Phase V)
      (a : Chart ρ Λ s β) (S Y : Coef (Phase V)) (Z : ι → Coef (Phase V))
      (Γ : SprayPoly.Gamma (Phase V) ι) (σ : ℝ) (e : V →ₗ[ℝ] (ι → ℝ)),
      Good s.S ∧ s.T = Boxes.radial V ∧ (∀ l, s.U l = Boxes.slope (E l)) ∧
      s.Y = baseAxis 1 (0:V) ∧ (∀ l, s.Z l = baseAxis 0 (E l)) ∧
      (∀ l, β l = (0,E l)) ∧ σ ≤ σ₀ ∧ FrameSize ι c M σ q δ h A ∧
      WideInput a S Y Z (e i.val.2.2.2.1) (e i.val.2.2.1) i.val.2.1 (depth a₀ i.val)
        c M σ δ A e ∧
      FrameSpray a Γ (e i.val.2.2.2.1) (depth a₀ i.val) h rank M σ ∧
      ∀ x ∈ omega V c (δ*A) 2, cellOperator s h (unbuffered T U i) x = 0

end
end OnePatch.Physical.Geometry.Contour
