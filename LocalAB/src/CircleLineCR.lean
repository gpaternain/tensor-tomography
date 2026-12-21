import ComplexPatch


namespace OnePatch.Physical.Geometry.Contour
open Laurent Laurent.Circle Metric Topology Filter Set
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 170000

/-- The smooth real derivative is complex linear if each evaluation
has this property. No Cauchy estimate uniform in the parameter is required. -/
theorem circle_line {f : ℂ → ℝ →ᵇ ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (he : ∀ θ, DifferentiableAt ℂ (fun w => f w θ) z) :
    HasDerivAt f (fderiv ℝ f z 1) z := by
  rw [hasDerivAt_iff_hasFDerivAt]
  apply hasFDerivAt_of_restrictScalars ℝ hf.hasFDerivAt
  apply ContinuousLinearMap.ext
  intro w
  ext θ
  let L := BoundedContinuousFunction.evalCLM (β := ℂ) ℂ θ
  have e : (L.restrictScalars ℝ).comp (fderiv ℝ f z) =
      (fderiv ℂ (fun w => f w θ) z).restrictScalars ℝ :=
    ((L.restrictScalars ℝ).hasFDerivAt.comp z hf.hasFDerivAt).unique
      ((he θ).hasFDerivAt.restrictScalars ℝ)
  change w • ((L.restrictScalars ℝ).comp (fderiv ℝ f z)) 1 =
    ((L.restrictScalars ℝ).comp (fderiv ℝ f z)) w
  rw [e]
  exact (map_smul (fderiv ℂ (fun w => f w θ) z) w 1).symm.trans (by rw [smul_eq_mul,mul_one]; rfl)

variable {V Y X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    [TopologicalSpace X] {D : Set ℂ}
    {T ρ r : ℝ} {F : Space V → ℝ × V → ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {L : (ℝ × V) →L[ℝ] Y} {W : Space V × Y → ℂ}

/-- A family of lines with a fixed real base point on each line.
The direction in the complexified slope is allowed to vary with the label. -/
structure Lines (D : Set ℂ) (r : ℝ) (L : (ℝ × V) →L[ℝ] Y)
    (p : ℂ × X → CSite V) : Prop where
  cont : ContinuousOn p (D ×ˢ univ)
  inside : ∀ z ∈ D, ∀ x, p (z,x) ∈ ball 0 (r/2)
  base : ∀ z ∈ D, ∀ x, (p (z,x)).1 = (p (0,x)).1
  vertical : ∀ z ∈ D, ∀ x, DifferentiableAt ℂ (fun w => liftedSlope L (p (w,x))) z
  real : ∃ d : ℂ × X → CSite V, ContinuousOn d (D ×ˢ univ) ∧
    ∀ z ∈ D, ∀ x, HasFDerivAt (fun w => p (w,x))
      (fderiv ℝ (fun w => p (w,x)) z) z ∧ fderiv ℝ (fun w => p (w,x)) z 1 = d (z,x)


end
end OnePatch.Physical.Geometry.Contour
