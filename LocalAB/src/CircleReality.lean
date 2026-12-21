import CircleData

/-! Negative-frequency symmetry follows from reality of the real germ,
even after projection. The proof uses the convergent Laurent transform
series, so no symmetry of the angular measure is required. -/
namespace OnePatch.Physical.Geometry
open Filter Topology Laurent Laurent.Circle
open scoped ComplexConjugate BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {V W E X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℝ}

/-- A continuous real-linear relation on a germ holds on each
homogeneous Taylor term, even at points outside the convergence ball. -/
theorem germ_term_zero {p : FormalMultilinearSeries ℝ V W} {f : V → W}
    (hf : HasFPowerSeriesAt f p 0) (D : W →L[ℝ] E)
    (h : ∀ᶠ y in 𝓝 0, D (f y) = 0) (y : V) (n : ℕ) :
    D (term p n y) = 0 := by
  have ht : Tendsto (fun t : ℝ => t • y) (𝓝[≠] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun t : ℝ => t • y) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_id.smul (continuous_const (y := y))).continuousAt
        (x := (0 : ℝ)) |>.tendsto)
    exact h₀.mono_left nhdsWithin_le_nhds
  apply Laurent.coefficients_zero (a := fun j => D (term p j y))
  filter_upwards [ht.eventually hf.eventually_hasSum,ht.eventually h] with t hs hz
  rw [zero_add] at hs
  have hh := D.hasSum hs
  rw [hz] at hh
  apply hh.congr_fun
  intro j
  symm
  change D (term p j (t • y)) = _
  rw [term_smul,map_smul]

theorem germ_term_real {p : FormalMultilinearSeries ℝ V W} {f : V → W}
    (hf : HasFPowerSeriesAt f p 0) (P : W →L[ℂ] E) (c : E →ₗᵢ[ℝ] E)
    (h : ∀ᶠ y in 𝓝 0, c (P (f y)) = P (f y)) (y : V) (n : ℕ) :
    c (P (term p n y)) = P (term p n y) := by
  let D := (c.toContinuousLinearMap - ContinuousLinearMap.id ℝ E).comp (P.restrictScalars ℝ)
  apply sub_eq_zero.mp
  apply germ_term_zero hf D _ y n
  exact h.mono (fun _ hy => sub_eq_zero.mpr hy)

variable [CompleteSpace W] [CompleteSpace E]
    {p : FormalMultilinearSeries ℝ (ℝ × V) W} {f : ℝ × V → W}
    {b : V} {m : ℕ}

theorem circle_project_conj (hr : 0 < r) (m : ℕ)
    (h : r⁻¹ • ((1,b) : ℝ × V) ∈ EMetric.ball 0 p.radius)
    (P : W →L[ℂ] E) (c : E →ₗᵢ[ℝ] E)
    (hc : ∀ z : ℂ, ∀ w : E, c (z • w) = conj z • c w)
    (hreal : ∀ n : ℕ, c (P (term p n (1,b))) = P (term p n (1,b))) (η : ℝ) :
    (projectData (circleData hr (boundary hr m p b)) P).K (-η) =
      c ((projectData (circleData hr (boundary hr m p b)) P).K η) := by
  rw [projectData_K,projectData_K,circleData_K,circleData_K]
  have h₁ := P.hasSum (integral_series hr m p b h (-η))
  have h₂ := c.toContinuousLinearMap.hasSum (P.hasSum (integral_series hr m p b h η))
  apply h₁.unique
  apply h₂.congr_fun
  intro j
  symm
  change c (P (η^j • (((-Complex.I)^j / (j.factorial : ℂ)) • term p (j+m) (1,b)))) =
    P ((-η)^j • (((-Complex.I)^j / (j.factorial : ℂ)) • term p (j+m) (1,b)))
  rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,smul_smul,map_smul P,map_smul P,hc,hreal]
  congr 1
  rw [Complex.ofReal_pow,Complex.ofReal_pow,Complex.ofReal_neg,map_mul,map_pow,
    Complex.conj_ofReal,map_div₀,map_pow,map_neg,Complex.conj_I,neg_neg,map_natCast,
    ← mul_div_assoc,← mul_div_assoc,← mul_pow,← mul_pow]
  rw [neg_mul_neg]

theorem circle_project_reality (hf : HasFPowerSeriesAt f p 0) (hr : 0 < r) (m : ℕ)
    (h : r⁻¹ • ((1,b) : ℝ × V) ∈ EMetric.ball 0 p.radius)
    (P : W →L[ℂ] E) (c : E →ₗᵢ[ℝ] E)
    (hc : ∀ z : ℂ, ∀ w : E, c (z • w) = conj z • c w)
    (hreal : ∀ᶠ y in 𝓝 0, c (P (f y)) = P (f y)) (η : ℝ) :
    ‖(projectData (circleData hr (boundary hr m p b)) P).K (-η)‖ =
      ‖(projectData (circleData hr (boundary hr m p b)) P).K η‖ := by
  rw [circle_project_conj hr m h P c hc (germ_term_real hf P c hreal _),c.norm_map]

omit [CompleteSpace E] in
theorem circle_reality (hf : HasFPowerSeriesAt f p 0) (hr : 0 < r) (m : ℕ)
    (h : r⁻¹ • ((1,b) : ℝ × V) ∈ EMetric.ball 0 p.radius)
    (c : W →ₗᵢ[ℝ] W)
    (hc : ∀ z : ℂ, ∀ w : W, c (z • w) = conj z • c w)
    (hreal : ∀ᶠ y in 𝓝 0, c (f y) = f y) (η : ℝ) :
    ‖(circleData hr (boundary hr m p b)).K (-η)‖ =
      ‖(circleData hr (boundary hr m p b)).K η‖ := by
  have he := circle_project_reality hf hr m h (ContinuousLinearMap.id ℂ W) c hc hreal η
  simpa only [projectData_K, ContinuousLinearMap.id_apply] using he

section Evaluation
variable [TopologicalSpace X]
    {q : FormalMultilinearSeries ℝ (ℝ × V) (X →ᵇ ℂ)} {u : ℝ × V → (X →ᵇ ℂ)}

/-- In the scalar evaluation case, reality is needed only at the
single point x being tested. -/
theorem circle_eval_reality (hu : HasFPowerSeriesAt u q 0) (hr : 0 < r) (m : ℕ)
    (h : r⁻¹ • ((1,b) : ℝ × V) ∈ EMetric.ball 0 q.radius)
    (x : X) (hreal : ∀ᶠ y in 𝓝 0, conj (u y x) = u y x) (η : ℝ) :
    ‖(circleEval hr (boundary hr m q b) x).K (-η)‖ =
      ‖(circleEval hr (boundary hr m q b) x).K η‖ :=
  circle_project_reality hu hr m h (BoundedContinuousFunction.evalCLM ℂ x)
    Complex.conjLIE.toLinearIsometry (fun z w => map_mul conj z w) hreal η

end Evaluation
end
end OnePatch.Physical.Geometry
