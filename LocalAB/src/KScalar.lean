import KSBase
import KSSpan

/-! Scalar injectivity follows from the positive ranks two and one
by squaring the degree-one primitive. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function Metric Glancing RayBall
open OnePatch.Boundary OnePatch.RankTwo
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 6500

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {f : E → ℝ}

/-- The scalar result for smooth functions on a neighborhood of the closed ball. -/
theorem I₀_injective_of_dim_ge_three (dim : 3 ≤ Module.finrank ℝ E)
    (ho : IsOpen U) (hu : closedBall (0:E) 1 ⊆ U)
    (hA : SimpleMetric A U) (hf : ContDiffOn ℝ ∞ f U)
    (hz : ∀ z T, BoundaryChord A U z T → I₀ A U f z T = 0) :
    ∀ x ∈ closedBall (0:E) 1, f x = 0 := by
  let g := leviFrame (metricFrame A U)
  have H := metricFlow_spec ho hu hA.toSmoothMetric
  obtain ⟨ht,hi,_⟩ := metricFrame_spec hA.toSmoothMetric
  have hz' := pureTrace_data ho hu hA.toSmoothMetric hz
  obtain ⟨a,_,ha,ha₀,ea⟩ := tensor_local_potential (k := 1) dim ho hu ht hi
    (pureTrace_smoothOn hf) (fun x _ => pureTrace_symmetric f x)
    hA.strict H hA.escape hA.regular hz'
  obtain ⟨r,hr,hU,heq⟩ := contract_ball ho hu
  let F := f ∘ r
  have hF : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.mpr fun x =>
    (hf.contDiffAt (ho.mem_nhds (hU x))).comp x hr.contDiffAt
  have agree (x : E) (hx : x ∈ closedBall (0:E) 1) : F x = f x :=
    congrArg f (heq x hx).eq_of_nhds
  have da : ∀ x ∈ ball (0:E) 1, ∀ v : E, ‖v‖ = 1 → diag (Covariant.ds g a x) v = F x := by
    intro x hx v hv
    rw [agree x (ball_subset_closedBall hx)]
    change diag (Covariant.ds (leviFrame (metricFrame A U)) a x) v = _
    rw [← ea hx,pureTrace_diag,hv,one_pow,mul_one]
  have hd := tensor_square_zero_data H ha ha₀ hF da
  have hm : ContDiff ℝ ∞ (fun x => (2 * F x) • a x) := (contDiff_const.mul hF).smul ha
  have sym : ∀ x ∈ ball (0:E) 1, Polarization.Symmetric ((2 * F x) • a x) := by
    intro x _ v π
    exact congrArg ((2 * F x) • a x) (funext fun i => congrArg v (Subsingleton.elim (π i) i))
  obtain ⟨b,_,hb,hb₀,eb⟩ := tensor_local_potential (k := 0) dim ho hu ht hi
    hm.contDiffOn sym hA.strict H hA.escape hA.regular hd
  have db : ∀ x ∈ ball (0:E) 1, ∀ v : E, ‖v‖ = 1 →
      diag (Covariant.ds g b x) v = diag ((2 * F x) • a x) v :=
    fun _ hx v _ => congrArg (fun T => diag T v) (eb hx).symm
  have square := tensor_square_eq H hA.escape (strict_ball hA.strict) ha ha₀ hb hb₀ da db
  have haz : ∀ x ∈ ball (0:E) 1, a x = 0 :=
    fun x hx => one_form_zero_of_square (by omega) (square x hx)
  have zero := pureTrace_zero_of_potential (by omega) haz ea
  have eq : EqOn F 0 (ball (0:E) 1) :=
    fun x hx => (agree x (ball_subset_closedBall hx)).trans (zero x hx)
  intro x hx
  have hcl : x ∈ closure (ball (0:E) 1) := by rwa [closure_ball _ one_ne_zero]
  exact (agree x hx).symm.trans (eq.closure hF.continuous continuous_const hcl)

end
end OnePatch.Physical.Geometry.Contour
