import KBall
import KInput

/-! Zero boundary data imply a potential in every positive rank. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open Metric Glancing RayBall MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 7500

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} {F : E → E [×(k+1)]→L[ℝ] ℝ} {A : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}

/-- The transform is in the given ball coordinates. The conclusion
expresses both sides of the potential equation in the same smooth
orthonormal frame. The coefficient field extends smoothly across the sphere. -/
theorem Iₘ_potential_of_dim_ge_three (dim : 3 ≤ Module.finrank ℝ E)
    (ho : IsOpen U) (hu : closedBall (0:E) 1 ⊆ U)
    (hA : SimpleMetric A U)
    (hf : ContDiffOn ℝ ∞ F U) (hs : ∀ x ∈ ball (0:E) 1, Polarization.Symmetric (F x))
    (hz : ∀ z T, BoundaryChord A U z T → Iₘ A U F z T = 0) :
    ∃ a : E → E [×k]→L[ℝ] ℝ, (∀ x, Polarization.Symmetric (a x)) ∧ ContDiff ℝ ∞ a ∧
      (∀ x ∈ sphere (0:E) 1, a x = 0) ∧
      EqOn (tensorInFrame (metricFrame A U) F)
        (Covariant.ds (leviFrame (metricFrame A U)) a) (ball (0:E) 1) := by
  obtain ⟨ht,hi,_⟩ := metricFrame_spec hA.toSmoothMetric
  exact tensor_local_potential dim ho hu ht hi (tensorInFrame_smooth ht hf)
    (fun x hx => tensorInFrame_symmetric (hs x hx)) hA.strict
    (metricFlow_spec ho hu hA.toSmoothMetric) hA.escape hA.regular
    (tensor_boundary_data ho hu hA.toSmoothMetric hz)

variable {ι : Type} [Fintype ι] [MeasurableSpace E] [BorelSpace E]
    {σ : E → E →L[ℝ] E} {f : E → E [×(k+1)]→L[ℝ] ℝ}

theorem FramePotential.vanish (e : OrthonormalBasis ι ℝ E)
    (μ : Measure (ball (0:E) 1)) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (h : FramePotential σ f) (hf : Continuous f)
    (hw : ∀ a : E → E [×k]→L[ℝ] ℝ, ContDiff ℝ ∞ a →
      (∀ x ∈ sphere (0:E) 1, a x = 0) →
      (∫ x : ball (0:E) 1, AllRanks.pair e.toBasis (f x.val)
        (Covariant.ds (leviFrame σ) a x.val) ∂μ) = 0) :
    ∀ x ∈ closedBall (0:E) 1, f x = 0 := by
  obtain ⟨a,_,ha,hb,he⟩ := h
  let p : E → ℝ := fun x => AllRanks.pair e.toBasis (f x) (f x)
  have hc : Continuous p := AllRanks.continuous_square e.toBasis hf
  have hz : (∫ x : ball (0:E) 1, p x.val ∂μ) = 0 := by
    rw [← hw a ha hb]
    apply integral_congr_ae
    filter_upwards with x
    change AllRanks.pair e.toBasis (f x.val) (f x.val) = _
    rw [← he x.property]
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn hc.continuousOn
  have hi : Integrable (fun x : ball (0:E) 1 => p x.val) μ :=
    (integrable_const C).mono' (hc.comp continuous_subtype_val).aestronglyMeasurable
      (Eventually.of_forall fun x => hC _ (ball_subset_closedBall x.property))
  have hp := Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg
    (show 0 ≤ (fun x : ball (0:E) 1 => p x.val) from fun _ => AllRanks.pos e.toBasis _) hi).mp hz)
    (hc.comp continuous_subtype_val) continuous_const
  have eq : EqOn f 0 (ball (0:E) 1) := fun x hx =>
    AllRanks.definite e.toBasis _ (congrFun hp ⟨x,hx⟩)
  rw [← closure_ball (0:E) one_ne_zero]
  exact fun _ hx => eq.closure hf continuous_const hx

end
end OnePatch.Physical.Geometry.Contour
