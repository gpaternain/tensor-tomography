import CircleData

/-! Circle traces compactly supported in the base give a single
Banach-valued contour. Compactness of the range yields continuity
in the uniform norm after interchanging the two variables. -/
namespace OnePatch.Physical.Geometry.Contour
open Filter Set Topology Laurent.Circle
open scoped BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1200000

variable {E : Type*} [NormedAddCommGroup E] {T : ℝ}

theorem flip_trace (U : E → ℝ →ᵇ ℂ) (hu : Continuous U) (hc : HasCompactSupport U) :
    ∃ V : ℝ →ᵇ E →ᵇ ℂ, ∀ θ x, V θ x = U x θ := by
  have hK : IsCompact (range U) := hc.isCompact_range hu
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  have hb (θ : ℝ) (x : E) : ‖U x θ‖ ≤ M :=
    ((U x).norm_coe_le_norm θ).trans (hM (U x) (mem_range_self _))
  let f := fun θ : ℝ => BoundedContinuousFunction.ofNormedAddCommGroup (fun x => U x θ)
    (BoundedContinuousFunction.continuous_eval_const.comp hu) M (hb θ)
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    apply Metric.continuousAt_iff'.mpr
    intro ε hε
    have h : ∀ᶠ t in 𝓝 θ, ∀ u ∈ range U, dist (u t) (u θ) < ε/2 := by
      apply hK.eventually_forall_of_forall_eventually
        (P := fun (t : ℝ) (u : ℝ →ᵇ ℂ) => dist (u t) (u θ) < ε/2)
      intro u _
      have hs : Continuous (fun p : ℝ × (ℝ →ᵇ ℂ) => dist (p.2 p.1) (p.2 θ)) :=
        (BoundedContinuousFunction.continuous_eval.comp continuous_swap).dist
          (BoundedContinuousFunction.continuous_eval_const.comp continuous_snd)
      exact hs.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos hε))
    filter_upwards [h] with t ht
    apply lt_of_le_of_lt _ (half_lt_self hε)
    exact (BoundedContinuousFunction.dist_le (half_pos hε).le).mpr
      (fun x => (ht (U x) (mem_range_self _)).le)
  have hb' (θ : ℝ) : ‖f θ‖ ≤ M :=
    BoundedContinuousFunction.norm_le_of_nonempty.mpr (hb θ)
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup f hf M hb', fun _ _ => rfl⟩

theorem realize (hT : 0 < T) (U : E → ℝ →ᵇ ℂ) (hu : Continuous U)
    (hc : HasCompactSupport U) :
    ∃ d : Gaussian.Data (E →ᵇ ℂ) circleMeasure T, ∀ η x, d.K η x = integral T (U x) η := by
  obtain ⟨V,hV⟩ := flip_trace U hu hc
  refine ⟨circleData hT V, ?_⟩
  intro η x
  rw [circleData_K, ← circleEval_K hT V x η, ← circleData_K hT (U x) η]
  have hh : circleEval hT V x = circleData hT (U x) := by
    have ha : (circleEval hT V x).a = (circleData hT (U x)).a := by
      funext θ
      change (2*Real.pi:ℝ)⁻¹ • (point T θ • V θ x) =
        (2*Real.pi:ℝ)⁻¹ • (point T θ • U x θ)
      rw [hV]
    unfold circleEval projectData circleData at *
    congr
  rw [hh]

end
end OnePatch.Physical.Geometry.Contour

