import PairBound
import BaseProject

namespace OnePatch.Physical.Geometry
open MeasureTheory Filter Set Topology Gaussian
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {O : Set E} (m : Measure E) [m.IsAddHaarMeasure] {T : ℝ}
    {ν : Measure ℝ} [SFinite ν] (d : Gaussian.Data (E →ᵇ ℂ) ν T)
    {k : ℕ} {f : E × ℝ → ℂ}

variable (ht : 0 < T) (ho : m O < ⊤)
    (hw : Integrable (fun η => (Dyadic.weight k η * ‖baseNorm m O d η‖)^2))
include ht ho hw


theorem off_strip (hO : IsOpen O) (x : E) (hx : x ∈ O)
    (t : ℝ) (ht' : t ∉ Icc (-(2*T)) (2*T)) :
    (x,t) ∈ Transport.Off (inverseTest m O d) := by
  let U := (Icc (-(2*T)) (2*T))ᶜ
  have hU : IsOpen U := isClosed_Icc.isOpen_compl
  refine ⟨O ×ˢ U,hO.prod hU,⟨hx,ht'⟩,?_⟩
  intro f hf
  have h := tested_int m d ht ho hw (hf.mono (prod_mono Subset.rfl (subset_univ _)))
  unfold inverseTest
  apply integral_eq_zero_of_ae
  filter_upwards [h.prod_right_ae] with y hi
  let e := BoundedContinuousFunction.evalCLM ℂ (β := ℂ) y
  have iden (η : ℝ) :
      Gaussian.test (fun t => f (y,t)) η • (projectData d e).K η = onTest d f (y,η) := by
    rw [projectData_K]
    rfl
  have hψ := slice_test hf y
  have hψ' := hψ.1.continuous.integrable_of_hasCompactSupport (μ := volume) hψ.compact
  have hψ'' (u : ℝ) (hu : f (y,u) ≠ 0) : 2*T ≤ |u| := by
    by_contra! hlt
    exact hu (hψ.zero (fun h => h (abs_le.mp hlt.le)))
  have hii : Integrable (fun η => Gaussian.test (fun t => f (y,t)) η • (projectData d e).K η) := by
    simp_rw [iden]
    exact hi
  have hz := Gaussian.support (projectData d e) ht hψ' hψ'' hii
  simp_rw [iden] at hz
  exact hz

theorem frequency_zero {U : Set E} (hu : U ⊆ O) (hu' : IsOpen U)
    (hv : Transport.Vanishes (inverseTest m O d) (U ×ˢ univ)) :
    ∀ η, ∀ x ∈ U, d.K η x = 0 := by
  obtain ⟨χ,hχ,hχ'⟩ := compact_cutoff ht
  intro η
  refine detect m hu' (d.K η).continuous ?_
  intro g hg
  have hg' := hg.mono hu
  have hz : (projectData d (project m g hg')).K η = 0 := by
    apply Gaussian.compact_uniqueness _ ht χ hχ hχ'
    intro ψ hψ
    have hi := tested_int m d ht ho hw (product_test hg' hψ)
    have he : onTest d (fun p => g p.1 * ψ p.2) =
        fun p => g p.1 * (Gaussian.test ψ p.2 * d.K p.2 p.1) := by
      funext p
      have ht' : Gaussian.test (fun t => g p.1 * ψ t) p.2 = g p.1 * Gaussian.test ψ p.2 := by
        rw [Gaussian.test,Gaussian.test,← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)
      dsimp only [onTest]
      rw [ht',mul_assoc]
    rw [he] at hi
    obtain ⟨ha,hb⟩ := project_pair m g hg' d ψ hi
    exact ⟨ha,hb.trans (hv _ (product_test hg hψ))⟩
  rw [projectData_K,project_apply] at hz
  rw [← hz]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [hg'.zero hx,zero_mul])).symm

end
end OnePatch.Physical.Geometry

