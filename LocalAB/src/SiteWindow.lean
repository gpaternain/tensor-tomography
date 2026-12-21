import CentreMass
import BaseScale
import SiteMeasure

namespace OnePatch.Physical.Geometry.Contour
open Recenter Set MeasureTheory Boxes Topology Metric Laurent.Circle
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 140000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a δ c T H : ℝ} {s : Signals V}

def region (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (a c : ℝ) :=
  dilate a '' ball (0 : Site V) (c/100)

theorem placed (a R : ℝ) (x : Site V) (z : ℝ) :
    place a (0,0,0,0,R) (join x z) = join (dilate a x) (R*z) := by
  simp [place,depth,join,dilate]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {U : Site V → ℝ →ᵇ ℂ}
    (μ : Measure (Coord V)) [μ.IsAddHaarMeasure]
    (m : Measure (Site V)) [m.IsAddHaarMeasure]

theorem center_window (ht : 0 < T) (hU : ContDiff ℝ ∞ U) (hs : HasCompactSupport U)
    (g : CoreGrowth s a c H T) (hv : Dominates s a c T U)
    (ha : 0 < a) (hc : 0 < c) (δ : ℝ)
    (cont : Continuous (mass m (region V a c) T U)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, ∀ hr : 4 ≤ R,
      (∫ z in Ioo (1-c/100) (1+c/100), ‖mass m (region V a c) T U (R*z)‖^2) ≤
        D * ∫ x in Q V (c/100), s.energy a δ (originBox V ha hr).val x ∂μ := by
  have hc' : 0 < c/100 := by positivity
  obtain ⟨C,hC,scale⟩ := base_scale m ha hc'
  obtain ⟨D,hD,fold⟩ := site_measure μ m
  let O := region V a c
  have ho : m O < ⊤ := (base_patch m ha hc').1
  have hp : 0 ≤ m.real O := measureReal_nonneg
  refine ⟨m.real O * (C*D),by positivity,?_⟩
  intro R hr
  let I := Ioo (1-c/100) (1+c/100)
  let f := fun w : Coord V => density T U (place a (0,0,0,0,R) w)
  let b := fun z : ℝ => ∫ x in ball (0 : Site V) (c/100), f (join x z) ∂m
  have fe : Continuous f := (density_cont ht hU).comp (place_continuous a _)
  have hf : (∫ z in I, b z) = D * ∫ w in Q V (c/100), f w ∂μ :=
    fold _ hc' f fe.continuousOn
  have hb : IntegrableOn b I := by
    let F := fun y : ℝ × Site V => f (join y.2 y.1)
    have hf' : Continuous F := fe.comp (by unfold join; fun_prop)
    have hi : IntegrableOn F (I ×ˢ ball 0 (c/100)) (volume.prod m) :=
      (hf'.continuousOn.integrableOn_compact (isCompact_Icc.prod
        (isCompact_closedBall (0 : Site V) (c/100)))).mono_set
          (prod_mono Ioo_subset_Icc_self ball_subset_closedBall)
    rw [IntegrableOn,← Measure.prod_restrict] at hi
    exact hi.integral_prod_left
  have hl : IntegrableOn (fun z => ‖mass m O T U (R*z)‖^2) I :=
    (((cont.comp (continuous_const.mul continuous_id)).norm.pow 2).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  refine (setIntegral_mono_on hl (hb.const_mul (m.real O * C)) measurableSet_Ioo ?_).trans ?_
  · intro z _
    have h := mass_squared m ht hU hs ho (R*z)
    have he := scale (fun x => density T U (join x (R*z)))
      ((density_cont ht hU).comp (by unfold join; fun_prop))
    apply h.trans_eq
    rw [show O = dilate a '' ball (0 : Site V) (c/100) from rfl,he,← mul_assoc]
    simp only [b,f,placed]
  · rw [integral_const_mul,hf]
    calc
      _ = m.real O * (C * D) * (∫ w in Q V (c/100), f w ∂μ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (compare_energy μ ht hU g hv ha hr δ) (by positivity)

end
end OnePatch.Physical.Geometry.Contour
