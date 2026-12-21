import SCProject

/-! Smoothness of the real homogeneous primitive passes to its normalized
remainder in every angular chart, even if the inverse angular chart is
only continuous. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Projection OnePatch.Ray
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 160000

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {u : E × Vel E → ℝ}

/-- Smoothness of the positive homogeneous extension away from zero. -/
structure SmoothPrimitive (u : E × Vel E → ℝ) where
  U : E × E → ℝ
  smooth : ∀ z : E × E, z.2 ≠ 0 → ContDiffAt ℝ ∞ U z
  homogeneous : ∀ x : E, ∀ v : Vel E, ∀ r : ℝ, 0 < r → U (x,r • v.val) = r * u (x,v)

namespace SmoothPrimitive

variable (P : SmoothPrimitive u)

theorem unit (x : E) (v : Vel E) : P.U (x,v.val) = u (x,v) := by
  simpa using P.homogeneous x v 1 one_pos

omit [NormedSpace ℝ E] in
private theorem nz (v : Vel E) : v.val ≠ 0 :=
  norm_ne_zero_iff.mp ((show ‖v.val‖ = 1 from v.property).trans_ne one_ne_zero)

include P in
theorem continuous : Continuous u := by
  have he : u = P.U ∘ (fun z : E × Vel E => (z.1,z.2.val)) :=
    funext fun z => (P.unit _ _).symm
  rw [he,continuous_iff_continuousAt]
  intro z
  exact (P.smooth _ (nz z.2)).continuousAt.comp
    (continuousAt_fst.prodMk (continuous_subtype_val.continuousAt.comp continuousAt_snd))

include P in
theorem samples (v : Vel E) : ContDiff ℝ ∞ (fun x => u (x,v)) := by
  have he : (fun x => u (x,v)) = P.U ∘ (fun x => (x,v.val)) :=
    funext fun x => (P.unit _ _).symm
  rw [he,contDiff_iff_contDiffAt]
  intro x
  exact (P.smooth _ (nz v)).comp x (contDiffAt_id.prodMk contDiffAt_const)

def normalize (s : Sampler E 1) : SmoothPrimitive (Ray.remainder s u) := by
  let a : E → E [×1]→L[ℝ] ℝ := fun x => s.coeff (fun w => u (x,w))
  let A := (continuousMultilinearCurryFin1 ℝ E ℝ) ∘ a
  have ha : ContDiff ℝ ∞ a :=
    contDiff_iff_contDiffAt.mpr fun _ => s.smooth (w := u) fun r => (P.samples r).contDiffAt
  have hA : ContDiff ℝ ∞ A :=
    (continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp ha
  refine ⟨fun z => P.U z - A z.1 z.2,?_,?_⟩
  · intro z hz
    exact (P.smooth z hz).sub ((hA.contDiffAt.comp z contDiffAt_fst).clm_apply contDiffAt_snd)
  · intro x v r hr
    dsimp only
    rw [P.homogeneous x v r hr,map_smul,smul_eq_mul,← mul_sub]
    change r * (u (x,v) - continuousMultilinearCurryFin1 ℝ E ℝ (a x) v.val) = _
    rw [RankTwo.one]
    rfl

include P in
theorem local_chart (c : VelocityChart E V) (p : E × V) :
    ∀ᶠ z : E × E in 𝓝 (p.1,(c.θ p.2).val),
      ContDiffAt ℝ ∞ (fun z : E × E => ‖z.2‖ * (u ∘ c.lift) (z.1,c.radial z.2)) z := by
  have he : (fun z : E × E => ‖z.2‖ * (u ∘ c.lift) (z.1,c.radial z.2)) =ᶠ[𝓝
      (p.1,(c.θ p.2).val)] P.U := by
    filter_upwards [continuousAt_snd.tendsto.eventually (c.radial_image p.2)] with z hz
    have ht := P.homogeneous z.1 (c.θ (c.radial z.2)) ‖z.2‖ hz.1
    rw [hz.2,smul_inv_smul₀ hz.1.ne'] at ht
    exact ht.symm
  filter_upwards [he.eventuallyEq_nhds,continuousAt_snd.tendsto.eventually
    (eventually_ne_nhds (nz (c.θ p.2)))] with z he' hn
  exact (P.smooth z hn).congr_of_eventuallyEq he'

include P in
theorem chart (s : Sampler E 1) (c : VelocityChart E V) (p : E × V) :
    ∀ᶠ z : E × E in 𝓝 (p.1,(c.θ p.2).val),
      ContDiffAt ℝ ∞ (fun z : E × E =>
        ‖z.2‖ * (Ray.remainder s u ∘ c.lift) (z.1,c.radial z.2)) z :=
  (P.normalize s).local_chart c p

end SmoothPrimitive
end
end OnePatch.Physical.Geometry.Contour
