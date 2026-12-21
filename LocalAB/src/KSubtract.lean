import KTransport
import ConeCover

/-! Tensor subtraction preserves regularity of germs. It also preserves
smoothness after homogeneous extension off the sphere, even if the
inverse of the velocity chart is only known to be continuous. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology OnePatch.Boundary OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

namespace VelocityChart
variable (c : VelocityChart E V) {a : E → E [×k]→L[ℝ] ℝ} {u : E × V → ℝ} {p : E × V}

theorem tensor_difference_regular (ha : ContDiff ℝ ∞ a) :
    Regular (c.tensorFields k) (u - c.tensorTrace a) p ↔ Regular (c.tensorFields k) u p := by
  constructor
  · rintro ⟨_,⟨b,hb,rfl⟩,he⟩
    refine ⟨c.tensorTrace (b+a),⟨b+a,hb.add ha,rfl⟩,?_⟩
    filter_upwards [he] with z hz
    exact sub_eq_iff_eq_add.mp hz
  · rintro ⟨_,⟨b,hb,rfl⟩,he⟩
    refine ⟨c.tensorTrace (b-a),⟨b-a,hb.sub ha,rfl⟩,?_⟩
    filter_upwards [he] with z hz
    exact congrArg (· - c.tensorTrace a z) hz

/-- A smooth field paired with the tautological vector in every slot. -/
theorem tensor_diagonal_smooth (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun z : E × E => diag (a z.1) z.2) := by
  let D : E [×k]→L[ℝ] ((E [×k]→L[ℝ] ℝ) →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ (E [×k]→L[ℝ] ℝ)).flipMultilinear
  let ι : E × E → Fin k → E := fun z _ => z.2
  have hi : ContDiff ℝ ∞ ι := contDiff_pi.mpr fun _ => contDiff_snd
  have hd : ContDiff ℝ ∞ D := ContinuousMultilinearMap.contDiff
    (𝕜 := ℝ) (ι := Fin k) (E := fun _ => E) (F := ((E [×k]→L[ℝ] ℝ) →L[ℝ] ℝ)) (n := ∞) D
  exact (hd.comp hi).clm_apply (ha.comp contDiff_fst)

/-- Off the zero section the factors from radial normalization cancel
exactly in degree k. -/
theorem tensor_difference_smooth (ha : ContDiff ℝ ∞ a)
    (hw : ∀ᶠ z : E × E in 𝓝 (p.1,(c.θ p.2).val),
      ContDiffAt ℝ ∞ (fun z : E × E => ‖z.2‖^k * u (z.1,c.radial z.2)) z) :
    ∀ᶠ z : E × E in 𝓝 (p.1,(c.θ p.2).val),
      ContDiffAt ℝ ∞ (fun z : E × E =>
        ‖z.2‖^k * (u - c.tensorTrace a) (z.1,c.radial z.2)) z := by
  have he : ∀ᶠ z : E × E in 𝓝 (p.1,(c.θ p.2).val),
      ‖z.2‖^k * (u - c.tensorTrace a) (z.1,c.radial z.2) =
        ‖z.2‖^k * u (z.1,c.radial z.2) - diag (a z.1) z.2 := by
    filter_upwards [(continuousAt_snd (p := (p.1,(c.θ p.2).val))).tendsto.eventually
      (c.radial_image p.2)] with z hz
    change ‖z.2‖^k * (u (z.1,c.radial z.2) - diag (a z.1) (c.θ (c.radial z.2)).val) = _
    rw [mul_sub,hz.2,diag_smul,smul_eq_mul,inv_pow,← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero k hz.1.ne'),one_mul]
  filter_upwards [hw,eventually_eventually_nhds.mpr he] with z hz he'
  exact (hz.sub (tensor_diagonal_smooth ha).contDiffAt).congr_of_eventuallyEq he'

end VelocityChart
end
end OnePatch.Physical.Geometry.Contour

