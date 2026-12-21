import KPrimitive

/-! A primitive on the unit bundle has no distinguished homogeneity.
On an inner product space its smooth radial lift may be given any
nonnegative integral weight. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology OnePatch.Boundary
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : E × Vel E → ℝ}

def SmoothPrimitive.tensor_power (P : SmoothPrimitive u) (k : ℕ) : TensorPrimitive k u where
  U := fun z => ‖z.2‖^k * P.U (z.1,‖z.2‖⁻¹ • z.2)
  smooth := by
    intro z hz
    have hd : ContDiffAt ℝ ∞ (fun x : E × E => ‖x.2‖) z := contDiffAt_snd.norm ℝ hz
    have hn := inv_ne_zero (norm_ne_zero_iff.mpr hz)
    exact (hd.pow k).mul ((P.smooth (z.1,‖z.2‖⁻¹ • z.2) (smul_ne_zero hn hz)).comp z
      (contDiffAt_fst.prodMk ((hd.inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_snd)))
  homogeneous := by
    intro x v r hr
    dsimp only
    rw [norm_smul,v.property,Real.norm_of_nonneg hr.le,mul_one,inv_smul_smul₀ hr.ne',P.unit]

end
end OnePatch.Physical.Geometry.Contour

