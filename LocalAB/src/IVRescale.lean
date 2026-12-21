import IAFlow
import SGMean

/-! The smooth extension of the rescaled exponential map at zero time. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400


open Glancing

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {g : Frame E} {ρ : E → ℝ}
    {φ : ℝ × (E × E) → E × E}

/-- The endpoint displacement divided by time. The division is carried
out before normalizing the initial velocity. -/
def rescaledExp (φ : ℝ × (E × E) → E × E) (t : ℝ) (x y : E) : E :=
  ‖y‖ • mean (normal (fun z => (φ z).1)) (t * ‖y‖,x,‖y‖⁻¹ • y)

theorem rescaledExp_smooth (h : UnitEvolution g φ ρ) (z : ℝ × (E × E)) (hz : z.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun a : ℝ × (E × E) => rescaledExp φ a.1 a.2.1 a.2.2) z := by
  have hy : ContDiffAt ℝ ∞ (fun a : ℝ × (E × E) => a.2.2) z := contDiffAt_snd.snd
  have hn := hy.norm ℝ hz
  exact hn.smul ((mean_smooth (normal_smooth h.smooth.fst)).contDiffAt.comp z
    ((contDiffAt_fst.mul hn).prodMk (contDiffAt_snd.fst.prodMk
      ((hn.inv (norm_ne_zero_iff.mpr hz)).smul hy))))

omit [FiniteDimensional ℝ E] in
private theorem directional_normal {B : ℝ × (E × E) → E} (hb : ContDiff ℝ ∞ B)
    (t : ℝ) (z : E × E) :
    HasDerivAt (fun r => B (r,z)) (normal B (t,z)) t :=
  ((hb.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))

theorem rescaledExp_zero (h : UnitEvolution g φ ρ) (x : E) (hx : ρ x < 0) (y : E) :
    rescaledExp φ 0 x y = g.σ x y := by
  by_cases hy : y = 0
  · simp [rescaledExp,hy]
  let u := ‖y‖⁻¹ • y
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖y‖⁻¹ • y from rfl,norm_smul,Real.norm_of_nonneg
      (inv_nonneg.mpr (norm_nonneg y)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have hd := (h.ode 0 (x,u) (by rw [h.init]; exact hx) hu).fst
  rw [h.init] at hd
  have hn : normal (fun z => (φ z).1) (0,x,u) = g.σ x u := by
    exact (directional_normal h.smooth.fst 0 (x,u)).unique hd
  have hm : mean (normal (fun z => (φ z).1)) (0,x,u) = g.σ x u := by
    simp [mean,hn]
  unfold rescaledExp
  rw [zero_mul,hm,← map_smul,show ‖y‖ • u = y from smul_inv_smul₀ (norm_ne_zero_iff.mpr hy) y]

theorem rescaledExp_pos (h : UnitEvolution g φ ρ) {t : ℝ} (ht : 0 < t) (x y : E) :
    rescaledExp φ t x y = t⁻¹ • (expFlow φ x (t • y) - x) := by
  rw [← smul_right_inj ht.ne',smul_inv_smul₀ ht.ne']
  unfold rescaledExp expFlow
  have hv : ‖t • y‖⁻¹ • (t • y) = ‖y‖⁻¹ • y := by
    rw [norm_smul,Real.norm_of_nonneg ht.le,mul_inv_rev,← smul_smul,inv_smul_smul₀ ht.ne']
  rw [hv,norm_smul,Real.norm_of_nonneg ht.le,smul_smul,normal_mean h.smooth.fst,h.init]


end
end OnePatch.Physical.Geometry.Contour

