import RCellActions

/-! Every nonradial derivative appearing in the spray is a horizontal
derivative on the space of boundary traces. This includes S with its
centre-dependent drift as well as the real slope variables. -/
namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] {a₀ c q T δ d B A M σ₀ K C₁ K₁ K₂ rank h L : ℝ}
    {E : ι → V}

open Laurent.Circle

variable {U : CSite V → ℝ →ᵇ ℂ} {v : Phase V}

def siteAxis (i : Index V a₀) (v : Phase V) : CSite V :=
  let d := depth a₀ i.val
  ((d*v.1.1,d*v.1.2.1,d • (v.1.1 • i.val.2.2.2.1 + d • v.1.2.2.1)),
    d • v.1.2.2.2.1,d • v.2)

theorem siteAxis_place (i : Index V a₀) (x v : Phase V) (t : ℝ) :
    complexPlace i (x + t • v) = complexPlace i x + t • siteAxis i v := by
  simp only [complexPlace,spatial,place,siteAxis,Prod.smul_mk,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.mk_add_mk]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
  · dsimp; ring
  · dsimp; ring
  · dsimp; module
  · dsimp; module
  · dsimp; module

theorem cell_horizontal_derivative (ht : 0 < T) (hu : ContDiff ℝ ∞ U)
    (i : Index V a₀) (x : Phase V) (hv : v.1.2.2.2.2 = 0) :
    partialD v (unbuffered T U i) x =
      integral (T/2) (fderiv ℝ U (complexPlace i x) (siteAxis i v)) (cellFreq i x) := by
  let q := complexPlace i x
  let f : CSite V → ℂ := fun p => integral (T/2) (U p) (cellFreq i x)
  have eq : (fun t : ℝ => unbuffered T U i (x + t • v)) =
      fun t => f (q + t • siteAxis i v) := by
    funext t
    unfold unbuffered
    rw [siteAxis_place]
    have hη : (place a₀ i.val (x + t • v).1).2.2.2.2 = cellFreq i x := by
      simp [cellFreq,place,hv]
    rw [hη]
    rfl
  have h : lineDeriv ℝ (unbuffered T U i) x v =
      lineDeriv ℝ f q (siteAxis i v) := by unfold lineDeriv; rw [eq]
  have hf : DifferentiableAt ℝ f q :=
    differentiable_transform (half_pos ht) _ (hu.differentiable (by simp) q)
  rw [((unbuffered_smooth ht hu i).differentiable (by simp) x).lineDeriv_eq_fderiv,
    hf.lineDeriv_eq_fderiv] at h
  rw [partialD,h]
  exact dx_transform (half_pos ht) _ (hu.differentiable (by simp) q) _

theorem cell_horizontal_moment (ht : 0 < T) (hu : ContDiff ℝ ∞ U)
    (i : Index V a₀) (x : Phase V) (hv : v.1.2.2.2.2 = 0) (m : ℕ) :
    (cellD (R i)⁻¹ (radial V))^[m] (cellD (R i)⁻¹ v (unbuffered T U i)) x =
      (-Complex.I * ((R i)⁻¹:ℝ)) * powerIntegral ht i x m
        (fderiv ℝ U (complexPlace i x) (siteAxis i v)) := by
  unfold powerIntegral
  rw [← mul_assoc,mul_comm (-Complex.I * _)]
  apply cell_radial_power (half_pos ht) (cellD_smooth (unbuffered_smooth ht hu i) v)
  intro t
  rw [cellD,cell_horizontal_derivative ht hu i _ hv,cellPlace_line]

end
end OnePatch.Physical.Geometry.Contour
