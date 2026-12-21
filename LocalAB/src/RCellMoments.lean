import RCellOperator
import JetLineReal
import CircleOperator

/-! A radial derivative in scaled variables corresponds to multiplication
by minus the physical contour parameter. The factor R is cancelled exactly. -/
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

variable {f : Phase V → ℂ} {i : Index V a₀} {x : Phase V} {W : ℝ →ᵇ ℂ} {z : ℂ}

def cellFreq (i : Index V a₀) (x : Phase V) := (place a₀ i.val x.1).2.2.2.2

theorem cellFreq_line (i : Index V a₀) (x : Phase V) (t : ℝ) :
    cellFreq i (x + t • radial V) = cellFreq i x + R i * t := by
  simp [cellFreq,place,radial,Boxes.shift,R,mul_add]

theorem cellPlace_line (i : Index V a₀) (x : Phase V) (t : ℝ) :
    complexPlace i (x + t • radial V) = complexPlace i x := by
  simp [complexPlace,spatial,place,radial,Boxes.shift]

theorem cellD_smooth (hf : ContDiff ℝ ∞ f) (v : Phase V) :
    ContDiff ℝ ∞ (cellD h v f) := contDiff_const.mul (partial_smooth hf v)

theorem cell_radial_one (ht : 0 < T) (hf : ContDiff ℝ ∞ f)
    (he : ∀ t : ℝ, f (x + t • radial V) = z * integral T W (cellFreq i (x + t • radial V))) :
    cellD (R i)⁻¹ (radial V) f x = (-1:ℂ) * z * integral T (multiply ht W) (cellFreq i x) := by
  have he' : (fun t : ℝ => f (x + t • radial V)) =
      fun t : ℝ => z * integral T W (cellFreq i x + R i * t) := by
    funext t
    rw [he,cellFreq_line]
  have hd : HasDerivAt (fun t : ℝ => cellFreq i x + R i * t) (R i) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (R i)).const_add (cellFreq i x))
  have hder := ((first_moment ht W _).scomp (0:ℝ) hd).const_mul z
  simp only [Function.comp_apply] at hder
  have hR : 0 < R i := by linarith [R_ge i]
  have hn : (R i:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [cellD,partialD,← (hf.differentiable (by simp) x).lineDeriv_eq_fderiv,lineDeriv,he',
    hder.deriv]
  simp only [mul_zero,add_zero,Complex.real_smul,smul_eq_mul,Complex.ofReal_inv]
  field_simp
  ring_nf
  simp [Complex.I_sq]

theorem cell_radial_power (ht : 0 < T) (hf : ContDiff ℝ ∞ f)
    (he : ∀ t : ℝ, f (x + t • radial V) = z * integral T W (cellFreq i (x + t • radial V)))
    (m : ℕ) :
    (cellD (R i)⁻¹ (radial V))^[m] f x =
      ((-1:ℂ)^m * z) * integral T ((multiply ht)^[m] W) (cellFreq i x) := by
  induction m generalizing f z W with
  | zero => simpa using he 0
  | succ m ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply (multiply ht),pow_succ,mul_assoc
      ((-1:ℂ)^m) (-1) z]
    apply ih (cellD_smooth hf (radial V))
    intro t
    apply cell_radial_one ht hf
    intro s
    simpa only [add_smul,add_assoc] using he (t+s)


end
end OnePatch.Physical.Geometry.Contour
