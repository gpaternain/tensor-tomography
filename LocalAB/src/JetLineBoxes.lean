import AffineLines
import BoxDirections

/-! All translations from the closed full cell or its collar stay in the
analytic patch. The open disc of radius c/4 contains the required closed
disc, and its real diameter stays in the region of agreement. -/
namespace OnePatch.Physical.Geometry.Contour
open Recenter Boxes Topology Laurent Laurent.Circle Concrete Filter Set Metric MeasureTheory Reflected
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V Y X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    [TopologicalSpace X] {D : Set ℂ}
    {T ρ r a c : ℝ} {F : Space V → ℝ × V → ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {L : (ℝ × V) →L[ℝ] Y} {W : Space V × Y → ℂ}
    {U : CSite V → ℝ →ᵇ ℂ}


variable {b τ : ℝ} {u : V} {x : Phase V} {z : ℂ}

theorem jet_translate_real (hc : 0 < c) (hb : b ≤ c)
    (hx : x ∈ closedOmega V c b (33/16))
    (ht : |τ| ≤ 1) (hu : ‖u‖ ≤ 1) {t : ℝ} (h : |t| ≤ c) :
    x + t • (shift τ u,(0 : V)) ∈ closedOmega V c c 7 := by
  obtain ⟨e,h'⟩ := good_displacement (good_pair ht hu) t
  rw [e]
  have h₁ := shift_wide hc (by linarith : (33/16)*c ≤ 3*c) _ (h'.trans h) hx.1
  refine ⟨ball_subset_closedBall (ball_subset_ball (by linarith : 6*c ≤ 7*c) h₁),?_⟩
  change x.2 + 0 ∈ closedBall (0 : V) (7*c)
  rw [add_zero]
  exact closedBall_subset_closedBall (by linarith : 33/16*b ≤ 7*c) hx.2

theorem jet_translate_complex (hc : 0 < c) (hb : b ≤ c)
    (hx : x ∈ closedOmega V c b (33/16))
    (hu : ‖u‖ ≤ 1) (hz : ‖z‖ ≤ c) :
    verticalShift u z x ∈ omega V c c 8 := by
  have h₁ : ‖shift 0 (z.re • u)‖ ≤ c := by
    rw [norm_shift,abs_zero,norm_smul,Real.norm_eq_abs]
    exact max_le ((mul_le_of_le_one_right (abs_nonneg _) hu).trans
      ((Complex.abs_re_le_norm z).trans hz)) hc.le
  have h₂ := shift_wide hc (by linarith : (33/16)*c ≤ 3*c) _ h₁ hx.1
  refine ⟨ball_subset_ball (by linarith : 6*c ≤ 8*c) h₂,?_⟩
  change x.2 + z.im • u ∈ ball (0 : V) (8*c)
  rw [mem_ball,dist_zero_right]
  have hi : ‖x.2‖ ≤ 33/16*b := mem_closedBall_zero_iff.mp hx.2
  have hv : ‖z.im • u‖ ≤ c := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans ((Complex.abs_im_le_norm z).trans hz)
  exact (norm_add_le _ _).trans_lt (by linarith)

def jetFrequency (i : Index V a) (τ : ℝ) (z : ℂ) (x : Phase V) :=
  (R i : ℂ) * ((x.1.2.2.2.2 : ℂ) + z * (τ : ℂ))

omit [NormedSpace ℝ V] in
theorem jetFrequency_regular (i : Index V a) (τ : ℝ) {q : X → Phase V} (hq : Continuous q) :
    Regular D (fun p => jetFrequency i τ p.1 (q p.2)) := by
  have h : Continuous (fun x => ((q x).1.2.2.2.2 : ℂ)) := by fun_prop
  exact Reflected.mul (Reflected.scalar _) (Reflected.add (fixed h) (Reflected.mul param (Reflected.scalar _)))

omit [NormedSpace ℝ V] in
theorem jetFrequency_bound (i : Index V a) (hc : c ≤ 1/200)
    (hx : x ∈ closedOmega V c b (33/16))
    (ht : |τ| ≤ 1) (hz : ‖z‖ ≤ c) :
    ‖jetFrequency i τ z x‖ ≤ (3/2)/(R i)⁻¹ := by
  have hR : 0 < R i := lt_of_lt_of_le (by norm_num) (R_ge i)
  have hd : dist x.1 (centre V) ≤ 33/16*c := hx.1
  simp only [centre,Prod.dist_eq,max_le_iff] at hd
  have h' := hd.2.2.2.2
  rw [Real.dist_eq] at h'
  rw [jetFrequency,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le,div_inv_eq_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ hR.le
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hh := mul_le_of_le_one_right (norm_nonneg z) ht
  rw [abs_le] at h'
  have hi : |x.1.2.2.2.2| ≤ 1+33/16*c := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith

theorem jetFrequency_real (T : ℝ) (U : CSite V → ℝ →ᵇ ℂ)
    (i : Index V a) (τ : ℝ) (u : V) (x : Phase V) (t : ℝ) :
    complexIntegral (T/2) (U (complexPlace i (verticalShift u t x))) (jetFrequency i τ t x) =
      unbuffered T U i (x + t • (shift τ u,(0 : V))) := by
  simp [unbuffered,complexPlace,verticalShift,place,Boxes.shift,spatial,jetFrequency,R]

end
end OnePatch.Physical.Geometry.Contour
