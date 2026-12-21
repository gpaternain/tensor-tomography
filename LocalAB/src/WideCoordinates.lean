import UpperPhase

/-! Euclidean coordinate estimates on nested physical boxes. In the
larger box we choose a width compatible with the three-box mass bound
and keep two units of slack in the unscaled transverse variable. -/
namespace OnePatch.Physical.Geometry
open Concrete MeasureTheory Curvature Complex Boxes Set Metric
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [Fintype ι] [DecidableEq ι]
  {μ : Measure (Phase V)} {Λ : Set (Phase V)} {s : Form (Phase V) ι}
  {β : ι → Phase V} {a : Chart μ Λ s β}
  {S Y : Coef (Phase V)} {Z : ι → Coef (Phase V)}
  {c δ A t : ℝ} {e : V → ι → ℝ}

omit [NormedSpace ℝ V] [MeasurableSpace V] in
theorem omega_in_three (hc : 0 ≤ c) (hd : 0 ≤ δ) (ha : 0 ≤ A)
    (ht : t ≤ 3) : omega V c (δ*A) t ⊆ omega V c (δ*A) 3 :=
  Set.prod_mono (ball_subset_ball (mul_le_mul_of_nonneg_right ht hc))
    (ball_subset_ball (mul_le_mul_of_nonneg_right ht (mul_nonneg hd ha)))

theorem omega_open (V : Type*) [NormedAddCommGroup V] (c b t : ℝ) : IsOpen (omega V c b t) :=
  isOpen_ball.prod isOpen_ball

namespace BoxCoordinates
variable (r : BoxCoordinates a S Y Z e)
    {x : Phase V} (hx : x ∈ Λ) (ht : x ∈ omega V c (δ*A) t)
include r

theorem component (w : V) (i : ι) : ‖e w i‖ ≤ ‖w‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Real.norm_eq_abs,sq_abs,← r.norm]
  exact Finset.single_le_sum (f := fun j => (e w j)^2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)

include hx

theorem beta_energy : ∑ i, ‖(a.a.β i).val x‖^2 = ‖x.2‖^2 := by
  rw [← r.norm]
  apply Finset.sum_congr rfl
  intro i _
  rw [r.bb i x hx,norm_real,Real.norm_eq_abs,sq_abs]

include ht

theorem scalar : ‖S.val x‖ ≤ t*c := by
  rw [r.ss x hx,norm_real,Real.norm_eq_abs]
  exact ((mem_Q _ _).mp ht.1).1.le

theorem radius : ‖s.r.val x - 1‖ ≤ t*c := by
  rw [r.rr x hx,← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs]
  exact ((mem_Q _ _).mp ht.1).2.2.2.2.le

theorem imag (i : ι) : ‖(a.a.β i).val x‖ ≤ t*(δ*A) := by
  rw [r.bb i x hx,norm_real]
  exact (r.component _ _).trans (mem_ball_zero_iff.mp ht.2).le

theorem real (i : ι) : ‖(a.a.u i).val x‖ ≤ t*c := by
  rw [r.uu i x hx,norm_real]
  exact (r.component _ _).trans ((mem_Q _ _).mp ht.1).2.2.2.1.le

theorem slope (i : ι) : ‖(complexSlope a.a i).val x‖ ≤ t*c + t*(δ*A) := by
  change ‖(a.a.u i).val x + I * (a.a.β i).val x‖ ≤ _
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_I,one_mul]
  exact add_le_add (r.real hx ht i) (r.imag hx ht i)

theorem beta_size : ∑ i, ‖(a.a.β i).val x‖^2 ≤ (t*δ*A)^2 := by
  rw [r.beta_energy hx,mul_assoc]
  exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp ht.2).le _

end BoxCoordinates

end
end OnePatch.Physical.Geometry
