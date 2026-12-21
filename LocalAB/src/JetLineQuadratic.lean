import JetLineWeight

/-! For radial translation the phase derivative is expected to be at
most quadratic. Recover the multiplier from three real samples, including
continuity and a bound independent of the sampling radius. -/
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


variable {s : Set (Phase V)} {B : ℝ} {g : Phase V → ℂ} {v : Phase V}

def radialInterpolation (a b d z : ℂ) :=
  a + ((b-d)/2)*z + ((b+d)/2-a)*z^2

theorem radialInterpolation_bound {a b d z : ℂ}
    (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) (hd : ‖d‖ ≤ B) (hz : ‖z‖ ≤ 1) :
    ‖radialInterpolation a b d z‖ ≤ 4*B := by
  unfold radialInterpolation
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_mul,norm_mul,norm_pow]
  apply (add_le_add (add_le_add ha (mul_le_of_le_one_right (norm_nonneg _) hz))
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz))).trans
  have h := norm_sub_le ((b+d)/2) a
  rw [norm_div,Complex.norm_ofNat] at h ⊢
  linarith only [h,norm_sub_le b d,norm_add_le b d,ha,hb,hd]

theorem regularMultiplier_quadratic (hc : 0 < c) (hg : Continuous g)
    (hp : ∀ x : s, ∃ a b d : ℂ, ∀ y : ℝ, |y| < c/4 →
      g (x.val + y • v) = a + b * (y:ℂ) + d * (y:ℂ)^2)
    (hn : ∀ x : s, ∀ y : ℝ, |y| ≤ c/8 → ‖g (x.val + y • v)‖ ≤ B) :
    RegularMultiplier s c (4*B) g v := by
  let t := c/8
  let f := fun (y : ℝ) (x : s) => g (x.val + y • v)
  have hf (y : ℝ) : Continuous (f y) := hg.comp (continuous_subtype_val.add continuous_const)
  let z := fun p : ℂ × ↥s => p.1 / (t:ℂ)
  have ht : 0 < t := by unfold t; positivity
  have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hz : Regular (ball 0 (c/4)) z :=
    Reflected.div param (Reflected.scalar _) (fun _ _ => ht')
  have h₂ : Regular (ball 0 (c/4)) (fun _ : ℂ × ↥s => (2:ℂ)) := Reflected.scalar _
  refine ⟨fun p => radialInterpolation (f 0 p.2) (f t p.2) (f (-t) p.2) (z p),?_,?_,?_⟩
  · have hr (y : ℝ) := fixed (U := ball (0:ℂ) (c/4)) (hf y)
    exact Reflected.add (Reflected.add (hr 0) (Reflected.mul
      (Reflected.div (Reflected.sub (hr t) (hr (-t))) h₂ (fun _ _ => by norm_num)) hz))
      (Reflected.mul (Reflected.sub
        (Reflected.div (Reflected.add (hr t) (hr (-t))) h₂ (fun _ _ => by norm_num)) (hr 0))
        (Reflected.pow hz 2))
  · intro y hy x
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs] at hy
    obtain ⟨a,b,d,h⟩ := hp x
    have ht₁ : |t| < c/4 := by rw [abs_of_pos ht]; unfold t; linarith
    simp only [radialInterpolation,f,z,h 0 (by rw [abs_zero]; positivity),h t ht₁,
      h (-t) (by rwa [abs_neg]),h y hy,Complex.ofReal_zero,Complex.ofReal_neg]
    field_simp
    ring
  intro w hw x
  apply radialInterpolation_bound (hn x 0 (by rw [abs_zero]; positivity))
    (hn x t (abs_of_pos ht).le) (hn x (-t) (by rw [abs_neg,abs_of_pos ht]))
  change ‖w / (t:ℂ)‖ ≤ 1
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg ht.le,div_le_iff₀ ht,one_mul]
  exact mem_closedBall_zero_iff.mp hw

end
end OnePatch.Physical.Geometry.Contour
