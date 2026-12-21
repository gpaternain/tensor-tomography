import CellEventual
import RecenterDepth

/-! Dyadic scores on the real core. For each fixed level the negative
quadratic in the exponential controls the original exponential type,
uniformly over all admissible centres, including those of small depth. -/
namespace OnePatch.Recenter
open MeasureTheory Real Set Boxes
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

abbrev Index (V : Type*) [NormedAddCommGroup V] (a : ℝ) := Subtype (Admissible (V := V) a)

variable {V : Type*} [NormedAddCommGroup V] {a c C T : ℝ}

theorem index_nonempty (V : Type*) [NormedAddCommGroup V] (ha : 0 < a) :
    Nonempty (Index V a) := by
  refine ⟨⟨(0,0,0,0,4),?_,?_,le_rfl⟩⟩
  · simpa only [depth, norm_zero, sq, zero_mul,sub_zero] using ha
  · simp only [depth, norm_zero, sq, zero_mul,sub_zero]
    linarith

def R (i : Index V a) := i.val.2.2.2.2
def L (j : ℕ) (i : Index V a) := (2:ℝ)⁻¹ ^ j * (R i)^2 / depth a i.val ^4

theorem R_ge (i : Index V a) : 4 ≤ R i := i.property.freq

theorem L_pos (j : ℕ) (i : Index V a) : 0 < L j i := by
  have hd : 0 < depth a i.val := i.property.pos
  have hr : 0 < R i := lt_of_lt_of_le (by norm_num) (R_ge i)
  unfold L
  positivity

theorem L_scale (j : ℕ) (i : Index V a) : L j i = 2 * L (j+1) i := by
  unfold L
  rw [pow_succ]
  ring

theorem exponent_bound (ha : a ≤ 1/100) (T : ℝ) (j : ℕ) (i : Index V a) :
    2*T*R i - L j i/4 ≤ 4*T^2 / ((2:ℝ)⁻¹ ^ j) := by
  let κ := (2:ℝ)⁻¹ ^ j
  have hk : 0 < κ := by unfold κ; positivity
  have hd := i.property.pos
  have h₁ : κ * (R i)^2 ≤ L j i := by
    apply (le_div_iff₀ (pow_pos hd 4)).mpr
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hd.le (small_centre ha i.property).1)
  refine le_trans (sub_le_sub_left (div_le_div_of_nonneg_right h₁ (by norm_num : (0:ℝ) ≤ 4)) _) ?_
  apply (le_div_iff₀ hk).mpr
  nlinarith only [sq_nonneg (κ*R i - 4*T)]

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {μ : Measure (Coord V)}
    {g W : Index V a → Coord V → ℝ}

structure CoreData (μ : Measure (Coord V)) (a c C T : ℝ)
    (g W : Index V a → Coord V → ℝ) : Prop where
  ha : a ≤ 1/100
  hc : 0 < C
  data : ∀ i, ∀ x ∈ Q V (c/100), 0 ≤ g i x
  weight : ∀ i, ∀ x ∈ Q V (c/100), W i x ∈ Icc (1/4:ℝ) 4
  int : ∀ i, IntegrableOn (g i) (Q V (c/100)) μ
  meas : ∀ i, AEStronglyMeasurable (W i) (μ.restrict (Q V (c/100)))
  expType : ∀ i, Real.sqrt (∫ x in Q V (c/100), g i x ∂μ) ≤ C * exp (2*T*R i)

namespace CoreData

/-- The values off the core will not be integrated. -/
def extend (c u : ℝ) (f : Coord V → ℝ) (x : Coord V) : ℝ := by
  classical
  exact if x ∈ Q V (c/100) then f x else u

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem extend_eq (u : ℝ) (f : Coord V → ℝ) {x : Coord V} (hx : x ∈ Q V (c/100)) :
    extend c u f x = f x := by
  simp only [extend, if_pos hx]

theorem extend_ae (c u : ℝ) (f : Coord V → ℝ) :
    extend c u f =ᵐ[μ.restrict (Q V (c/100))] f := by
  filter_upwards [ae_restrict_mem (μ := μ) (s := Q V (c/100)) measurableSet_ball] with x hx
  exact extend_eq u f hx

variable (d : CoreData μ a c C T g W)
include d

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem data_pos (i : Index V a) (x : Coord V) : 0 ≤ extend c 0 (g i) x := by
  by_cases hx : x ∈ Q V (c/100)
  · rw [extend_eq _ _ hx]
    exact d.data i x hx
  · simp only [extend,if_neg hx,le_refl]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem weight_range (i : Index V a) (x : Coord V) :
    extend c 1 (W i) x ∈ Icc (1/4:ℝ) 4 := by
  by_cases hx : x ∈ Q V (c/100)
  · rw [extend_eq _ _ hx]
    exact d.weight i x hx
  · simp only [extend,if_neg hx,mem_Icc]
    norm_num

theorem integrable (i : Index V a) :
    Integrable (extend c 0 (g i)) (μ.restrict (Q V (c/100))) :=
  Integrable.congr (d.int i) (extend_ae _ _ _).symm

theorem weighted_integrable (j : ℕ) (i : Index V a) :
    Integrable (fun x => exp (-2*L j i*extend c 1 (W i) x) * extend c 0 (g i) x)
      (μ.restrict (Q V (c/100))) := by
  have h : AEStronglyMeasurable (extend c 1 (W i)) (μ.restrict (Q V (c/100))) :=
    (d.meas i).congr (extend_ae _ _ _).symm
  apply (d.integrable i).mono'
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id')).comp_aestronglyMeasurable
      h).mul (d.integrable i).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg (d.data_pos i x)]
    apply mul_le_of_le_one_left (d.data_pos i x)
    apply exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (L_pos _ _).le)
      ((by norm_num : (0:ℝ) ≤ 1/4).trans (d.weight_range i x).1)

theorem growth (i : Index V a) :
    Real.sqrt (∫ x in Q V (c/100), extend c 0 (g i) x ∂μ) ≤ C * exp (2*T*R i) := by
  rw [integral_congr_ae (extend_ae _ _ _)]
  exact d.expType i

theorem uniform (j : ℕ) :
    BddAbove (Set.range fun i => Selection.mass (μ.restrict (Q V (c/100)))
      (extend c 0 (g i)) (extend c 1 (W i)) (L j i)) := by
  refine ⟨C * exp (4*T^2 / ((2:ℝ)⁻¹ ^ j)), ?_⟩
  rintro _ ⟨i,rfl⟩
  exact (Selection.contour_mass _ _ _ (L_pos j i).le (d.data_pos i)
    (fun x => (d.weight_range i x).1) (d.integrable i) (d.growth i)).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (exponent_bound d.ha T j i)) d.hc.le)

def boxes : Bridge.Boxes (Coord V) (Index V a) C T where
  μ _ := μ.restrict (Q V (c/100))
  g i := extend c 0 (g i)
  W i := extend c 1 (W i)
  R := R
  L := L
  scale := L_scale
  pos j i := (L_pos j i).le
  data := d.data_pos
  weight := d.weight_range
  int := d.integrable
  wint := d.weighted_integrable
  expType := d.growth
  uniform := d.uniform

theorem score_integrable (j : ℕ) (i : Index V a) :
    IntegrableOn (fun x => exp (-2*L j i*W i x) * g i x) (Q V (c/100)) μ := by
  apply (d.weighted_integrable j i).congr
  filter_upwards [extend_ae (μ := μ) c 0 (g i),extend_ae (μ := μ) c 1 (W i)] with x hg hw
  rw [hg,hw]

theorem data_int (i : Index V a) :
    (∫ x, d.boxes.g i x ∂(d.boxes.μ i)) = ∫ x in Q V (c/100), g i x ∂μ :=
  integral_congr_ae (extend_ae _ _ _)

theorem score_sq (j : ℕ) (i : Index V a) :
    Bridge.score d.boxes j i ^ 2 =
      ∫ x in Q V (c/100), exp (-2*L j i*W i x) * g i x ∂μ := by
  unfold Bridge.score Selection.mass
  rw [Real.sq_sqrt (integral_nonneg fun x => mul_nonneg (exp_pos _).le (d.boxes.data i x))]
  change (∫ x in Q V (c/100), exp (-2*L j i*extend c 1 (W i) x) * extend c 0 (g i) x ∂μ) = _
  apply integral_congr_ae
  filter_upwards [extend_ae (μ := μ) c 0 (g i),extend_ae (μ := μ) c 1 (W i)] with x hg hw
  rw [hg,hw]

end CoreData
end
end OnePatch.Recenter
