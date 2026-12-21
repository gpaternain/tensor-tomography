import FromSpray

/-! The anisotropic base and real slope dilation. The frequency coordinate
is separate. The determinant is a fixed factor in the shell comparison. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Metric MeasureTheory
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

abbrev Site (V : Type*) := (ℝ × ℝ × V) × V

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def dilate (a : ℝ) (x : Site V) : Site V :=
  ((a*x.1.1, a*x.1.2.1, a • (a • x.1.2.2)), a • x.2)

def dilation {a : ℝ} (ha : 0 < a) : Site V ≃ₗ[ℝ] Site V where
  toFun := dilate a
  map_add' x y := by
    simp only [dilate,Prod.fst_add,Prod.snd_add,mul_add,smul_add,Prod.mk_add_mk]
  map_smul' t x := by
    simp only [dilate,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply,Prod.smul_mk]
    rw [mul_left_comm a t,mul_left_comm a t,smul_comm a t,smul_comm a t,smul_comm a t]
  invFun := dilate a⁻¹
  left_inv x := by simp only [dilate,inv_mul_cancel_left₀ ha.ne',inv_smul_smul₀ ha.ne']
  right_inv x := by simp only [dilate,mul_inv_cancel_left₀ ha.ne',smul_inv_smul₀ ha.ne']

theorem dilate_zero (a : ℝ) : dilate a (0 : Site V) = 0 := by
  simp [dilate]

theorem continuous_dilate (a : ℝ) : Continuous (dilate a : Site V → Site V) := by
  unfold dilate
  fun_prop

private theorem change_variables {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (m : Measure X) [m.IsAddHaarMeasure] (L : X ≃ₗ[ℝ] X) (s : Set X) (f : X → ℝ) :
    (∫ x in L '' s, f x ∂m) =
      |LinearMap.det (L : X →ₗ[ℝ] X)| * ∫ y in s, f (L y) ∂m := by
  let e := L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he : m.map e.symm = ENNReal.ofReal |LinearMap.det (L : X →ₗ[ℝ] X)| • m := by
    ext u hu
    rw [Measure.map_apply e.symm.measurable hu, Measure.smul_apply]
    exact m.addHaar_preimage_linearEquiv L.symm u
  have h := setIntegral_map_equiv (μ := m) e.symm (fun y => f (e y)) s
  simp only [e.apply_symm_apply, e.preimage_symm, he, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul] at h
  exact h.symm

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (m : Measure (Site V)) [m.IsAddHaarMeasure] {a c : ℝ}

theorem base_scale (ha : 0 < a) (_hc : 0 < c) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ f : Site V → ℝ, Continuous f →
      (∫ x in dilate a '' ball (0 : Site V) c, f x ∂m) =
        D * ∫ x in ball (0 : Site V) c, f (dilate a x) ∂m := by
  -- The change of variables is valid for arbitrary sets, even the empty ball.
  let L : Site V ≃ₗ[ℝ] Site V := dilation ha
  exact ⟨|LinearMap.det (L : Site V →ₗ[ℝ] Site V)|, abs_nonneg _,
    fun f _ => change_variables m L _ f⟩

theorem base_patch (ha : 0 < a) (hc : 0 < c) :
    m (dilate a '' ball (0 : Site V) c) < ⊤ ∧
    IsOpen (dilate a '' ball (0 : Site V) c) ∧
    (0 : Site V) ∈ dilate a '' ball (0 : Site V) c := by
  haveI : ProperSpace (Site V) := FiniteDimensional.proper ℝ _
  let L : Site V ≃L[ℝ] Site V := (dilation ha).toContinuousLinearEquiv
  refine ⟨?_, L.isOpenMap _ isOpen_ball, ⟨0,mem_ball_self hc,dilate_zero a⟩⟩
  change m (L '' ball 0 c) < ⊤
  rw [m.addHaar_image_continuousLinearEquiv]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

end
end OnePatch.Physical.Geometry.Contour
