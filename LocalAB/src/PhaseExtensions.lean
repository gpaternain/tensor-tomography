import PhasePolynomial
import PhaseDeriv

/-! Build the smooth phases. A cutoff in the reciprocal acts on the scalar
denominator, so it preserves all inactive directions globally. -/
namespace OnePatch.Physical.Geometry
open Concrete Set MeasureTheory Complex
open scoped ComplexConjugate ContDiff
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω : Set X} {f g v r S : Coef X}

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

theorem reciprocal_preserving (hf : ∀ x ∈ Ω, 1/2 ≤ ‖f.val x‖) :
    ∃ v, Reciprocal Ω f v ∧ ∀ t : X, dc t f = 0 → dc t v = 0 := by
  obtain ⟨F,hF,he⟩ := smooth_reciprocal (by norm_num : (0 : ℝ) < 1/2)
  refine ⟨⟨F ∘ f.val,hF.comp (coeff_smooth f)⟩, ?_, ?_⟩
  · intro x hx
    change f.val x * F (f.val x) = 1
    rw [he _ (hf x hx)]
    exact mul_inv_cancel₀ (norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le (hf x hx)))
  · intro t ht
    apply Subtype.ext
    funext x
    have he : fderiv ℝ f.val x t = 0 :=
      congrArg (fun z : Coef X => z.val x) ht
    change fderiv ℝ (F ∘ f.val) x t = 0
    rw [fderiv_comp x (hF.differentiable (by simp) _) (diff_of_smooth (coeff_smooth f) x),
      ContinuousLinearMap.comp_apply,he,map_zero]

theorem dc_re_zero {t : X} (hf : dc t f = 0) : dc t (reCoef f) = 0 := by
  rw [dc_reCoef, hf, reCoef]
  have h : Normal.conjugate (0:Coef X) = 0 := by
    apply Subtype.ext
    funext x
    exact map_zero (conj : ℂ →+* ℂ)
  rw [h,zero_add,smul_zero]

theorem dc_power_zero {t : X} (hf : dc t f = 0) (n : ℕ) : dc t (f^n) = 0 := by
  induction n with
  | zero => rw [pow_zero,dc_one]
  | succ n ih => rw [pow_succ,dc_product,ih,hf,zero_mul,mul_zero,add_zero]

theorem axial_extension (r : Coef X) (hs : sizeOn Ω S (1/2)) :
    ∃ φ : Coef X, (∀ x ∈ Ω, φ.val x = ((r.val x ^ 2 / (1-S.val x)^4).re:ℂ)) ∧
      ∀ t, dc t r = 0 → dc t S = 0 → dc t φ = 0 := by
  obtain ⟨v,hv,hf⟩ := reciprocal_preserving (one_sub_lower hs)
  refine ⟨reCoef (r^2*v^4), ?_, ?_⟩
  · intro x hx
    rw [reCoef_val]
    change ((r.val x ^2 * v.val x ^4).re:ℂ) = _
    rw [hv.value hx,inv_pow,div_eq_mul_inv]
    rfl
  · intro t ht hu
    have h := hf t (by rw [map_sub,dc_one,hu,sub_zero])
    apply dc_re_zero
    rw [dc_product,dc_power_zero ht,dc_power_zero h,zero_mul,mul_zero,add_zero]

variable [MeasurableSpace X] {μ : Measure X} [DecidableEq ι]
  {a : Curvature.Coordinates ι (mult μ Ω)}
  {s : Form X ι} {β : ι → X} {A : Chart μ Ω s β}

def Quiet (s : Form X ι) (β : ι → X) (f : Coef X) : Prop :=
  ∀ i, dc (s.U i) f = 0 ∧ dc (β i) f = 0

theorem Quiet.indep (p : Quiet s β f) (A : Chart μ Ω s β) :
    Independent A.a f := by
  intro i
  rw [A.U,A.V]
  exact ⟨fun x _ => congrArg (fun z : Coef X => z.val x) (p i).1,
    fun x _ => congrArg (fun z : Coef X => z.val x) (p i).2⟩

variable [Fintype ι] {u₀ z₀ : ι → ℝ} {y₀ d₀ q : ℝ} {Y E d : Coef X} {Z : ι → Coef X}

theorem phase_extension (q : ℝ) (hp : SmallCell a d u₀ d₀)
    (ha : Straight a) (ho : IsOpen Ω)
    (hr : Independent a r) (he : Independent a E) (hd : Independent a d) :
    ∃ φ₀, PhaseData a r E d φ₀ u₀ d₀ q := by
  obtain ⟨v,hv⟩ := reciprocal_exists (Ω := Ω) (f := denominator a d u₀ d₀)
    (fun _ hx => hp.lower hx)
  refine ⟨reCoef (r^2*v^4 + (q:ℂ) • penalty a r E), ha, ho, hr, he, hd, hp, ?_⟩
  intro x hx
  rw [reCoef_val]
  change ((r.val x ^2 * v.val x ^4 + (q:ℂ)*(penalty a r E).val x).re:ℂ) = _
  rw [hv.value hx,inv_pow,div_eq_mul_inv]

omit [MeasurableSpace X] [DecidableEq ι] in
theorem coord_dc_zero (u₀ z₀ : ι → ℝ) (y₀ d₀ : ℝ) {t : X}
    (hs : dc t S = 0) (hy : dc t Y = 0) (hz : ∀ i, dc t (Z i) = 0) :
    dc t (cellEnergy S Y Z) = 0 ∧ dc t (cellCentre S Y Z u₀ z₀ y₀ d₀) = 0 := by
  simp only [cellEnergy,cellCentre,pairTerm,sheared,sq,map_add,map_sub,map_sum,map_smul,dc_one,
    dc_product,hs,hy,hz,zero_mul,mul_zero,smul_zero,zero_add,sub_zero,Finset.sum_const_zero,and_self]

omit [MeasurableSpace X] [DecidableEq ι] in
theorem coord_quiet (u₀ z₀ : ι → ℝ) (y₀ d₀ : ℝ)
    (hs : Quiet s β S) (hy : Quiet s β Y) (hz : ∀ i, Quiet s β (Z i)) :
    Quiet s β (cellEnergy S Y Z) ∧ Quiet s β (cellCentre S Y Z u₀ z₀ y₀ d₀) := by
  have h₁ (i) := coord_dc_zero u₀ z₀ y₀ d₀ (hs i).1 (hy i).1 (fun j => (hz j i).1)
  have h₂ (i) := coord_dc_zero u₀ z₀ y₀ d₀ (hs i).2 (hy i).2 (fun j => (hz j i).2)
  exact ⟨fun i => ⟨(h₁ i).1,(h₂ i).1⟩,fun i => ⟨(h₁ i).2,(h₂ i).2⟩⟩

end
end OnePatch.Physical.Geometry
