import SampleSet

/-! Passing from the output of the cutoff theorem to the normalized field
used in the lower bound. Scaling acts on the field before every derivative. -/
namespace OnePatch.Physical
open Concrete MeasureTheory Transverse Perturbation Model
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω : Set X} {s : Form X ι} {w : Test μ Ω} {h δ B : ℝ}


variable [Fintype ι]

theorem size_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : ℂ) (v : ι → E) :
    size (fun i => a • v i) = ‖a‖ * size v := by
  apply (sq_eq_sq₀ (size_nonneg _) (mul_nonneg (norm_nonneg _) (size_nonneg _))).mp
  rw [size_sq, mul_pow, size_sq, Finset.mul_sum]
  simp only [norm_smul, mul_pow]

theorem size_entry {E : Type*} [NormedAddCommGroup E] (v : ι → E) (i : ι) :
    ‖v i‖ ≤ size v := by
  apply (sq_le_sq₀ (norm_nonneg _) (size_nonneg _)).mp
  rw [size_sq]
  exact Finset.single_le_sum (f := fun j => ‖v j‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

def normalize (s : Form X ι) (δ h : ℝ) (w : Test μ Ω) : Test μ Ω :=
  (CoreNorm.N δ h s.Y s.Z w : ℂ)⁻¹ • w

theorem N_mul (s : Form X ι) (δ h : ℝ) (w : Test μ Ω) (a : ℂ) :
    CoreNorm.N δ h s.Y s.Z (a • w) = ‖a‖ * CoreNorm.N δ h s.Y s.Z w := by
  simp only [CoreNorm.N, CoreNorm.momentum, map_smul, norm_smul, size_mul]
  ring

theorem normalize_norm (hN : 0 < CoreNorm.N δ h s.Y s.Z w) :
    CoreNorm.N δ h s.Y s.Z (normalize s δ h w) = 1 := by
  rw [normalize, N_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN.le,
    inv_mul_cancel₀ hN.ne']

theorem normalize_physical (A : ℝ) (φ : Coef X) (hN : 0 < CoreNorm.N δ h s.Y s.Z w) :
    ‖physical s μ Ω h A φ (normalize s δ h w)‖ =
      ‖physical s μ Ω h A φ w‖ / CoreNorm.N δ h s.Y s.Z w := by
  rw [normalize, map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN.le,
    div_eq_inv_mul]

theorem normalize_cr (β : ι → X) (A : ℝ) (φ : Coef X) (j : ℕ)
    (hN : 0 < CoreNorm.N δ h s.Y s.Z w) :
    crError s β h A φ j (normalize s δ h w) =
      crError s β h A φ j w / CoreNorm.N δ h s.Y s.Z w := by
  simp only [normalize, crError, map_smul, size_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hN.le, div_eq_inv_mul, mul_add]

theorem normalize_full (j : ℕ) (hN : 0 < CoreNorm.N δ h s.Y s.Z w) :
    fullNorm s δ h j (normalize s δ h w) =
      fullNorm s δ h j w / CoreNorm.N δ h s.Y s.Z w := by
  simp only [normalize, fullNorm, map_smul, size_mul, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hN.le, div_eq_inv_mul]
  ring

theorem full_samples (hδ : 0 < δ) (hf : ∀ j ≤ 6, fullNorm s δ h j w ≤ B) :
    SampleSet s w h δ B := by
  have he (j : ℕ) (hj : j ≤ 6) :
      let R := D (coord μ Ω s.T) h ^ j
      let f := fun x => R (D (coord μ Ω x) h w)
      ‖R w‖ ≤ B ∧ ‖f s.Y‖ ≤ B ∧ (∀ i, ‖f (s.U i)‖ ≤ B) ∧ (∀ i, ‖f (s.Z i)‖ ≤ B/δ) := by
    intro R f
    let U := fun i => f (s.U i)
    let Z := fun i => f (s.Z i)
    have hb : ‖R w‖ + ‖f s.Y‖ + δ * size Z + size U ≤ B := hf j hj
    have hz := mul_nonneg hδ.le (size_nonneg Z)
    have hu := size_nonneg U
    have hw := norm_nonneg (R w)
    have hy := norm_nonneg (f s.Y)
    refine ⟨by linarith only [hb, hz, hu, hy], by linarith only [hb, hz, hu, hw], ?_, ?_⟩
    · intro i
      exact (size_entry U i).trans (by linarith only [hb, hz, hw, hy])
    · intro i
      apply (size_entry Z i).trans
      rw [le_div_iff₀ hδ, mul_comm]
      linarith only [hb, hu, hw, hy]
  exact ⟨fun j hj => (he j hj).1, fun j hj => (he j hj).2.1,
    fun i j hj => (he j hj).2.2.1 i, fun i j hj => (he j hj).2.2.2 i⟩

theorem normalize_samples (hδ : 0 < δ) (hN : 0 < CoreNorm.N δ h s.Y s.Z w)
    (hf : ∀ j ≤ 6, fullNorm s δ h j w ≤ B * CoreNorm.N δ h s.Y s.Z w) :
    SampleSet s (normalize s δ h w) h δ B := by
  apply full_samples hδ
  intro j hj
  rw [normalize_full j hN]
  exact (div_le_iff₀ hN).mpr (hf j hj)

end
end OnePatch.Physical
