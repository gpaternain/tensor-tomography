import SprayAction

/-! Only pointwise coefficient and profile bounds enter the estimates
on multipliers here. The statements use the ordinary (unscaled)
Fréchet derivatives of the concrete coefficient functions. -/
namespace OnePatch.Concrete
open Set MeasureTheory Curvature Cutoff Complex
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω Λ : Set X} {K C C₀ h L A : ℝ} {Q χ φ : Coef X} {s : Form X ι}

theorem mult_estimate {a : Coef X} (ha : ∀ x ∈ Λ, ‖a.val x‖ ≤ C) (b : Coef X) :
    Mult (M := mult μ Λ) (mult μ Λ b) a C := by
  intro v
  rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
  exact bound_mult ha _

theorem relative_estimate {a : Coef X} (ha : ∀ x ∈ Λ, ‖a.val x‖ ≤ K * ‖Q.val x‖)
    (v : Test μ Λ) : ‖mult μ Λ a v‖ ≤ K * ‖mult μ Λ Q v‖ := by
  apply bound_compare
  intro x hx
  change ‖a.val x * v.val x‖ ≤ K * ‖Q.val x * v.val x‖
  rw [norm_mul,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha x hx) (norm_nonneg _)

def sizeOn (Λ : Set X) (a : Coef X) (C : ℝ) : Prop := ∀ x ∈ Λ, ‖a.val x‖ ≤ C

structure Bounded (s : Form X ι) (Λ : Set X) (C₀ : ℝ) : Prop where
  pos : 0 ≤ C₀
  radial : sizeOn Λ s.r 2
  slope : ∀ i, sizeOn Λ (s.b i) C₀
  q : ∀ i, sizeOn Λ (s.q i) C₀
  g : ∀ i, sizeOn Λ (s.g i) C₀
  c : ∀ i, sizeOn Λ (s.c i) C₀

theorem coeffs (hb : Bounded s Λ C₀) (a : Coef X) :
    (spray s μ Λ).Coeff (mult μ Λ a) C₀ :=
  ⟨hb.pos, mult_estimate hb.radial a, fun i => mult_estimate (hb.slope i) a,
    fun i => mult_estimate (hb.q i) a, fun i => mult_estimate (hb.g i) a,
    fun i => mult_estimate (hb.c i) a⟩

def realCut (Λ : Set X) (t v : X) (Q χ : Coef X) (K : ℝ) :=
  ∀ i ≤ 3, ∀ x ∈ Λ, ‖((dc t ^ i) (dc v χ)).val x‖ ≤ K * ‖Q.val x‖

theorem cutoff {t v : X} (hc : realCut Λ t v Q χ K) :
    Cut (mult μ Λ Q) (coord μ Λ t) (coord μ Λ v) χ K :=
  fun i hi => relative_estimate (hc i hi)

structure Profile (s : Form X ι) (Λ : Set X) (Q χ : Coef X) (K : ℝ) : Prop where
  pos : 0 ≤ K
  S : realCut Λ s.T s.S Q χ K
  Y : realCut Λ s.T s.Y Q χ K
  T : realCut Λ s.T s.T Q χ K
  Z : ∀ i, realCut Λ s.T (s.Z i) Q χ K
  U : ∀ i, realCut Λ s.T (s.U i) Q χ K

theorem supports (hp : Profile s Λ Q χ K) :
    (spray s μ Λ).Supports (mult μ Λ Q) χ K :=
  ⟨hp.pos,cutoff hp.S,fun i => cutoff (hp.Z i),cutoff hp.T,cutoff hp.Y,
    fun i => cutoff (hp.U i)⟩

def weightDeriv (Λ : Set X) (t v : X) (φ : Coef X) (A C : ℝ) :=
  ∀ i ≤ 3, ∀ x ∈ Λ, |A| * ‖((dc t ^ i) (dc v φ)).val x‖ ≤ C

theorem exp_shift {v t : X} (ha : A = h*L) (hc : 0 ≤ C) (hp : weightDeriv Λ t v φ A C) :
    Shift (mult μ Λ Q) (mult μ Λ (weight L φ)) (coord μ Λ t) (coord μ Λ v) h C := by
  have hh : (h:ℂ)*(L:ℂ) = A := by rw [ha,ofReal_mul]
  refine shift_exp (X := coord μ Λ v) (a := dc v φ) (dc_weight L φ v) hh hc ?_
  intro i hi
  apply mult_estimate _ Q
  intro x hx
  change ‖((dc t ^ i) ((-I*(A:ℂ)) • (dc v φ))).val x‖ ≤ C
  rw [map_smul]
  change ‖(-I*(A:ℂ)) • ((dc t ^ i) (dc v φ)).val x‖ ≤ C
  rw [norm_smul,norm_mul,norm_neg,norm_I,one_mul,norm_real,Real.norm_eq_abs]
  exact hp i hi x hx

structure WeightBounds (s : Form X ι) (Λ : Set X) (φ : Coef X) (A C : ℝ) : Prop where
  pos : 0 ≤ C
  T : weightDeriv Λ s.T s.T φ A C
  Y : weightDeriv Λ s.T s.Y φ A C
  U : ∀ i, weightDeriv Λ s.T (s.U i) φ A C

theorem physical_weight (ha : A = h*L) (hb : WeightBounds s Λ φ A C) :
    (spray s μ Λ).Weight (mult μ Λ Q) (mult μ Λ (weight L φ)) h C := by
  refine ⟨?_, exp_shift ha hb.pos hb.T, exp_shift ha hb.pos hb.Y,
    fun i => exp_shift ha hb.pos (hb.U i)⟩
  intro a
  show mult μ Λ _ * mult μ Λ a = mult μ Λ a * mult μ Λ _
  rw [← map_mul, ← map_mul,mul_comm]

def localized (φ χ : Coef X) (hχ : tsupport χ.val ⊆ Ω)
    (L : ℝ) (k : Test μ Λ) : Test μ Ω :=
  ⟨(weight L φ).val * (χ.val * k.val),
   (coeff_smooth _).mul ((coeff_smooth χ).mul (regular k)),
   (compact k).mul_left.mul_left,
   tsupport_mul_subset_right.trans (tsupport_mul_subset_left.trans hχ)⟩

theorem extend_local (e : Ω ⊆ Λ) (hχ : tsupport χ.val ⊆ Ω) (k : Test μ Λ) :
    extend μ e (localized φ χ hχ L k) = mult μ Λ (weight L φ) (mult μ Λ χ k) := rfl

theorem norm_residual [Fintype ι] (e : Ω ⊆ Λ) (hχ : tsupport χ.val ⊆ Ω)
    (ha : A = h*L) (k : Test μ Λ) :
    ‖physical s μ Ω h A φ (localized φ χ hχ L k)‖ =
      ‖mult μ Λ (weight L φ) ((spray s μ Λ).operator h (mult μ Λ χ k))‖ := by
  rw [← (extend μ e).norm_map,physical_action s μ e ha φ _ _ (extend_local e hχ k)]

end
end OnePatch.Concrete
