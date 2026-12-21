import FullProduct
import Polar


namespace OnePatch.Concrete
open MeasureTheory Curvature Cutoff
noncomputable section
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {Ω Λ : Set X} {s : Form X ι} {h K B δ : ℝ} {χ P : Coef X} {n : ℕ}
    {t x : X} {v : Test μ Λ}


def major (n : ℕ) := 2 * (5:ℝ)^n

theorem major_one (n : ℕ) : 1 ≤ major n :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))

theorem lift_control {a b : ℝ} {u : Test μ Λ}
    (hc : Control (mult μ Λ P) (coord μ Λ t) h u (n+1) a) (hab : a ≤ b) :
    Control (mult μ Λ P) (coord μ Λ t) h u n b :=
  fun i hi => (hc i (hi.trans (Nat.le_succ _))).trans hab

omit [Fintype ι] in
theorem from_family (hb : 0 ≤ B)
    (hv : Control (mult μ Λ P) (coord μ Λ s.T) h v (n+1) B)
    (hy : Control (mult μ Λ P) (coord μ Λ s.T) h (D (coord μ Λ s.Y) h v) (n+1) B)
    (hz : ∀ i, Control (mult μ Λ P) (coord μ Λ s.T) h
      ((δ:ℂ) • D (coord μ Λ (s.Z i)) h v) (n+1) B)
    (hu : ∀ i, ∀ a : ℝ, |a| ≤ 1 →
      Control (mult μ Λ P) (coord μ Λ (s.T + a • s.U i)) h v (n+1) B) :
    Controlled s P v n δ h (major n * B) := by
  have he := le_mul_of_one_le_left hb (major_one n)
  refine ⟨lift_control hv he,lift_control hy he,fun i => lift_control (hz i) he,?_⟩
  intro i j hj
  have hmono : 2 * (5:ℝ)^j ≤ major n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_right hmono hb)
  apply polar_bound j _ _ _ _ hb (commute_D μ Λ s.T (s.U i) h)
  intro a ha
  rw [← directed]
  exact hu i a ha _ (Nat.succ_le_succ hj)

end
end OnePatch.Concrete
