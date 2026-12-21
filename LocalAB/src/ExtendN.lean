import TestParts
import CoreNorm

/-! Changing the ambient test domain leaves the normalization unchanged. -/
namespace OnePatch.CoreNorm
open Set MeasureTheory Concrete Boxes Real
noncomputable section

variable {ι : Type*} [Fintype ι]
section Extension
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω Λ : Set X} {δ h : ℝ} {Y : X} {Z : ι → X}

theorem extended_N (e : Ω ⊆ Λ) (w : Test μ Ω) :
    N δ h Y Z w = N δ h Y Z (extend μ e w) := by
  have he (v : X) : ‖momentum h v (extend μ e w)‖ = ‖momentum h v w‖ := by
    change ‖extend μ e (momentum h v w)‖ = _
    exact (extend μ e).norm_map _
  rw [N,N,(extend μ e).norm_map,he]
  congr 2

end Extension

section Comparison
variable {q c L h A δ K : ℝ}

theorem component {m w d b a : ℂ} {H : ℝ} (hm : m = w*d + b*a)
    (hd : ‖w*d‖ ≤ H) (hb : ‖b‖ ≤ H) (ha : ‖a‖ ≤ K) :
    ‖m‖ ≤ (1+K)*H := by
  rw [hm]
  apply (norm_add_le _ _).trans
  rw [norm_mul b, add_mul,one_mul,mul_comm K]
  exact add_le_add hd (mul_le_mul hb ha (norm_nonneg _) ((norm_nonneg _).trans hb))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {μ : Measure (Phase V)} [μ.IsAddHaarMeasure]
  {Λ : Set (Phase V)} {p : Phase V} {k φ : Coef (Phase V)}
  {W₀ : Phase V → ℂ} {v : Test μ Λ} {Y : Phase V} {Z : ι → Phase V}

/-- The same penalized tuple bounds all uncut quantities on the outer
collar. This works at each point, even away from the core. -/
theorem compare_weighted (hA : A = h*L)
    (he : v.val =ᶠ[nhds p] (weight L φ * k : Coef (Phase V)).val)
    (hφ : φ.val p =
      (((W₀ p).re + q*(energy p.1-‖p.2‖^2) + q*c^2*(‖p.2‖/(δ*A))^2 : ℝ) : ℂ))
    (hK : ‖correction δ A Y Z φ p‖ ≤ K) :
    let G := BoxMass.weighted q c L δ A (initial δ h L Y Z k W₀) p
    ‖v.val p‖ ≤ (1+K)*‖G‖ ∧ ‖(momentum h Y v).val p‖ ≤ (1+K)*‖G‖ ∧
      ∀ i, ‖(δ:ℂ)*(momentum h (Z i) v).val p‖ ≤ (1+K)*‖G‖ := by
  intro G
  let w := (weight L φ).val p
  let g : Data ι := w • jets δ h Y Z k p
  let a := correction δ A Y Z φ p
  have hnorm : ‖G‖ = ‖g‖ := by
    have hw : w =
        (exp (-L * ((W₀ p).re + q*(energy p.1-‖p.2‖^2) + q*c^2*(‖p.2‖/(δ*A))^2)) : ℂ) := by
      simp only [w,weight,hφ,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
    simp only [G,BoxMass.weighted,initial,g,hw]
    rw [← Lower.phase,norm_smul,Complex.norm_real,Real.norm_of_nonneg
      (show 0 ≤ BoxMass.penalty q c L δ A p from (exp_pos _).le)]
    rfl
  have hb : ‖v.val p‖ ≤ ‖G‖ := by
    rw [hnorm,he.eq_of_nhds]
    exact WithLp.norm_fst_le _ g
  refine ⟨hb.trans ?_,component (deriv_at hA he Y) ?_ hb ?_,?_⟩
  · have hk := (norm_nonneg _).trans hK
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  · rw [hnorm]
    exact (WithLp.norm_fst_le _ g.snd).trans (WithLp.norm_snd_le _ g)
  · exact (WithLp.norm_fst_le _ a).trans hK
  intro i
  have hi : (δ:ℂ)*(momentum h (Z i) v).val p =
      w * ((δ:ℂ) * D h (Z i) k.val p) + v.val p * (a.snd i) := by
    rw [deriv_at hA he]
    change (δ:ℂ) * (w * D h (Z i) k.val p +
      v.val p * (Complex.I * (A:ℂ) * partialD (Z i) φ.val p)) =
      w * ((δ:ℂ) * D h (Z i) k.val p) +
      v.val p * ((δ:ℂ) * (Complex.I * (A:ℂ) * partialD (Z i) φ.val p))
    ring
  refine component hi ?_ hb ?_
  · rw [hnorm]
    exact (PiLp.norm_apply_le g.snd.snd i).trans
      ((WithLp.norm_snd_le _ g.snd).trans (WithLp.norm_snd_le _ g))
  · exact (PiLp.norm_apply_le a.snd i).trans ((WithLp.norm_snd_le _ a).trans hK)
end Comparison

end
end OnePatch.CoreNorm
