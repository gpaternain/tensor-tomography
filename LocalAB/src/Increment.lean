import FormScale
import RowsFromSamples

namespace OnePatch.Physical
open Concrete MeasureTheory Curvature Model Perturbation
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω : Set X} {s : Form X ι} {w : Test μ Ω} {h δ B A : ℝ}

variable [FiniteDimensional ℝ X] {α σ γ κ : Type*}
  [Fintype α] [Fintype σ] [Fintype γ] [Fintype κ]
  {u : α → Mon μ Ω s h} {v : σ → Mon μ Ω s h}
  {f : γ → Mon μ Ω s h} {g : κ → Mon μ Ω s h}
  {df : γ → ℝ} {dg : κ → ℝ} {K τ η : ℝ}

attribute [local instance] Perturbation.realSpace
set_option maxHeartbeats 1200000

/-- Perturbation estimate for arbitrary admissible test functions. There is
no quasimode, smallness, curvature or normalization premise. -/
theorem form_increment (hd : 0 < δ) (hd' : δ ≤ 1) (hh : 0 < h) (ht : h ≤ 1) (ha : 0 < A)
    (hw : SampleSet s w h δ B)
    (hu : ∀ i, ModelMon s (u i)) (hv : ∀ i, ModelMon s (v i))
    (hf : Pert s f df) (hg : Pert s g dg) (hR : Rates s u v f g df dg A K τ η) :
    let U := D (coord μ Ω s.S) h + block u
    let V := block v
    ‖⟪comm (minus (U + block f) (V + block g)) (plus (U + block f) (V + block g)) w,w⟫_ℂ -
      ⟪comm (minus U V) (plus U V) w,w⟫_ℂ‖ ≤
        2*h*A * (pref K * fee τ η (h/A) B δ) := by
  intro U V
  have h₁ := model_price hd hd' hw hu hg
  have h₂ := model_price hd hd' hw hv hf
  have h₃ := first_price (rowDir μ Ω h s.S) rfl rfl hw hg
  obtain ⟨r,hr,hr'⟩ := h₃.add h₁
  obtain ⟨t,hv',ht'⟩ := h₂.flip
  obtain ⟨l,hl,hl'⟩ := pair_block hd hd' hw hf hg
  apply (difference _ _ _ _ (hr.sound hh.le ht) (hv'.sound hh.le ht)
    (hl.sound hh.le ht)).trans
  rw [mul_assoc (2*h) A,mul_comm A]
  exact mul_le_mul_of_nonneg_left ((add_le_add (add_le_add hr' ht') hl').trans
    ((div_le_iff₀ ha).mp (hR.form hf hg ha B δ)))
    (mul_nonneg (by norm_num) hh.le)

end
end OnePatch.Physical
