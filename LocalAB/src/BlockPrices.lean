import Prices

namespace OnePatch.Physical
open Concrete MeasureTheory Curvature Model Perturbation
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω : Set X} {s : Form X ι} {w : Test μ Ω} {h δ B A : ℝ}

variable {α γ : Type*} [Fintype α] [Fintype γ]
    {u : α → Mon μ Ω s h} {g : γ → Mon μ Ω s h}

def coeffSum (u : α → Mon μ Ω s h) := ∑ i, (u i).c

theorem coeffSum_pos (u : α → Mon μ Ω s h) : 0 ≤ coeffSum u :=
  Finset.sum_nonneg fun i _ => (u i).pos

theorem mass_eq (u : α → Mon μ Ω s h) (B : ℝ) :
    mass u B = coeffSum u * B := (Finset.sum_mul _ _ _).symm

/-- d i is needed only for a term with a slope derivative. -/
structure Pert (s : Form X ι) (g : γ → Mon μ Ω s h) (d : γ → ℝ) : Prop where
  smooth : ∀ i, SmoothMon s (g i)
  first : ∀ i, light s h (g i).X.op
  pos : ∀ i, 0 ≤ d i
  split : ∀ i, longitudinal s h (g i).X.op ∨ (g i).c ≤ d i

def bill (g : γ → Mon μ Ω s h) (d : γ → ℝ) (δ B : ℝ) :=
  coeffSum g * B^2 + (∑ i, d i) * (B/δ)^2

variable {d : γ → ℝ}
theorem Pert.le (hg : Pert s g d) (δ B : ℝ) : coeffSum g * B^2 ≤ bill g d δ B :=
  le_add_of_nonneg_right (mul_nonneg (Finset.sum_nonneg fun i _ => hg.pos i) (sq_nonneg _))

theorem Pert.pos_bill (hg : Pert s g d) (δ B : ℝ) : 0 ≤ bill g d δ B :=
  (mul_nonneg (coeffSum_pos _) (sq_nonneg _)).trans (hg.le _ _)

omit [Fintype γ] in
theorem Pert.input (hg : Pert s g d) (hw : SampleSet s w h δ B) : Input g w B :=
  ⟨fun i => (hg.smooth i).bound,fun i => samples_le (sample_ord hw (hg.first i))
    ((hg.smooth i).order.trans (by decide)) le_rfl⟩

theorem model_price (hd : 0 < δ) (hd' : δ ≤ 1) (hw : SampleSet s w h δ B)
    (hu : ∀ i, ModelMon s (u i)) (hg : Pert s g d) :
    Price (coord μ Ω s.T) w h (block u) (block g) (34 * coeffSum u * bill g d δ B) := by
  have single (i : α) (j : γ) :
      Price (coord μ Ω s.T) w h (u i).op (g j).op
        (34 * (u i).c * ((g j).c * B^2 + d j * (B/δ)^2)) := by
    have hx := (u i).pos
    have hy := (g j).pos
    have hz := hg.pos j
    rcases hg.split j with hl|hl
    · apply (long_price (hu i) (hg.smooth j) hl hw).mono
      rw [mul_assoc (34 * (u i).c)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    · have hb := le_div_self ((norm_nonneg _).trans hw.base.base) hd hd'
      apply (pair_price (hu i).toSmoothMon (hg.smooth j) (hw.base.base.trans hb)
        (sample_any hw hd hd' (hu i).dir) (sample_any hw hd hd' (hg.smooth j).dir)).mono
      rw [mul_assoc (34 * (u i).c)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans
        (le_add_of_nonneg_left (by positivity))
  refine (Price.sum (fun i => (Price.sum (fun j => (single i j).flip)).flip)).mono ?_
  simp only [bill,coeffSum,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul]
  exact le_rfl

theorem pair_block {b : α → ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (hw : SampleSet s w h δ B)
    (hu : Pert s u b) (hg : Pert s g d) :
    Price (coord μ Ω s.T) w h (block u) (block g) (34 * coeffSum u * bill g d δ B) :=
  model_price (δ := δ) hd hd' hw
    (fun i => ⟨hu.smooth i,Or.inl (hu.first i)⟩) hg

theorem first_price (S : Direction (mult μ Ω) h) (hS : S.op = D (coord μ Ω s.S) h)
    (hs : S.d = dc s.S) (hw : SampleSet s w h δ B) (hg : Pert s g d) :
    Price (coord μ Ω s.T) w h S.op (block g) (bill g d δ B) := by
  have h₀ := (Price.sum (fun i =>
    (price_S S hS hs (hg.smooth i) (hg.first i) hw).flip)).flip
  rw [← Finset.sum_mul] at h₀
  exact h₀.mono (hg.le δ B)

omit [Fintype γ] in
theorem Pert.regular (S : Direction (mult μ Ω) h) (hS : S.op = D (coord μ Ω s.S) h)
    (hs : S.d = dc s.S) (hg : Pert s g d) : Regular S g := by
  refine ⟨?_,fun i => ?_,fun i => ?_⟩
  · rw [hS]; exact commute_D μ Ω s.S s.T h
  · rw [hS]; exact (hg.smooth i).mom s.S
  · rw [hs]; exact bound_mult (hg.smooth i).along

end
end OnePatch.Physical
