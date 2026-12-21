import ProductJets


namespace OnePatch.Concrete
open MeasureTheory Curvature Cutoff
noncomputable section
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {Ω Λ : Set X} {s : Form X ι} {h K B δ : ℝ} {χ P : Coef X} {n : ℕ}
    {t x : X} {v : Test μ Λ}

theorem size_scaled {E : Type*} [NormedAddCommGroup E] {u : ι → E}
    (hd : 0 < δ) (hb : 0 ≤ B) (hu : ∀ i, δ * ‖u i‖ ≤ B) :
    δ * Transverse.size u ≤ Real.sqrt (Fintype.card ι) * B := by
  have hp := CR.family (show 0 ≤ B/δ by positivity)
    (v := u) (fun i => (le_div_iff₀ hd).mpr (by rw [mul_comm]; exact hu i))
  exact (mul_le_mul_of_nonneg_left hp hd.le).trans_eq (by field_simp)

def prodCost (ι : Type*) [Fintype ι] (n : ℕ) (K : ℝ) :=
  (3 + 4 * Real.sqrt (Fintype.card ι)) * 2^n * K

structure Controlled (s : Form X ι) (P : Coef X) (v : Test μ Λ) (n : ℕ) (δ h B : ℝ) : Prop where
  base : Control (mult μ Λ P) (coord μ Λ s.T) h v n B
  Y : Control (mult μ Λ P) (coord μ Λ s.T) h (D (coord μ Λ s.Y) h v) n B
  Z : ∀ i, Control (mult μ Λ P) (coord μ Λ s.T) h ((δ:ℂ) • D (coord μ Λ (s.Z i)) h v) n B
  U : ∀ i, Control (mult μ Λ P) (coord μ Λ s.T) h (D (coord μ Λ (s.U i)) h v) n B

set_option maxHeartbeats 800000 in
theorem full_product (hh : 0 < h) (ht : h ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hb : 0 ≤ B) (hp : FullProfile s Λ P χ n K) (hv : Controlled s P v n δ h B) :
    fullNorm s δ h n (mult μ Λ χ v) ≤ prodCost ι n K * B := by
  have hk := hp.pos
  let b := 2^n * (K*B)
  have hb' : 0 ≤ 2*b := by unfold b; positivity
  let w := mult μ Λ χ v
  let R := D (coord μ Λ s.T) h ^ n
  let f := fun x => R (D (coord μ Λ x) h w)
  have h₀ := jet_product hh.le ht hk hp.base hv.base
  have h₁ (x : X) (hd : dominates Λ s.T P (dc x χ) n K)
      (hx : Control (mult μ Λ P) (coord μ Λ s.T) h (D (coord μ Λ x) h v) n B) :
      ‖f x‖ ≤ 2*b := by
    have aux := jet_derivative hh.le ht hk hp.base hd hv.base (δ := 1)
      (by simpa only [Complex.ofReal_one,one_smul] using hx) zero_le_one le_rfl
    exact (one_mul _).symm.trans_le aux
  have h₂ := size_scaled (u := fun i => f (s.Z i)) hδ hb'
    (fun i => jet_derivative hh.le ht hk hp.base (hp.Z i) hv.base (hv.Z i) hδ.le hδ')
  have h₃ := CR.family (v := fun i => f (s.U i)) hb' (fun i => h₁ _ (hp.U i) (hv.U i))
  exact (add_le_add (add_le_add (add_le_add h₀ (h₁ _ hp.Y hv.Y)) h₂) h₃).trans_eq
    (by unfold b prodCost; ring)

end
end OnePatch.Concrete
