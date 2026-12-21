import SelectMass

namespace OnePatch.Physical.Geometry
open Recenter Set MeasureTheory Boxes Filter CoreNorm Concrete
noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {c A₀ T : ℝ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {q δ d B J : ℝ}
  (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]

set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000


variable {a C K C₁ K₁ K₂ rank M σ₀ τ η : ℝ} {s : Signals V}

/-- The input applies also at centres that do not nearly maximize
the real mass. In particular it contains no lower mass inequality. -/
def Realizes (ι : Type*) [DecidableEq ι] [Fintype ι] (s : Signals V)
    (a c q δ d B K C₁ K₁ K₂ T rank M σ₀ : ℝ) : Prop :=
  ∃ R₀ : ℝ, ∀ (j : ℕ) (i : Index V a),
    R₀ < R i → (R i)⁻¹ ≤ c/8 → L j i < 8*T*R i →
    let A := (R i)⁻¹ * L j i
    PreparedBox μ ν ι c q δ K C₁ K₁ K₂ T rank M σ₀ (R i)⁻¹ A (L j i)
      (Input μ s c δ d B A j i)

def NoPeaks (ι : Type*) [DecidableEq ι] [Fintype ι]
    (c q δ d B K₁ T rank M σ₀ : ℝ) : Prop :=
  ∀ {s : Signals V} {a C K C₁ K₂ : ℝ} (b : Family μ s a c δ C T), 1 ≤ C →
    Realizes μ ν ι s a c q δ d B K C₁ K₁ K₂ T rank M σ₀ →
    ∃ R₀ : ℝ, Bridge.EventuallyExcluded b.boxes R₀

theorem no_peaks (hc : 0 < c) (hc' : c ≤ 1/100) (hB : 0 < B) (pack : Packing V B)
    (hm : 8*T ≤ M)
    (acc : Accept ι c M rank q δ τ η σ₀)
    (elim : Eliminated μ ν ι c q (8*T) δ d B (graphShift ι (upperCost ι M)) K₁ T rank M σ₀) :
    NoPeaks μ ν ι c q δ d B K₁ T rank M σ₀ := by
  intro s a C K C₁ K₂ b hf r
  obtain ⟨R₀,u⟩ := r
  refine ⟨max R₀ (max 10 (8/c)),?_⟩
  filter_upwards [elim (SprayPoly.cap ι M rank) K (upperCost ι M) C₁ K₂] with l bad
  intro j i hL high hr hl
  change L j i = l at hL
  subst l
  change max R₀ (max 10 (8/c)) < R i at hr
  change L j i < 8*T * R i at hl
  obtain ⟨hr₀,hr'⟩ := max_lt_iff.mp hr
  obtain ⟨hr₁,hr₂⟩ := max_lt_iff.mp hr'
  have hR : 0 < R i := by linarith only [hr₁]
  have hs : (R i)⁻¹ ≤ c/8 := by
    rw [inv_eq_one_div,div_le_div_iff₀ hR (by norm_num)]
    linarith only [(div_lt_iff₀ hc).mp hr₂]
  have ha : 0 < (R i)⁻¹ * L j i := mul_pos (inv_pos.mpr hR) (L_pos j i)
  have ha' : (R i)⁻¹ * L j i ≤ 8*T := by
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hR).mpr hl.le
  have box := (u j i hr₀ hs hl).candidate μ ν acc hs ha (ha'.trans hm)
  exact bad hs rfl ha' (mass_floor b j hf)
    (box.implies μ ν (fun _ w => select_mass b j i hc hc' hf hB pack hr₁.le high w))

end
end OnePatch.Physical.Geometry

