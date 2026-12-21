import Exclusion
import RawBounds
import UpperEstimate

namespace OnePatch.Physical
open Set MeasureTheory Boxes Filter CoreNorm Concrete
noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {c A₀ T : ℝ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {q δ d B J : ℝ}
  (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]

set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000

/-- Exclusion on the same box, with the measure used in the cutoff estimate.
All coefficients and the input may depend on the scales. -/
def Excluded (ι : Type*) [DecidableEq ι] [Fintype ι]
    (c q A₀ δ d B J C₀ K C C₁ K₁ K₂ T K₃ τ η ε L : ℝ) : Prop :=
    ∀ {h A M : ℝ} (hh : 0 < h), h ≤ c/8 → A = h*L → A ≤ A₀ → 1 ≤ M →
    let ρ := BoxMass.scaled μ ν h
    letI := BoxMass.scaled_haar μ ν hh
    ∀ (Λ : Set (Phase V)) (s : Form (Phase V) ι) (k : Test ρ Λ) (φ χ P P₁ : Coef (Phase V)) (W₀ : Phase V → ℂ),
      let Ω := omega V c (δ*A) 2
      let v := mult ρ Λ (weight L φ) k
      Ω ⊆ Λ → tsupport χ.val ⊆ Ω →
      (∀ x ∈ omega V c (δ*A) 1, χ.val x = 1) →
      Function.support P.val ⊆ collar V c (δ*A) →
      (∀ x ∈ collar V c (δ*A), ‖P.val x‖ ≤ 1) →
      Selection μ c δ d B A h M (initial δ h L s.Y s.Z (raw k) W₀) →
      PhaseBounds c q δ A J s φ W₀ →
      family s (LineInput ι c (δ*A) q L h C₁ T v.val) →
      LineInput ι c (δ*A) q L h C₁ T (CoreNorm.momentum h s.Y v).val s.T →
      Profile s Λ P χ K → WeightBounds s Λ φ A C → Bounded s Λ C₀ →
      (∀ x ∈ Function.support χ.val, ((spray s ρ Λ).operator h k).val x = 0) →
      Function.support P₁.val ⊆ closedOmega V c (δ*A) (33/16) →
      (∀ x ∈ closedOmega V c (δ*A) (33/16), ‖P₁.val x‖ ≤ 1) →
      FullInput ι c (δ*A) q L h C₁ T v.val s.T →
      FullInput ι c (δ*A) q L h C₁ T (CoreNorm.momentum h s.Y v).val s.T →
      (∀ i, FullInput ι c (δ*A) q L h C₁ T
        ((δ:ℂ) • CoreNorm.momentum h (s.Z i) v).val s.T) →
      (∀ i, ∀ t : ℝ, |t| ≤ 1 → FullInput ι c (δ*A) q L h C₁ T v.val (s.T + t • s.U i)) →
      ∀ (β : ι → Phase V), holOn s β χ k →
      FullProfile s Λ P₁ χ 6 K₁ → 0 ≤ K₂ → CRProfile s β Λ P χ 0 (K₂/(δ*A)) →
      ∀ (a : Chart ρ Ω s β) (φstar φ₀ E d₁ : Coef (Phase V)) (u₀ : ι → ℝ) (d₀ : ℝ)
        (hr : Normal.Reality a.frame φ) {K₀ L₀ : ℝ} (hK : 0 ≤ K₀) (hL : 0 ≤ L₀)
        (prices : Normal.Prices ρ Ω s h A φ),
      PhaseData a.a s.r E d₁ φ₀ u₀ d₀ q →
      RawBounds a φstar φ hr hK hL prices φ₀ δ K₃ (q*c^2) τ η ε → False

theorem selected_box (p : Parameters c q A₀ δ d B J)
    (C₀ K C C₁ K₁ K₂ K₃ τ η ε e R : ℝ) (hT : 0 ≤ T)
    (hd : δ ≤ q*c^2) (hq : q*c^2 ≤ 1/100) (he : 0 ≤ e) (he' : e ≤ 1/200)
    (hb : Budgets ι K₃ (jetSum ι K₁ c A₀ T) A₀ δ τ η ε e R) :
    ∀ᶠ L : ℝ in atTop, Excluded μ ν ι c q A₀ δ d B J C₀ K C C₁ K₁ K₂ T K₃ τ η ε L := by
  have hδ := hd.trans (hq.trans (by norm_num : (1:ℝ)/100 ≤ 1))
  filter_upwards [upper_estimate (ι := ι) μ ν p hδ C₀ K C C₁ K₁ K₂ hT,
    eventually_ge_atTop (Combined.threshold (Fintype.card ι) R δ (q*c^2)),
    eventually_gt_atTop (0:ℝ)] with L hu hbig hL
  intro h A M hh hs ha hA hm ρ
  letI := BoxMass.scaled_haar μ ν hh
  intro Λ s k φ χ P P₁ W₀ Ω v e₁ hχ hi hP hP' sel g f y hp hwb hco heq hQ hQ' fv fy fz fu β hol
    hf hk hcr a φstar φ₀ E d₁ u₀ d₀ hr K₀ L₀ hK hL₀ prices hph b
  have hw := hu hh hs ha hA hm Λ s k φ χ P P₁ W₀ e₁ hχ hi hP hP' sel g f y hp hwb hco
    heq hQ hQ' fv fy fz fu β hol hf hk hcr
  have ht : h ≤ 1 := by linarith only [hs,p.cmax]
  have ha' : 0 < A := ha.symm ▸ mul_pos hh hL
  let cert := assemble a φstar φ hr hK hL₀ prices b hh ht ha' hA p.delta hd hq he he' hb
  exact exclude_rational _ cert hw hph (by rwa [ha,mul_div_cancel_left₀ _ hh.ne'])

end
end OnePatch.Physical
