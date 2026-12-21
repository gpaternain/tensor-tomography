import FullMass
import FullDirections
import JetControl

namespace OnePatch.Concrete
open Set MeasureTheory Boxes Filter CoreNorm
noncomputable section

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {c q A₀ δ d B J T : ℝ}
  (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]

def jetCost (ι : Type*) [Fintype ι] (j : ℕ) (K c A₀ T : ℝ) :=
  prodCost ι j K * major j * RadialFactor (j+1) (c/8) (loss ι A₀ T) * 2

/- The bound on the whole cell has no dependence on q or δ in its
constant. The threshold may depend on the fixed parameters. -/
set_option maxHeartbeats 2300000 in
theorem jet_estimate (p : Parameters c q A₀ δ d B J) (hδ₁ : δ ≤ 1) (C₁ : ℝ) (hT : 0 ≤ T) :
    ∀ᶠ L : ℝ in atTop, ∀ {h A M : ℝ} (hh : 0 < h), h ≤ c/8 → A = h*L → A ≤ A₀ → 1 ≤ M →
    let ρ := BoxMass.scaled μ ν h
    letI := BoxMass.scaled_haar μ ν hh
    ∀ (Λ : Set (Phase V)) (s : Form (Phase V) ι) (k : Test ρ Λ) (φ χ P : Coef (Phase V)) (W₀ : Phase V → ℂ),
      let Ω := omega V c (δ*A) 2
      let v := mult ρ Λ (weight L φ) k
      Ω ⊆ Λ → ∀ (hχ : tsupport χ.val ⊆ Ω),
      (∀ x ∈ omega V c (δ*A) 1, χ.val x = 1) →
      Function.support P.val ⊆ closedOmega V c (δ*A) (33/16) →
      (∀ x ∈ closedOmega V c (δ*A) (33/16), ‖P.val x‖ ≤ 1) →
      Selection μ c δ d B A h M (initial δ h L s.Y s.Z (raw k) W₀) →
      PhaseBounds c q δ A J s φ W₀ →
      FullInput ι c (δ*A) q L h C₁ T v.val s.T →
      FullInput ι c (δ*A) q L h C₁ T (CoreNorm.momentum h s.Y v).val s.T →
      (∀ i, FullInput ι c (δ*A) q L h C₁ T
        ((δ:ℂ) • CoreNorm.momentum h (s.Z i) v).val s.T) →
      (∀ i, ∀ t : ℝ, |t| ≤ 1 → FullInput ι c (δ*A) q L h C₁ T v.val (s.T + t • s.U i)) →
      ∀ (j : ℕ) (K : ℝ), FullProfile s Λ P χ j K →
      let w := localized φ χ hχ L k
      fullNorm s δ h j w ≤ jetCost ι j K c A₀ T * N δ h s.Y s.Z w := by
  have hq : ‖q‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_pos p.qpos]; exact p.qmax
  have hc := p.cpos
  have hr : Collars.rate q c ≤ 1 := by
    unfold Collars.rate
    have h := mul_le_one₀ p.qmax (sq_nonneg c) (pow_le_one₀ hc.le p.cmax (n := 2))
    linarith only [h]
  filter_upwards [masses (ι := ι) μ ν p, on_full_lines (ι := ι) μ ν hc p.qpos hq hr A₀ C₁ T,
    full_masses (ι := ι) μ ν p, eventually_gt_atTop 0] with L hmasses hlines hz hL
  intro h A M hh hs ha hA hm ρ
  letI := BoxMass.scaled_haar μ ν hh
  intro Λ s k φ χ P W₀ Ω v e hχ hinner hP hP' a g f y z u j K hp w
  have hδ := p.delta
  have hb₀ : 0 < δ*A := by rw [ha]; positivity
  have hb₁ : δ*A ≤ c := by
    linarith only [p.width,mul_le_mul_of_nonneg_left hA hδ.le,hb₀]
  have hlo := hmasses hh (by linarith only [hs,hc]) ha hA (zero_lt_one.trans_le hm)
    Λ s e k φ χ hχ W₀ a g hinner
  have hall := hz hh (by linarith only [hs,hc]) ha hA (zero_lt_one.trans_le hm)
    Λ s e k φ χ hχ W₀ a g hinner
  let W := N δ h s.Y s.Z w
  have hn : 0 < W := hlo.1
  have hlow : Real.exp (-5*Collars.rate q c*L) ≤ 2*W := by
    have hpos := mul_pos (Collars.rate_pos p.qpos hc) hL
    have h₁ : Real.exp (-5*Collars.rate q c*L) ≤ Real.exp (-Collars.rate q c*L) :=
      Real.exp_le_exp.mpr (by linarith only [hpos])
    exact h₁.trans ((le_mul_of_one_le_left (Real.exp_pos _).le hm).trans
      (hlo.2.1.trans (le_mul_of_one_le_left hn.le (by norm_num))))
  have win := hlines hh ha hA hb₀ hb₁ hlow (Λ := Λ) hP hP'
  have hloss : 0 ≤ loss ι A₀ T := by
    have hpos := p.apos
    unfold loss Reflected.cost
    positivity
  have hW : 0 ≤ 2*W := by positivity
  have hbase := mul_nonneg (radial_nonneg (j+1) (c/8) (loss ι A₀ T)) hW
  have hu := from_family (s := s) (δ := δ) (v := v) (P := P) (n := j) hbase
    (all_controls (win v hall.1 s.T f (j+1)).some hh hs hloss hW)
    (all_controls (win _ hall.2.1 s.T y (j+1)).some hh hs hloss hW)
    (fun i => all_controls (win _ (hall.2.2 i) s.T (z i) (j+1)).some hh hs hloss hW)
    (fun i t ht => all_controls (win v hall.1 _ (u i t ht) (j+1)).some hh hs hloss hW)
  have hh' := full_product hh (by linarith only [hs,p.cmax]) hδ hδ₁
    (mul_nonneg (zero_le_one.trans (major_one j)) hbase) hp hu
  have hw : extend ρ e w = mult ρ Λ χ v := by
    rw [show w = localized φ χ hχ L k from rfl,extend_local e hχ k,
      ← Module.End.mul_apply,← map_mul,mul_comm (weight L φ) χ,map_mul,Module.End.mul_apply]
  rw [full_extend e w,hw]
  exact hh'.trans_eq (by unfold jetCost W; ring)

end
end OnePatch.Concrete
