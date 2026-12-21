import Link

/-!
To estimate T^j D_U v we only translate the undifferentiated v.
Freeze β. Translate in U, r+U and r−U using the complexification of
the real analytic weight in r and U. The β Gaussian is then a constant.
-/
namespace OnePatch.Directions
open Cutoff Residual Curvature Real
noncomputable section
variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CommRing R] [Algebra ℂ R] {M : R →ₐ[ℂ] Module.End ℂ E}
  {T U : Diff M} {Q W : Op E} {k v : E} {χ : R} {h r d B K C C₀ m L lam N : ℝ}

theorem mixed (ht : T.compatible U)
    (hu : Control Q U h v 3 B)
    (hp : Control Q (T.mix U 1 1) h v 3 B)
    (hn : Control Q (T.mix U 1 (-1)) h v 3 B) :
    Control Q T h (D U h v) 2 B := by
  let P := D T h
  let X := D U h
  have hcomm (x : E) : X (P x) = P (X x) := by
    simp only [X,P,D,LinearMap.smul_apply,map_smul,ht.2]
  have hpos : D (T.mix U 1 1) h = P + X := by
    simp only [D,Diff.mix,one_smul,smul_add,P,X]
  have hneg : D (T.mix U 1 (-1)) h = P - X := by
    simp only [D,Diff.mix,one_smul,neg_smul,smul_add,smul_neg,P,X,sub_eq_add_neg]
  have hh := norm_nonneg (Q (D U h v))
  have hu₁ := hu 1 (by decide)
  rw [pow_one] at hu₁
  have hb := hh.trans hu₁
  have aux (n : ℕ) (hn' : n ≤ 3) :
      ‖Q (((P+X)^n) v - ((P-X)^n) v)‖ ≤ B+B := by
    have h₁ := hp n hn'
    have h₂ := hn n hn'
    rw [hpos] at h₁
    rw [hneg] at h₂
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hc with rfl|rfl|rfl
  · simpa only [pow_zero,Module.End.one_apply] using hu₁
  · have he : ((P+X)^2) v - ((P-X)^2) v = (4:ℂ) • P (X v) := by
      simp only [sq,Module.End.mul_apply,LinearMap.add_apply,LinearMap.sub_apply,
        map_add,map_sub,hcomm]
      module
    have ha := aux 2 (by decide)
    rw [he,map_smul,norm_smul] at ha
    norm_num at ha
    rw [pow_one]
    change ‖Q (P (X v))‖ ≤ B
    linarith
  · have he : ((P+X)^3) v - ((P-X)^3) v - (2:ℂ) • (X^3) v =
        (6:ℂ) • (P^2) (X v) := by
      simp only [pow_succ,pow_zero,one_mul,Module.End.mul_apply,LinearMap.add_apply,
        LinearMap.sub_apply,map_add,map_sub,hcomm]
      module
    have ha := aux 3 le_rfl
    have hb' := hu 3 le_rfl
    change ‖Q ((X^3) v)‖ ≤ B at hb'
    have hh' := norm_sub_le (Q (((P+X)^3) v - ((P-X)^3) v)) (Q ((2:ℂ) • (X^3) v))
    rw [← map_sub, he, map_smul,map_smul,norm_smul,norm_smul] at hh'
    norm_num at hh'
    rw [map_sub] at ha
    change ‖Q ((P^2) (X v))‖ ≤ B
    linarith

variable {H ι : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (s : Spray ι M)

structure Data (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Q : Op E) (v : E) (h r d B : ℝ) where
  compat : ∀ i, s.T.compatible (s.U i)
  radial : Window H Q s.T v 3 h r d B
  longitudinal : Window H Q s.T (D s.Y h v) 1 h r d B
  slope : ∀ i, Window H Q (s.U i) v 3 h r d B
  plus : ∀ i, Window H Q (s.T.mix (s.U i) 1 1) v 3 h r d B
  minus : ∀ i, Window H Q (s.T.mix (s.U i) 1 (-1)) v 3 h r d B

theorem collar (w : Data s H Q v h r d B)
    (hh : 0 < h) (hs : h ≤ r) (hd : 0 ≤ d) (hb : 0 ≤ B) :
    s.Local Q v h (jetFactor r d * B) :=
  ⟨by unfold jetFactor; positivity, controls w.radial hh hs hd hb le_rfl,
    controls w.longitudinal hh hs hd hb (by decide), fun i => mixed (w.compat i)
      (controls (w.slope i) hh hs hd hb le_rfl)
      (controls (w.plus i) hh hs hd hb le_rfl)
      (controls (w.minus i) hh hs hd hb le_rfl)⟩

variable [Fintype ι]

theorem normalized (w : Data s H Q (W k) h r d (m * exp (-5*lam*L)))
    (hh : 0 < h) (hs : h ≤ r) (ht : h ≤ 1) (hd : 0 ≤ d) (hm : 0 ≤ m)
    (hk : s.Supports Q χ K) (pc : s.Weight Q W h C) (hc : s.Coeff W C₀)
    (hw : M χ (s.operator h k) = 0)
    (hN : 0 < N) (hlo : m * exp (-lam*L) ≤ N) :
    ‖W (s.operator h (M χ k))‖ / N ≤ h * factor ι C₀ K C r d * exp (-4*lam*L) := by
  have hi := s.local_residual hk pc (collar s w hh hs hd (by positivity)) hh.le ht hc hw
  apply Collars.normalize_error hN hlo
  · have hp := hc.pos
    have hq := hk.pos
    unfold factor jetFactor Spray.constant
    positivity
  · exact hi.trans_eq (by unfold factor; simp only [mul_assoc])

end
end OnePatch.Directions
