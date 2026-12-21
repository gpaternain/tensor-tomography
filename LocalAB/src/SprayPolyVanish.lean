import SprayPoly

/-! For a symmetric connection the projective vanishing condition used
in the localization note implies precisely the requisite componentwise
vanishing. Testing the three real slopes 0, 1 and −1 suffices. -/
namespace OnePatch.Physical.Geometry.SprayPoly
open Concrete
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    (Γ : Gamma X ι) (i : ι)

omit [Fintype ι] in
theorem v_s (t : Coef X) : V (ι := ι) (fun _ => 0) t (.inl true) = 1 := rfl

omit [Fintype ι] in
theorem v_y (t : Coef X) : V (ι := ι) (fun _ => 0) t (.inl false) = t := rfl

omit [Fintype ι] in
theorem v_z (t : Coef X) (j : ι) : V (fun _ => 0) t (.inr j) = 0 := rfl

theorem axis_value (x : X) (t : ℝ) :
    (G Γ (fun _ => 0) ((t:ℂ) • (1:Coef X)) (.inr i)).val x =
      -((Γ (.inr i) S S).val x + (Γ (.inr i) S Y).val x * (t:ℂ) +
      (Γ (.inr i) Y S).val x * (t:ℂ) + (Γ (.inr i) Y Y).val x * (t:ℂ)^2) := by
  simp only [G,Slot,Fintype.sum_sum_type,Fintype.sum_bool,v_s,v_y,v_z,mul_zero,zero_mul,neg_zero,
    Finset.sum_const_zero,add_zero,mul_one]
  change -((Γ (.inr i) S S).val x) + -((Γ (.inr i) S Y).val x * ((t:ℂ)*1)) +
    (-((Γ (.inr i) Y S).val x * ((t:ℂ)*1)) +
      -((Γ (.inr i) Y Y).val x * ((t:ℂ)*1) * ((t:ℂ)*1))) = _
  ring

theorem vanish (x : X)
    (hs : (Γ (.inr i) S Y).val x = (Γ (.inr i) Y S).val x)
    (hg : ∀ t : ℝ, (G Γ (fun _ => 0) ((t:ℂ) • (1:Coef X)) (.inr i)).val x = 0) :
    ∀ k l : Bool, (Γ (.inr i) (.inl k) (.inl l)).val x = 0 := by
  have h₀ := hg 0
  have h₁ := hg 1
  have h₂ := hg (-1)
  rw [axis_value] at h₀ h₁ h₂
  simp only [hs,Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_zero] at h₀ h₁ h₂
  have ss : (Γ (.inr i) S S).val x = 0 := by linear_combination -h₀
  have ys : (Γ (.inr i) Y S).val x = 0 := by linear_combination (-h₁+h₂)/4
  have yy : (Γ (.inr i) Y Y).val x = 0 := by linear_combination h₀-(h₁+h₂)/2
  intro k l
  cases k <;> cases l
  · exact yy
  · exact ys
  · exact hs.trans ys
  · exact ss

end
end OnePatch.Physical.Geometry.SprayPoly

