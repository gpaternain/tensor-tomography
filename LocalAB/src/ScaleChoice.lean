import FormScale
import RowBudget

/-!
Fix the tolerated freezing error and the uniform coefficient and jet
constants first. The permitted phase size is chosen before δ. Only
the subsequent spray tolerance and remainder constant need δ.
-/
namespace OnePatch.Physical
noncomputable section

theorem three_prices (a b c : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ ∀ x : ℝ, 0 ≤ x → x ≤ t → a*x ≤ r ∧ b*x ≤ r ∧ c*x ≤ r := by
  let D := 1 + |a| + |b| + |c|
  have hd : 0 < D := by unfold D; positivity
  refine ⟨r/D,div_pos hr hd,?_⟩
  intro x hx hx'
  have he (k : ℝ) (hk : k ≤ D) : k*x ≤ r :=
    (mul_le_mul_of_nonneg_right hk hx).trans ((le_div_iff₀' hd).mp hx')
  have ha : a ≤ D := by
    unfold D
    linarith only [le_abs_self a,abs_nonneg b,abs_nonneg c]
  have hb : b ≤ D := by
    unfold D
    linarith only [abs_nonneg a,le_abs_self b,abs_nonneg c]
  have hc : c ≤ D := by
    unfold D
    linarith only [abs_nonneg a,abs_nonneg b,le_abs_self c]
  exact ⟨he a ha,he b hb,he c hc⟩

theorem common_constant (a b c d e : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ a ≤ C ∧ b ≤ C ∧ c ≤ C ∧ d ≤ C ∧ e ≤ C := by
  refine ⟨max (max 0 (max a b)) (max c (max d e)), ?_⟩
  simp only [le_max_iff]
  exact ⟨.inl (.inl le_rfl), .inl (.inr (.inl le_rfl)),
    .inl (.inr (.inr le_rfl)), .inr (.inl le_rfl), .inr (.inr (.inl le_rfl)),
    .inr (.inr (.inr le_rfl))⟩

theorem scale_choice (K B A₀ : ℝ) (n m r : ℕ) {ε e : ℝ} (hε : 0 ≤ ε)
    (he : 4*ε < e) :
    ∃ t : ℝ, 0 < t ∧ ∀ τ : ℝ, 0 ≤ τ → τ ≤ t → ∀ δ : ℝ, 0 < δ →
      ∃ g : ℝ, 0 < g ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 ≤ η → η ≤ g →
        Small K τ η B δ ε e C ∧
        rowFactor n m K B*(A₀*τ+η) ≤ e ∧
        rowFactor n m K B*A₀ ≤ C ∧
        1 + n*(A₀*(A₀*τ*B)) ≤ C ∧
        (n:ℝ)*(r*(K*(B/δ))) ≤ C := by
  have hr : 0 < (e - 4*ε)/2 := by linarith only [he]
  obtain ⟨t,ht,hτ⟩ := three_prices (pref K*B^2) (K*B) (rowFactor n m K B*A₀) hr
  refine ⟨t,ht,?_⟩
  intro τ ht₀ ht' δ _
  obtain ⟨hf,hi,hs⟩ := hτ τ ht₀ ht'
  obtain ⟨g,hg,hη⟩ :=
    three_prices (pref K*(B^2+(B/δ)^2)) (K*B) (rowFactor n m K B) hr
  obtain ⟨C,hC,hf',hi',hr',hc',hz'⟩ :=
    common_constant (pref K*(B^2+(B/δ)^2)) (K*B) (rowFactor n m K B*A₀)
      (1+n*(A₀*(A₀*τ*B))) (n*(r*(K*(B/δ))))
  refine ⟨g,hg,C,hC,?_⟩
  intro η hg₀ hg'
  obtain ⟨hf₁,hi₁,hs₁⟩ := hη η hg₀ hg'
  refine ⟨⟨hε,?_,hf',?_,hi'⟩,?_,hr',hc',hz'⟩
  · linarith only [hf,hf₁]
  · linarith only [hε,hi,hi₁]
  · linarith only [hε,hs,hs₁]

end
end OnePatch.Physical
