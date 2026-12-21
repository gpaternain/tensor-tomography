import IVConnection

/-! Verification of the two defining properties and their uniqueness. -/
namespace OnePatch.RankTwo
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 7600

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ : E → E →L[ℝ] E}


variable [FiniteDimensional ℝ E]

theorem leviFrame_metric (σ : E → E →L[ℝ] E) (x v w u : E) :
    ⟪u,(leviFrame σ).Γ x v w⟫ = -⟪w,(leviFrame σ).Γ x v u⟫ := by
  rw [leviFrame_inner,leviFrame_inner,frameKoszul,frameKoszul,
    bracket_flip σ x u v,bracket_flip σ x w u,bracket_flip σ x v w]
  simp only [inner_neg_right]
  ring

theorem leviFrame_torsion (hinv : ∀ x, (σ x).IsInvertible) :
    TorsionFree (leviFrame σ) := by
  intro x v w
  apply (hinv x).inverse_apply_eq.mp
  change frameBracket σ x v w = (leviFrame σ).Γ x v w - (leviFrame σ).Γ x w v
  apply ext_inner_left ℝ
  intro u
  rw [inner_sub_right,leviFrame_inner,leviFrame_inner,frameKoszul,frameKoszul,
    bracket_flip σ x v w,bracket_flip σ x w u,bracket_flip σ x u v]
  simp only [inner_neg_right]
  ring

theorem leviFrame_unique {g : Frame E}
    (hinv : ∀ x, (g.σ x).IsInvertible)
    (metric : ∀ x v w u, ⟪u, g.Γ x v w⟫ = -⟪w, g.Γ x v u⟫)
    (ht : TorsionFree g) :
    leviFrame g.σ = g := by
  have hb (x v w : E) : frameBracket g.σ x v w = g.Γ x v w - g.Γ x w v :=
    (hinv x).inverse_apply_eq.mpr (ht x v w)
  have h : (leviFrame g.σ).Γ = g.Γ := by
    funext x
    ext v w
    apply ext_inner_left ℝ
    intro u
    rw [leviFrame_inner,frameKoszul,hb,hb,hb]
    simp only [inner_sub_right]
    linarith [metric x v w u,metric x w v u,metric x u v w]
  exact congrArg (Frame.mk g.σ) h

end
end OnePatch.RankTwo

