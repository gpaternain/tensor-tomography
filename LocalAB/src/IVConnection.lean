import IVBracket

/-! Realization of the Koszul pairing as a smooth bilinear map. -/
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

def koszulVec (σ : E → E →L[ℝ] E) (x v w : E) : E :=
  let e := stdOrthonormalBasis ℝ E
  ∑ i, frameKoszul σ x v w (e i) • e i

theorem koszulVec_inner (σ : E → E →L[ℝ] E) (x v w u : E) :
    ⟪u,koszulVec σ x v w⟫ = frameKoszul σ x v w u := by
  let e := stdOrthonormalBasis ℝ E
  have h := congrArg (koszulForm σ x v w) (e.sum_repr' u)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  unfold koszulVec
  simp only [inner_sum,real_inner_smul_right]
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm u (e i), mul_comm]; rfl

def connectionLinear (σ : E → E →L[ℝ] E) (x : E) : E →ₗ[ℝ] E →ₗ[ℝ] E :=
  LinearMap.mk₂ ℝ (koszulVec σ x)
    (by
      intro v t w
      apply ext_inner_left ℝ
      intro u
      simp only [koszulVec_inner,inner_add_right,frameKoszul,bracket_add_one,
        bracket_add_two,inner_add_left]
      ring)
    (by
      intro r v w
      apply ext_inner_left ℝ
      intro u
      simp only [koszulVec_inner,frameKoszul,bracket_scale_one,bracket_scale_two,
        real_inner_smul_left,real_inner_smul_right]
      ring)
    (by
      intro v w t
      apply ext_inner_left ℝ
      intro u
      simp only [koszulVec_inner,inner_add_right,frameKoszul,bracket_add_one,
        bracket_add_two,inner_add_left]
      ring)
    (by
      intro r v w
      apply ext_inner_left ℝ
      intro u
      simp only [koszulVec_inner,frameKoszul,bracket_scale_one,bracket_scale_two,
        real_inner_smul_left,real_inner_smul_right]
      ring)

/-- Levi-Civita coefficients in an orthonormal frame, given only the
map from frame components to coordinate velocities. -/
def leviFrame (σ : E → E →L[ℝ] E) : Frame E where
  σ := σ
  Γ := fun x => LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (connectionLinear σ x))

theorem leviFrame_inner (σ : E → E →L[ℝ] E) (x v w u : E) :
    ⟪u,(leviFrame σ).Γ x v w⟫ = frameKoszul σ x v w u :=
  koszulVec_inner σ x v w u

theorem leviFrame_smooth (hσ : ContDiff ℝ ∞ σ) (hinv : ∀ x, (σ x).IsInvertible) :
    ContDiff ℝ ∞ (leviFrame σ).Γ := by
  apply contDiff_clm_apply_iff.mpr
  intro v
  apply contDiff_clm_apply_iff.mpr
  intro w
  change ContDiff ℝ ∞ (fun x => koszulVec σ x v w)
  let e := stdOrthonormalBasis ℝ E
  exact ContDiff.sum fun i _ => (frameKoszul_smooth hσ hinv v w (e i)).smul contDiff_const

end
end OnePatch.RankTwo

