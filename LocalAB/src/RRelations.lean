import RFrequency
import RCharacteristic
import RResolvent

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*}

theorem freq_commute (L K : Phase E →L[ℝ] ℝ) :
    (freqDir L : Family E Ψ) * freqDir K = freqDir K * freqDir L :=
  (freqDir_mul L K).ext ((freqDir_mul K L).congr (fun _ _ => by rw [mul_comm]))

theorem freq_bracket (L : Phase E →L[ℝ] ℝ) (w : Setting Ψ) (v : Test E) (z : Phase E) :
    rep (action w (bracket (freqDir L) (transport E Ψ)) v) z =
      -(L (driftDir z) • (Complex.I * rep v z)) := by
  change rep (action w (freqDir L) (action w (transport E Ψ) v) -
    applyOp (generator E) (action w (freqDir L) v)) z = _
  rw [map_sub,SchwartzMap.sub_apply,freqDir_apply,rep_generator]
  have he : ⇑(rep (action w (freqDir L) v)) = fun y => L y • rep (rotate v) y :=
    funext (fun y => by rw [freqDir_apply,rep_rotate])
  have hd : fderiv ℝ (rep (rotate v)) z (driftDir z) =
      Complex.I * fderiv ℝ (rep v) z (driftDir z) := by
    have h : ⇑(rep (rotate v)) = fun y => Complex.I • rep v y :=
      funext (rep_rotate v)
    rw [h,fderiv_const_smul ((rep v).differentiableAt) Complex.I]
    rfl
  rw [he,fderiv_smul L.differentiableAt (rep (rotate v)).differentiableAt,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.fderiv,hd,rep_rotate]
  have hv : rep (action w (transport E Ψ) v) z = fderiv ℝ (rep v) z (driftDir z) :=
    rep_generator v z
  rw [hv]
  abel

theorem q_bracket (i : Index E) :
    bracket (dirs etaProj i) (transport E Ψ) = dirs xiProj i := by
  apply action_ext
  intro w v
  apply test_ext
  intro z
  rw [dirs,dirs,freq_bracket,freqDir_apply]
  change -(⟪stdOrthonormalBasis ℝ E i,-z.2.1⟫ • (Complex.I * rep v z)) =
    ⟪stdOrthonormalBasis ℝ E i,z.2.1⟫ • (Complex.I * rep v z)
  rw [inner_neg_right,neg_smul,neg_neg]

theorem x_bracket (i : Index E) :
    bracket (dirs xiProj i) (transport E Ψ) = 0 := by
  apply action_ext
  intro w v
  apply test_ext
  intro z
  rw [dirs,freq_bracket]
  change -(⟪stdOrthonormalBasis ℝ E i,(0:E)⟫ • (Complex.I * rep v z)) = rep (0:Test E) z
  simp

theorem dirs_dom (L : Phase E →L[ℝ] E) (k : Mode E E → ℝ)
    (he : ∀ (w : Setting Ψ) z, ‖L z‖ = k (modeAt w z)) (i : Index E) :
    (fourier E Ψ).Dominated action (dirs L i) k := by
  intro w v
  refine Eventually.of_forall fun z => ?_
  change ‖rep (action w (freqDir (component i L)) v) z‖ ≤ k (modeAt w z) * ‖rep v z‖
  rw [freqDir_apply,norm_smul,norm_mul,Complex.norm_I,one_mul,← he]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h := norm_inner_le_norm (𝕜 := ℝ) (stdOrthonormalBasis ℝ E i) (L z)
  rw [OrthonormalBasis.norm_eq_one,one_mul] at h
  exact h

theorem q_bound (i : Index E) : Bound (scale E Ψ) (dGrade 0) (dirs etaProj i) :=
  FourierData.bound_dq _ _ _ _ (dirs_dom etaProj (fun p => ‖p.η‖) (fun _ _ => rfl) i)

theorem x_bound (i : Index E) : Bound (scale E Ψ) (dGrade 1) (dirs xiProj i) :=
  FourierData.bound_dx _ _ _ _ (dirs_dom xiProj (fun p => ‖p.ξ‖) (fun _ _ => rfl) i)

end
end OnePatch.Angular.Calculus.Realization
