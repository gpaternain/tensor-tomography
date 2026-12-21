import ScaleWeightEnergy
import PrincipalIntegral

/-! Identify the integrated positive commutator with the three norms
and the unweighted inner product used by the operator estimate. -/
namespace OnePatch.Angular.Calculus.FourierData
open MeasureTheory Filter
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000

variable {Ω D E α : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace α]
    (F : FourierData Ω D E E α)

omit [InnerProductSpace ℝ D] [InnerProductSpace ℝ E] in
theorem weighted_integrable (ω : Ω) (b j t : ℤ) (v : D) :
    Integrable (fun z => (F.mode ω z).weight b j t ^ 2 * ‖F.data ω v z‖ ^ 2) F.μ := by
  have h := F.mem ω b j t v
  apply ((memLp_two_iff_integrable_sq_norm h.1).mp h).congr
  exact Eventually.of_forall fun z => by
    dsimp only
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ((F.mode ω z).weight_pos ..),mul_pow]

omit [InnerProductSpace ℝ D] [InnerProductSpace ℝ E] in
theorem pair_integrable (ω : Ω) (v u : D) :
    Integrable (fun z => ⟪F.data ω v z,F.data ω u z⟫) F.μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (F.lift ω 0 0 0 v)
    (F.lift ω (-1-0) (-0) (-0) u)).congr
  filter_upwards [(F.mem ω 0 0 0 v).coeFn_toLp,
    (F.mem ω (-1-0) (-0) (-0) u).coeFn_toLp] with z h₁ h₂
  change ⟪(F.mem ω 0 0 0 v).toLp _ z,(F.mem ω (-1-0) (-0) (-0) u).toLp _ z⟫ = _
  rw [h₁,h₂,real_inner_smul_left,real_inner_smul_right,← mul_assoc,Mode.dual,one_mul]

/-- The matching conditions express the usual Fourier action on the
test, symmetric output, residual and commutator. -/
theorem principal_integral (ω : Ω) (S : Spectrum α E ℂ)
    (ip : ∀ u v, F.pairing ω u v = ⟪u,v⟫)
    (v out err comm : D)
    (mode : ∀ z, (F.mode ω z).mass = S.m z ∧
      (F.mode ω z).freq^2 = S.s^2 + ‖S.η z‖^2 ∧ (F.mode ω z).ξ = S.ξ z)
    (hv : ∀ z, F.data ω v z = S.curve z 0)
    (hr : ∀ z, F.data ω err z = S.residual z)
    (ho : ∀ z, F.data ω out z = (-deriv (S.logw z) 0) • S.curve z 0 + S.residual z)
    (hc : ∀ z, F.data ω comm z = (-deriv (S.logw z) 0) • deriv (S.curve z) 0 -
      deriv (fun r => (-deriv (S.logw z) r) • S.curve z r) 0)
    (hl : Integrable S.low F.μ) {r : ℝ} (low : (∫ z, S.low z ∂F.μ) ≤ r^2) :
    ‖F.lift ω 0 0 1 v‖^2 / 2 - (8 + (S.N:ℝ)) / 2 * r^2 ≤
      ‖out‖^2 + 8 * ‖F.lift ω (-1) 0 0 err‖^2 + ⟪comm,v⟫ := by
  have hd : S.density = fun z => (F.mode ω z).weight 0 0 1 ^ 2 * ‖F.data ω v z‖ ^ 2 := by
    funext z
    obtain ⟨hm,hf,hx⟩ := mode z
    rw [Spectrum.density,hv,Mode.energy,hm,hx,inv_pow,hf,div_eq_mul_inv]
    ring
  have he : S.err = fun z => (F.mode ω z).weight (-1) 0 0 ^ 2 * ‖F.data ω err z‖ ^ 2 := by
    funext z
    have h₁ := (F.mode ω z).mass_pos
    rw [Spectrum.err,hr,← (mode z).1]
    simp only [Mode.weight,zpow_neg_one,zpow_zero,mul_one,mul_pow,Real.sq_sqrt h₁.le]
    field_simp
    ring
  have h₁ : S.out = fun z => ⟪F.data ω out z,F.data ω out z⟫ := by
    funext z
    rw [Spectrum.out,ho,real_inner_self_eq_norm_sq]
  have h₂ : S.comm = fun z => ⟪F.data ω comm z,F.data ω v z⟫ := by
    funext z
    rw [Spectrum.comm,hc,hv]
  have h := S.integrated F.μ (hd.symm ▸ F.weighted_integrable ω 0 0 1 v) hl
    (h₁.symm ▸ F.pair_integrable ω out out) (he.symm ▸ F.weighted_integrable ω (-1) 0 0 err)
    (h₂.symm ▸ F.pair_integrable ω comm v)
  rw [hd,he,h₁,h₂,← F.norm_squared,← F.norm_squared] at h
  change _ ≤ F.pairing ω out out + 8 * _ + F.pairing ω comm v at h
  rw [ip,ip,real_inner_self_eq_norm_sq] at h
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ (8+(S.N:ℝ))/2)) _).trans h

end
end OnePatch.Angular.Calculus.FourierData
