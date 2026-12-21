import ScaleWeightOperators
import GraphNorm

/-! The graph estimate follows from pointwise comparison of the
Euclidean length with a finite sum of absolute components. -/
namespace OnePatch.Angular.Calculus.FourierData
open MeasureTheory Filter
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000

variable {Ω D E X α R ι : Type*} [AddCommGroup D] [Ring R]
    [NormedAddCommGroup E] [NormedAddCommGroup X] [MeasurableSpace α]
    {F : FourierData Ω D E X α} {act : Ω → R →+* AddMonoid.End D}

private theorem norm_add_sum {μ : Measure α} (u v : Lp ℂ 2 μ)
    (g : ι → Lp ℂ 2 μ) (I : Finset ι)
    (h : ∀ᵐ z ∂μ, ‖u z‖ ≤ ‖v z‖ + ∑ i ∈ I, ‖g i z‖) :
    ‖u‖ ≤ ‖v‖ + ∑ i ∈ I, ‖g i‖ := by
  let a : Lp ℂ 2 μ → Lp ℝ 2 μ := fun f => (Lp.memLp f).norm.toLp _
  have ha (f : Lp ℂ 2 μ) : ∀ᵐ z ∂μ, a f z = ‖f z‖ := (Lp.memLp f).norm.coeFn_toLp
  have hb (f : Lp ℂ 2 μ) : ‖a f‖ = ‖f‖ := by
    unfold a
    rw [Lp.norm_toLp,eLpNorm_norm,Lp.norm_def]
  have he : ∀ᵐ z ∂μ, (∑ i ∈ I, a (g i)) z = ∑ i ∈ I, ‖g i z‖ := by
    classical
    clear h
    induction I using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty,Pi.zero_apply] using Lp.coeFn_zero ℝ 2 μ
    | @insert i I hi ih =>
      rw [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (a (g i)) (∑ j ∈ I, a (g j)),ha (g i),ih] with z hz hz₁ hz₂
      rw [hz,Pi.add_apply,hz₁,hz₂,Finset.sum_insert hi]
  have hu : ‖u‖ ≤ ‖a v + ∑ i ∈ I, a (g i)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [h,he,ha v,Lp.coeFn_add (a v) (∑ i ∈ I, a (g i))] with z hz h₁ h₂ h₃
    rw [h₃,Pi.add_apply,h₁,h₂,Real.norm_eq_abs]
    exact hz.trans (le_abs_self _)
  refine hu.trans ((norm_add_le _ _).trans ?_)
  rw [hb]
  exact add_le_add le_rfl ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => hb _))

variable [Fintype ι] {Y : ι → R}
    (along : Filter Ω) (size : Ω → ℝ) (small : Tendsto size along (nhds 0))
    (pos : ∀ ω, 0 ≤ size ω)

theorem graph (hl : ∀ i, F.Dominated act (Y i) (fun p => ‖p.ξ‖))
    (hu : ∀ ω v, ∀ᵐ z ∂F.μ, ‖(F.mode ω z).ξ‖ * ‖F.data ω v z‖ ≤
      ∑ i, ‖F.data ω (act ω (Y i) v) z‖) :
    Graph (F.scale along act size small pos) Y := by
  constructor
  · intro ω b j v
    apply norm_add_sum (F.lift ω b j 1 v) (F.lift ω b j 0 v)
      (fun i => F.lift ω b (j-1) 0 (act ω (Y i) v)) Finset.univ
    filter_upwards [F.lift_norm ω b j 1 v,F.lift_norm ω b j 0 v,hu ω v,
      eventually_all.mpr (fun i => F.lift_norm ω b (j-1) 0 (act ω (Y i) v))]
      with z hz hz' hm he
    rw [hz,hz']
    simp_rw [he,← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_right ((F.mode ω z).graph b j) (norm_nonneg _)).trans ?_
    rw [add_mul,mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm ((F.mode ω z).weight_pos ..).le)
  · intro ω b j v i
    simp only [scale]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [F.lift_norm ω b j 1 v,F.lift_norm ω b (j-1) 0 (act ω (Y i) v),
      hl i ω v] with z hz hz' hm
    rw [hz,hz']
    have h := (F.mode ω z).dx b j 1
    rw [sub_self] at h
    exact (mul_le_mul_of_nonneg_left hm ((F.mode ω z).weight_pos ..).le).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))

/-- Both graph inequalities follow from just the Euclidean component
identity for the Fourier transform of the base derivatives. -/
theorem graph_of_squares
    (h : ∀ ω v, ∀ᵐ z ∂F.μ, (‖(F.mode ω z).ξ‖ * ‖F.data ω v z‖)^2 =
      ∑ i, ‖F.data ω (act ω (Y i) v) z‖^2) :
    Graph (F.scale along act size small pos) Y := by
  apply graph
  · intro i ω v
    filter_upwards [h ω v] with z hz
    have hi : ‖F.data ω (act ω (Y i) v) z‖^2 ≤ (‖(F.mode ω z).ξ‖ * ‖F.data ω v z‖)^2 := by
      rw [hz]
      exact Finset.single_le_sum (f := fun j => ‖F.data ω (act ω (Y j) v) z‖^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact le_of_sq_le_sq hi (by positivity)
  · intro ω v
    filter_upwards [h ω v] with z hz
    apply le_of_sq_le_sq _ (Finset.sum_nonneg fun i _ => norm_nonneg _)
    rw [hz]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => norm_nonneg _)

end
end OnePatch.Angular.Calculus.FourierData
