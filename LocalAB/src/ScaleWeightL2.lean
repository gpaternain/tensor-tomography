import ScaleWeight
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Complex.Basic

/-! Realization of the scale on a common Fourier test space.
The sample can include time and both frequency variables. Only the
additivity and weighted square integrability of the transform are assumed. -/
namespace OnePatch.Angular.Calculus
open MeasureTheory Filter
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 140000

structure FourierData (Ω D E X α : Type*) [AddCommGroup D]
    [NormedAddCommGroup E] [NormedAddCommGroup X] [MeasurableSpace α] where
  μ : Measure α
  mode : Ω → α → Mode E X
  data : Ω → D →+ (α → ℂ)
  mem : ∀ ω b j t v,
    MemLp (fun z => (mode ω z).weight b j t • data ω v z) 2 μ

namespace FourierData

variable {Ω D E X α : Type*} [AddCommGroup D]
    [NormedAddCommGroup E] [NormedAddCommGroup X] [MeasurableSpace α]
    (F : FourierData Ω D E X α)

/-- The actual weighted Fourier function in L². -/
def lift (ω : Ω) (b j t : ℤ) : D →+ Lp ℂ 2 F.μ where
  toFun v := (F.mem ω b j t v).toLp _
  map_zero' := by
    apply Lp.ext
    filter_upwards [(F.mem ω b j t 0).coeFn_toLp,Lp.coeFn_zero ℂ 2 F.μ] with z hz h
    refine hz.trans (Eq.trans ?_ h.symm)
    simp
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(F.mem ω b j t (u+v)).coeFn_toLp,
      Lp.coeFn_add ((F.mem ω b j t u).toLp _) ((F.mem ω b j t v).toLp _),
      (F.mem ω b j t u).coeFn_toLp,(F.mem ω b j t v).coeFn_toLp] with z hz h hu hv
    refine hz.trans (Eq.trans ?_ h.symm)
    rw [Pi.add_apply,hu,hv,map_add,Pi.add_apply,smul_add]

theorem lift_norm (ω : Ω) (b j t : ℤ) (v : D) :
    ∀ᵐ z ∂F.μ, ‖F.lift ω b j t v z‖ = (F.mode ω z).weight b j t * ‖F.data ω v z‖ := by
  filter_upwards [(F.mem ω b j t v).coeFn_toLp] with z hz
  change ‖(F.mem ω b j t v).toLp _ z‖ = _
  rw [hz,norm_smul,Real.norm_eq_abs,abs_of_pos ((F.mode ω z).weight_pos ..)]

theorem compare (ω : Ω) {b j t b' j' t' : ℤ} (v : D)
    (h : ∀ p : Mode E X, p.weight b j t ≤ p.weight b' j' t') :
    ‖F.lift ω b j t v‖ ≤ ‖F.lift ω b' j' t' v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [F.lift_norm ω b j t v,F.lift_norm ω b' j' t' v] with z hz hz'
  rw [hz,hz']
  exact mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)

variable {R : Type*} [Ring R]
    (along : Filter Ω) (act : Ω → R →+* AddMonoid.End D) (size : Ω → ℝ)
    (small : Tendsto size along (nhds 0)) (pos : ∀ ω, 0 ≤ size ω)

/-- All four comparisons in Scale are now consequences of the Fourier weight. -/
def scale : Scale Ω R D where
  along := along
  act := act
  size := size
  small := small
  pos := pos
  n ω b j t v := ‖F.lift ω b j t v‖
  nn _ _ _ _ _ := norm_nonneg _
  zero _ _ _ _ := by rw [map_zero,norm_zero]
  tri _ _ _ _ _ _ := by rw [map_add]; exact norm_add_le _ _
  neg _ _ _ _ _ := by rw [map_neg,norm_neg]
  base ω b j t v := F.compare ω v (fun p => p.base b j t)
  freq ω b j t v := F.compare ω v (fun p => p.freq_step b j t)
  mass ω b j t v := F.compare ω v (fun p => p.mass_step b j t)
  ratio ω b j t v := F.compare ω v (fun p => p.ratio b j t)

/-- Pointwise domination on transformed tests suffices. Equality of
symbols and a chosen Fourier normalization are unnecessary. -/
def Dominated (P : R) (k : Mode E X → ℝ) : Prop :=
  ∀ ω v, ∀ᵐ z ∂F.μ, ‖F.data ω (act ω P v) z‖ ≤ k (F.mode ω z) * ‖F.data ω v z‖

theorem multiplier {P : R} {k : Mode E X → ℝ} {b₀ j₀ : ℤ} {t₀ : ℕ} {K : ℝ}
    (h : F.Dominated act P k) (hK : 0 ≤ K)
    (hm : ∀ p : Mode E X, ∀ b j t : ℤ,
      p.weight (b-b₀) (j-j₀) (t-t₀) * k p ≤ K * p.weight b j t) :
    Bound (F.scale along act size small pos) (b₀,j₀,t₀,0) P := by
  intro b j t _ _
  refine ⟨K,hK,Eventually.of_forall fun ω v => ?_⟩
  simp only [scale,pow_zero,mul_one]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [F.lift_norm ω (b-b₀) (j-j₀) (t-t₀) (act ω P v),
    F.lift_norm ω b j t v,h ω v] with z hz hz' hP
  rw [hz,hz']
  refine (mul_le_mul_of_nonneg_left hP ((F.mode ω z).weight_pos ..).le).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hm _ _ _ _) (norm_nonneg _)

end FourierData
end
end OnePatch.Angular.Calculus
