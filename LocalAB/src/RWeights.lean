import RMode
import ROperators
import ScaleWeightEnergy
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ψ : ℝ → Type*} (w : Setting Ψ)

def squareWeight (b j t : ℤ) (z : Phase E) :=
  mm w z * (mm w z ^ b)^2 * ll w z ^ j * jj w z ^ t

theorem squareWeight_temp (b j t : ℤ) :
    HasTemperateGrowth (squareWeight w b j t (E := E)) :=
  temp_mul (temp_mul (temp_mul (mm_temp w) (temp_pow (temp_zpow (mm_temp w) (mm_ge w) b) 2))
    (temp_zpow (ll_temp w) (ll_ge w) j)) (temp_zpow (jj_temp w) (jj_ge w) t)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem pow_commute (x : ℝ) (j : ℤ) : (x^2)^j = (x^j)^2 := by
  cases j with
  | ofNat n => simp only [Int.ofNat_eq_coe,zpow_natCast,←pow_mul,Nat.mul_comm]
  | negSucc n => simp only [zpow_negSucc,inv_pow,← pow_mul,Nat.mul_comm]

omit [InnerProductSpace ℝ E] in
theorem squareWeight_eq (b j t : ℤ) (z : Phase E) (h : |z.1| ≤ 1/4) :
    squareWeight w b j t z = (modeAt w z).weight b j t ^ 2 := by
  rw [squareWeight,mm_eq w z h,ll_eq,jj_eq,pow_commute _ j,pow_commute _ t,Mode.weight,
    mul_pow,mul_pow,mul_pow,Real.sq_sqrt (Mode.mass_pos _).le]

variable [FiniteDimensional ℝ E] [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

theorem rep_zero (v : Test E) (z : Phase E) (hz : 1/4 ≤ |z.1|) : rep v z = 0 :=
  (inside v z hz).self_of_nhds

theorem weighted_rep (b j t : ℤ) (v : Test E) (z : Phase E) :
    rep (times (squareWeight_temp w b j t) v) z =
      (modeAt w z).weight b j t ^ 2 • rep v z := by
  rw [rep_times]
  rcases le_total |z.1| (1/4) with h|h
  · rw [squareWeight_eq w b j t z h]
  · rw [rep_zero v z h,smul_zero,smul_zero]

theorem weighted_mem (b j t : ℤ) (v : Test E) :
    MemLp (fun z => (modeAt w z).weight b j t • rep v z) 2 volume := by
  have eq : (fun z => (modeAt w z).weight b j t • rep v z) =
      fun z => Real.sqrt (squareWeight w b j t z) • rep v z := by
    funext z
    rcases le_total |z.1| (1/4) with h|h
    · rw [squareWeight_eq w b j t z h,Real.sqrt_sq (Mode.weight_pos _ _ _ _).le]
    · rw [rep_zero v z h,smul_zero,smul_zero]
  have meas : AEStronglyMeasurable (fun z => (modeAt w z).weight b j t • rep v z) volume := by
    rw [eq]
    exact ((squareWeight_temp w b j t).1.continuous.sqrt.smul
      (rep v).continuous).aestronglyMeasurable
  have hg := ((rep v).memLp 2 volume).norm.add
    ((rep (times (squareWeight_temp w b j t) v)).memLp 2 volume).norm
  apply hg.mono' meas
  refine Eventually.of_forall fun z => ?_
  simp only [Pi.add_apply,weighted_rep,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ((modeAt w z).weight b j t))]
  rw [← one_add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [abs_of_pos (Mode.weight_pos ..)]
  nlinarith [sq_nonneg ((modeAt w z).weight b j t - 1/2)]

variable (Ψ E) in
def fourier : FourierData (Setting Ψ) (Test E) E E (Phase E) where
  μ := volume
  mode := modeAt
  data _ := {
    toFun := fun v => ⇑(rep v)
    map_zero' := by ext1 z; simp
    map_add' := by intro v u; ext1 z; simp }
  mem w b j t v := weighted_mem w b j t v

theorem pairing_eq (v u : Test E) :
    (fourier E Ψ).pairing w v u = ⟪v,u⟫ := (inner_rep v u).symm

theorem pairing_adj (P : Setting Ψ → Op (Test E)) (v u : Test E) :
    (fourier E Ψ).pairing w (action w (star P) v) u =
      (fourier E Ψ).pairing w v (action w P u) := by
  rw [pairing_eq,pairing_eq,action_adj]

theorem approx : (fourier E Ψ).Approx := by
  apply FourierData.approx_of_square
  intro a b j t v
  exact ⟨times (squareWeight_temp a b j t) v, Eventually.of_forall (weighted_rep a b j t v)⟩

theorem measurable_eta : Measurable fun z => ((fourier E Ψ).mode w z).η :=
  by change Measurable fun z : Phase E => z.2.2; fun_prop

end
end OnePatch.Angular.Calculus.Realization
