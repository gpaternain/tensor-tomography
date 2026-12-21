import ScaleWeightOperators
import Mathlib.MeasureTheory.Function.L2Space

/-! Construct duality from the Fourier pairing. The only approximation
needed is that opposite weights approximate each weighted test in L². -/
namespace OnePatch.Angular.Calculus.FourierData
open MeasureTheory Filter Set
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 160000

variable {Ω D E X α : Type*} [AddCommGroup D]
    [NormedAddCommGroup E] [NormedAddCommGroup X] [MeasurableSpace α]
    (F : FourierData Ω D E X α)

def pairing (ω : Ω) (v u : D) : ℝ :=
  ∫ z, ⟪F.data ω v z,F.data ω u z⟫ ∂F.μ

theorem pairing_eq (ω : Ω) (b j t : ℤ) (v u : D) :
    F.pairing ω v u = ⟪F.lift ω b j t v,F.lift ω (-1-b) (-j) (-t) u⟫ := by
  rw [pairing,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(F.mem ω b j t v).coeFn_toLp,
    (F.mem ω (-1-b) (-j) (-t) u).coeFn_toLp] with z h₁ h₂
  change _ = ⟪(F.mem ω b j t v).toLp _ z,(F.mem ω (-1-b) (-j) (-t) u).toLp _ z⟫
  rw [h₁,h₂,real_inner_smul_left,real_inner_smul_right,← mul_assoc,Mode.dual,one_mul]

theorem cauchy (ω : Ω) (b j t : ℤ) (v u : D) :
    |F.pairing ω v u| ≤ ‖F.lift ω b j t v‖ * ‖F.lift ω (-1-b) (-j) (-t) u‖ := by
  rw [F.pairing_eq ω b j t]
  exact abs_real_inner_le_norm _ _

/-- It is enough that the two weighted spaces have the same closure.
Full density in the ambient L² is not required. -/
def Approx : Prop := ∀ ω b j t, -1 ≤ t → t ≤ 1 → ∀ v,
  F.lift ω b j t v ∈ closure (range (F.lift ω (-1-b) (-j) (-t)))

theorem norming (h : F.Approx) (ω : Ω) (b j t : ℤ) (v : D) (r : ℝ)
    (hl : -1 ≤ t) (hr : t ≤ 1) (h₀ : 0 ≤ r)
    (ht : ∀ u, |F.pairing ω v u| ≤ r * ‖F.lift ω (-1-b) (-j) (-t) u‖) :
    ‖F.lift ω b j t v‖ ≤ r := by
  let w := F.lift ω b j t v
  have hs : IsClosed {y : Lp ℂ 2 F.μ | |⟪w,y⟫| ≤ r * ‖y‖} :=
    isClosed_le (continuous_const.inner continuous_id).abs (continuous_const.mul continuous_norm)
  have ha : |⟪w,w⟫| ≤ r * ‖w‖ := by
    apply closure_minimal _ hs (h ω b j t hl hr v)
    rintro _ ⟨u,rfl⟩
    change |⟪F.lift ω b j t v,_⟫| ≤ _
    rw [← F.pairing_eq]
    exact ht u
  rw [real_inner_self_eq_norm_mul_norm,abs_of_nonneg (by positivity)] at ha
  rcases (norm_nonneg w).eq_or_lt with hz | hz
  · exact hz.ge.trans h₀
  exact le_of_mul_le_mul_right ha hz

variable {R : Type*} [Ring R] [StarRing R]
    (along : Filter Ω) (act : Ω → R →+* AddMonoid.End D)
    (size : Ω → ℝ) (small : Tendsto size along (nhds 0)) (pos : ∀ ω, 0 ≤ size ω)

def dual (h : F.Approx)
    (adj : ∀ ω P u v, F.pairing ω (act ω (star P) u) v = F.pairing ω u (act ω P v)) :
    Dual (F.scale along act size small pos) where
  pair := F.pairing
  adj := adj
  cauchy ω b j t u v _ _ := F.cauchy ω b j t u v
  norming := F.norming h

end
end OnePatch.Angular.Calculus.FourierData
