import ScaleWeightPrincipal
import AngularSpraySplit

namespace OnePatch.Angular.Calculus
open MeasureTheory Filter
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000

variable {Ω D E X R : Type*} [Ring R] [NormedAddCommGroup D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace X]

def symbolAlong (N : ℕ) (s κ t : ℝ) (η ξ : E) (r : ℝ) : ℝ :=
  let y := η - r • ξ
  let b := slopeB s (t+r) y
  let hb := Real.exp ((t+r)^2) * (2*(t+r)*‖y‖^2 - 2*⟪y,ξ⟫)
  (-(M N κ b * hb * b⁻¹))

theorem symbolAlong_eq (N : ℕ) {s κ : ℝ} (hs : 0 < s) (hk : 0 ≤ κ) (t : ℝ) (η ξ : E) (r : ℝ) :
    symbolAlong N s κ t η ξ r =
    -deriv (fun u => Real.log (W N κ (B s t η ξ u))) r := by
  rw [(logW_hasDerivAt N hk (B_pos s t η ξ hs)
    (B_hasDerivAt s t η ξ r).differentiableAt).deriv, (B_hasDerivAt s t η ξ r).deriv]
  unfold symbolAlong
  simp only [inner_sub_left, real_inner_smul_left,real_inner_self_eq_norm_sq]
  unfold B slopeB
  ring

/-- Data of the Fourier transform along (t+r,ξ,η-rξ). The symmetric
multiplier need only have its asserted symbol near r=0 for each mode. -/
structure Flow (F : FourierData Ω D E E X) (act : Ω → R →+* AddMonoid.End D)
    (w : Ω) (Y S : R) where
  N : ℕ
  s : ℝ
  κ : ℝ
  hs : 0 < s
  hk : 0 ≤ κ
  params : ∀ z, (F.mode w z).N = N ∧ (F.mode w z).s = s ∧ (F.mode w z).κ = κ
  curve : D → X → ℝ → ℂ
  origin : ∀ v z, curve v z 0 = F.data w v z
  move : ∀ v z, HasDerivAt (curve v z) (F.data w (act w Y v) z) 0
  mult : ∀ v z, ∀ᶠ r in nhds (0:ℝ),
    curve (act w S v) z r = symbolAlong N s κ (F.mode w z).time
      (F.mode w z).η (F.mode w z).ξ r • curve v z r

namespace Flow
variable {F : FourierData Ω D E E X} {act : Ω → R →+* AddMonoid.End D}
    {w : Ω} {Y S : R} (h : Flow F act w Y S)

def spec (v e : D) : Spectrum X E ℂ where
  N := h.N
  κ := h.κ
  s := h.s
  t z := (F.mode w z).time
  η z := (F.mode w z).η
  ξ z := (F.mode w z).ξ
  curve := h.curve v
  residual := F.data w e
  hk := h.hk
  hs := h.hs
  ht z := (F.mode w z).window
  hv z := (h.move v z).differentiableAt

theorem sym (v e : D) (z : X) :
    h.curve (act w S v) z =ᶠ[nhds 0]
      fun r => -deriv ((h.spec v e).logw z) r • h.curve v z r := by
  filter_upwards [h.mult v z] with r hr
  rw [hr,symbolAlong_eq _ h.hs h.hk]
  rfl

theorem comm (v e : D) (z : X) :
    F.data w (act w (bracket S Y) v) z =
      (-deriv ((h.spec v e).logw z) 0) • deriv (h.curve v z) 0 -
      deriv (fun r => (-deriv ((h.spec v e).logw z) r) • h.curve v z r) 0 := by
  rw [bracket,map_sub,map_mul,map_mul]
  change F.data w (act w S (act w Y v) - act w Y (act w S v)) z = _
  rw [map_sub, Pi.sub_apply, ← h.origin (act w S (act w Y v)), (h.sym (act w Y v) e z).eq_of_nhds,
    ← (h.move (act w S v) z).deriv, (h.sym v e z).deriv_eq, (h.move v z).deriv]
  rw [h.origin]
  rfl

end Flow

end
end OnePatch.Angular.Calculus
