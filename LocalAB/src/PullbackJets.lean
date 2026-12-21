import PullbackBounds

/-! Smooth real coefficients composed with an affine rescaling. On every
positive-order derivative a factor of σ is gained. For the zeroth order
this remains true after subtracting the value at the original centre. -/
namespace OnePatch.Physical.Geometry.Pullback
open Concrete Set
open scoped ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Ω D : Set X} {z : Y} {L : X →L[ℝ] Y} {f : Coef Y}
  {n : ℕ} {M C σ : ℝ}

def affine (z : Y) (L : X →L[ℝ] Y) (f : Coef Y) : Coef X :=
  ⟨fun x => f.val (z + L x), (coeff_smooth f).comp (contDiff_const.add L.contDiff)⟩

def ofReal {g : Y → ℝ} (hg : ContDiff ℝ ∞ g) : Coef Y :=
  ⟨fun y => (g y : ℂ), hg.continuousLinearMap_comp Complex.ofRealCLM⟩

theorem affine_real (z : Y) (L : X →L[ℝ] Y) {g : Y → ℝ} (hg : ContDiff ℝ ∞ g) :
    Normal.conjugate (affine z L (ofReal hg)) = affine z L (ofReal hg) :=
  Subtype.ext (funext (fun x => Complex.conj_ofReal (g (z+L x))))

theorem dc_affine (z : Y) (L : X →L[ℝ] Y) (f : Coef Y) (v : X) :
    dc v (affine z L f) = affine z L (dc (L v) f) := by
  apply Subtype.ext
  funext x
  have he : HasFDerivAt (fun t => z + L t) L x := L.hasFDerivAt.const_add z
  have hd := ((diff_of_smooth (coeff_smooth f) (z + L x)).hasFDerivAt).comp x he
  change fderiv ℝ (f.val ∘ (fun t => z + L t)) x v = _
  rw [hd.fderiv]
  rfl

structure Scale (Ω D : Set X) (z : Y) (L : X →L[ℝ] Y) (C σ : ℝ) : Prop where
  cap : 1 ≤ C
  pos : 0 ≤ σ
  small : σ ≤ 1
  base : ∀ x ∈ Ω, ‖z + L x‖ ≤ C * σ
  deriv : ∀ v ∈ D, ‖L v‖ ≤ C * σ

namespace Scale
variable (p : Scale Ω D z L C σ)
include p

theorem inside {x : X} (hx : x ∈ Ω) : ‖z + L x‖ ≤ C :=
  (p.base x hx).trans (mul_le_of_le_one_right (zero_le_one.trans p.cap) p.small)

theorem jet (h : Bounds f C n M) :
    Jet Ω D n (affine z L f) (C^n*M) := by
  have hc := zero_le_one.trans p.cap
  induction n generalizing f M with
  | zero =>
    rw [pow_zero,one_mul]
    exact Jet.of_zero h.pos (fun _ hx => h.value (p.inside hx))
  | succ n ih =>
    refine Jet.of_succ (mul_nonneg (pow_nonneg hc _) h.pos) (fun x hx =>
      (h.value (p.inside hx)).trans (le_mul_of_one_le_left h.pos (one_le_pow₀ p.cap))) ?_
    intro v hv
    rw [dc_affine,pow_succ,mul_assoc]
    exact (ih (h.step (L v))).mono (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ((p.deriv v hv).trans
        (mul_le_of_le_one_right hc p.small)) h.pos) (pow_nonneg hc _))

theorem centred (h : Bounds f C (n+1) M) :
    Jet Ω D (n+1) (affine z L f - (f.val 0) • (1:Coef X)) (C^(n+1)*M*σ) := by
  have hc := zero_le_one.trans p.cap
  have hσ := p.pos
  have hm := h.pos
  refine Jet.of_succ (by positivity) ?_ ?_
  · intro x hx
    change ‖f.val (z + L x) - f.val 0 * 1‖ ≤ _
    rw [mul_one]
    refine (h.diff (p.inside hx)).trans ((mul_le_mul_of_nonneg_left (p.base x hx) hm).trans ?_)
    rw [pow_succ]
    linarith only [le_mul_of_one_le_left (show 0 ≤ M*(C*σ) by positivity) (one_le_pow₀ (n := n) p.cap)]
  · intro v hv
    rw [map_sub,map_smul,dc_one,smul_zero,sub_zero,dc_affine]
    apply (p.jet (h.step (L v))).mono
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (p.deriv v hv) hm) (pow_nonneg hc n)).trans_eq (by ring)

theorem vanishing (h : Bounds f C (n+1) M) (h₀ : f.val 0 = 0) :
    Jet Ω D (n+1) (affine z L f) (C^(n+1)*M*σ) := by
  simpa only [h₀,zero_smul,sub_zero] using p.centred h

end Scale
end
end OnePatch.Physical.Geometry.Pullback
