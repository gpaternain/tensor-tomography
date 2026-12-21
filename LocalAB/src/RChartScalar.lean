import RChartScale
import WideInput

/-! The coordinate functions of the physical box, including the real and
imaginary slopes, as smooth multipliers with exact derivative identities. -/
namespace OnePatch.Physical.Geometry.Contour.BoxFrame
open Recenter Boxes Concrete Set Metric MeasureTheory
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 160000

variable {V ι X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

def scalar (L : X →L[ℝ] ℝ) : Coef X := Pullback.ofReal L.contDiff

theorem real (L : X →L[ℝ] ℝ) : Normal.conjugate (scalar L) = scalar L :=
  Subtype.ext (funext (fun x => Complex.conj_ofReal (L x)))

theorem deriv (L : X →L[ℝ] ℝ) (v : X) :
    dc v (scalar L) = (L v : ℂ) • (1 : Coef X) := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (Complex.ofRealCLM.comp L) x v = (L v : ℂ) * 1
  rw [ContinuousLinearMap.fderiv,mul_one]
  rfl

theorem zero {L : X →L[ℝ] ℝ} {v : X} (h : L v = 0) :
    dc v (scalar L) = 0 := by simp [deriv,h]

theorem one {L : X →L[ℝ] ℝ} {v : X} (h : L v = 1) :
    dc v (scalar L) = 1 := by simp [deriv,h]

theorem jet {Ω D : Set X} (hb : ∀ x ∈ Ω, ‖x‖ ≤ 2) (hd : ∀ x ∈ D, ‖x‖ ≤ 1)
    {L : X →L[ℝ] ℝ} (h : ∀ x, ‖L x‖ ≤ ‖x‖) (n : ℕ) :
    Jet Ω D n (scalar L) 2 := by
  have hs : sizeOn Ω (scalar L) 2 := by
    intro x hx
    change ‖(L x : ℂ)‖ ≤ _
    rw [Complex.norm_real]
    exact (h x).trans (hb x hx)
  cases n with
  | zero => exact Jet.of_zero (by norm_num) hs
  | succ n =>
    apply Jet.of_succ (by norm_num) hs
    intro v hv
    rw [deriv]
    apply ((Jet.one Ω D n).scale _).mono
    rw [mul_one,Complex.norm_real]
    exact (h v).trans ((hd v hv).trans (by norm_num))

def S : Phase V →L[ℝ] ℝ where
  toFun x := x.1.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

def Y : Phase V →L[ℝ] ℝ where
  toFun x := x.1.2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

def R : Phase V →L[ℝ] ℝ where
  toFun x := x.1.2.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

def start (V : Type) [Zero V] : Phase V := ((1,0,0,0,0),0)
def imag (E : ι → V) (k : ι) : Phase V := (0,E k)

variable [FiniteDimensional ℝ V]

def card (e : V →ₗ[ℝ] (ι → ℝ)) (k : ι) : V →L[ℝ] ℝ :=
  ((LinearMap.proj k).comp e).toContinuousLinearMap

def Z (e : V →ₗ[ℝ] (ι → ℝ)) (k : ι) : Phase V →L[ℝ] ℝ :=
  (card e k).comp
    ({ toFun := fun x : Phase V => x.1.2.2.1
       map_add' := by intros; rfl
       map_smul' := by intros; rfl
       cont := by fun_prop } : Phase V →L[ℝ] V)

def U (e : V →ₗ[ℝ] (ι → ℝ)) (k : ι) : Phase V →L[ℝ] ℝ :=
  (card e k).comp
    ({ toFun := fun x : Phase V => x.1.2.2.2.1
       map_add' := by intros; rfl
       map_smul' := by intros; rfl
       cont := by fun_prop } : Phase V →L[ℝ] V)

def B (e : V →ₗ[ℝ] (ι → ℝ)) (k : ι) : Phase V →L[ℝ] ℝ :=
  (card e k).comp (ContinuousLinearMap.snd ℝ (Coord V) V)

variable [Fintype ι] [DecidableEq ι]

structure Ortho (E : ι → V) (e : V →ₗ[ℝ] (ι → ℝ)) : Prop where
  norm : ∀ x, ∑ i, (e x i)^2 = ‖x‖^2
  dual : ∀ k j, e (E k) j = if k = j then 1 else 0
  span : ∀ x, ∑ i, e x i • E i = x

variable {E : ι → V} {e : V →ₗ[ℝ] (ι → ℝ)}

omit [FiniteDimensional ℝ V] in
theorem Ortho.unit (o : Ortho E e) (j : ι) : ‖E j‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [← o.norm]
  simp [o.dual]

omit [FiniteDimensional ℝ V] in
theorem Ortho.contract (o : Ortho E e) (x : V) (j : ι) : ‖e x j‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Real.norm_eq_abs,sq_abs,← o.norm]
  exact Finset.single_le_sum (f := fun k => (e x k)^2) (fun k _ => sq_nonneg _)
    (Finset.mem_univ j)

end
end OnePatch.Physical.Geometry.Contour.BoxFrame
