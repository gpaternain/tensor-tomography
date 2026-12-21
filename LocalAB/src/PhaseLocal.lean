import JetBounds
import PhaseData
import FrameData

/-! Reciprocal calculus for smooth local phases. The chosen smooth
extension is irrelevant to any jet in the open cell. -/
namespace OnePatch.Physical.Geometry
open Concrete Set MeasureTheory Complex
open scoped ComplexConjugate ContDiff
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω : Set X} {f g v r S : Coef X}

theorem cell_deriv {t : X} (ho : IsOpen Ω) (he : EqOn f.val g.val Ω) :
    EqOn (dc t f).val (dc t g).val Ω := by
  intro x hx
  exact congrArg (fun l : X →L[ℝ] ℂ => l t)
    ((he.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq (𝕜 := ℝ))

def Reciprocal (Ω : Set X) (f v : Coef X) := ∀ x ∈ Ω, f.val x * v.val x = 1

theorem Reciprocal.value (hv : Reciprocal Ω f v) {x : X} (hx : x ∈ Ω) :
    v.val x = (f.val x)⁻¹ :=
  eq_inv_of_mul_eq_one_right (hv x hx)

theorem Reciprocal.deriv (hv : Reciprocal Ω f v) (ho : IsOpen Ω) (t : X) :
    EqOn (dc t v).val (-(v^2 * dc t f) : Coef X).val Ω := by
  intro x hx
  have h : EqOn (f*v : Coef X).val (1:Coef X).val Ω := hv
  have he := cell_deriv (t := t) ho h hx
  rw [dc_product,dc_one] at he
  change (dc t f).val x * v.val x + f.val x * (dc t v).val x = 0 at he
  change (dc t v).val x = -(v.val x ^ 2 * (dc t f).val x)
  linear_combination (v.val x) * he - (dc t v).val x * hv x hx

theorem reciprocal_exists (hf : ∀ x ∈ Ω, 1/2 ≤ ‖f.val x‖) :
    ∃ v, Reciprocal Ω f v := by
  obtain ⟨F,hF,he⟩ := smooth_reciprocal (by norm_num : (0 : ℝ) < 1/2)
  refine ⟨⟨F ∘ f.val, hF.comp (coeff_smooth f)⟩, ?_⟩
  intro x hx
  change f.val x * F (f.val x) = 1
  rw [he _ (hf x hx)]
  exact mul_inv_cancel₀ (norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le (hf x hx)))

theorem Reciprocal.difference {u : Coef X} (hv : Reciprocal Ω f v) (hu : Reciprocal Ω g u) :
    EqOn (v-u : Coef X).val ((g-f)*v*u : Coef X).val Ω := by
  intro x hx
  change v.val x - u.val x = (g.val x - f.val x) * v.val x * u.val x
  linear_combination u.val x * hv x hx - v.val x * hu x hx

theorem Reciprocal.lower (hv : Reciprocal Ω f v) {x : X} (hx : x ∈ Ω)
    (h : 1/2 ≤ ‖f.val x‖) : ‖v.val x‖ ≤ 2 := by
  rw [hv.value hx,norm_inv]
  have hp := (by norm_num : (0:ℝ) < 1/2).trans_le h
  rw [inv_le_iff_one_le_mul₀ hp]
  linarith only [h]

variable {D : Set X} {n : ℕ} {K M σ : ℝ}

theorem Jet.congr (hf : Jet Ω D n f K) (ho : IsOpen Ω) (he : EqOn f.val g.val Ω) :
    Jet Ω D n g K := by
  induction n generalizing f g with
  | zero =>
    exact Jet.of_zero hf.pos (fun x hx => by rw [← he hx]; exact hf.size x hx)
  | succ n ih =>
    apply Jet.of_succ hf.pos (fun x hx => by rw [← he hx]; exact hf.size x hx)
    intro t ht
    exact ih (hf.deriv ht) (cell_deriv ho he)

end
end OnePatch.Physical.Geometry
