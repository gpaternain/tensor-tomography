import LocalCurvature
import OrderedAdjoint

/-! A smooth extension need only satisfy the holomorphic phase equation
inside the cell. This transfers real-part and mixed-Hessian identities
from the open cell to its compactly supported tests. -/
namespace OnePatch.Physical
open Concrete MeasureTheory Curvature Complex
open scoped ComplexConjugate
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] {μ : Measure X} {Ω : Set X}
  [DecidableEq ι] {a : Coordinates ι (mult μ Ω)}

structure Straight (a : Coordinates ι (mult μ Ω)) : Prop where
  real : ∀ i, ∃ u, a.U i = coord μ Ω u
  imag : ∀ i, ∃ v, a.V i = coord μ Ω v

def HolSlope (a : Coordinates ι (mult μ Ω)) (F : Coef X) : Prop :=
  ∀ i, vanishesOn Ω ((a.bar i).d F)

variable {f g : Coef X}

omit [MeasurableSpace X] in
theorem dc_zero_on (ho : IsOpen Ω) (hf : vanishesOn Ω f) (v : X) :
    vanishesOn Ω (dc v f) := by
  intro x hx
  have he : f.val =ᶠ[nhds x] (fun _ => (0:ℂ)) :=
    Filter.eventuallyEq_of_mem (ho.mem_nhds hx) (fun y hy => hf y hy)
  change fderiv ℝ f.val x v = 0
  rw [he.fderiv_eq, fderiv_const_apply]
  rfl

theorem bar_zero_on (ha : Straight a) (ho : IsOpen Ω) (hf : vanishesOn Ω f) (j : ι) :
    vanishesOn Ω ((a.bar j).d f) := by
  obtain ⟨u,hu⟩ := ha.real j
  obtain ⟨v,hv⟩ := ha.imag j
  rw [Coordinates.bar, hu, hv]
  intro x hx
  change (1/2:ℂ)*(dc u f).val x + (I/2)*(dc v f).val x = 0
  rw [dc_zero_on ho hf u x hx, dc_zero_on ho hf v x hx, mul_zero, mul_zero, add_zero]

theorem hol_zero_on (ha : Straight a) (ho : IsOpen Ω) (hf : vanishesOn Ω f) (j : ι) :
    vanishesOn Ω ((a.hol j).d f) := by
  obtain ⟨u,hu⟩ := ha.real j
  obtain ⟨v,hv⟩ := ha.imag j
  rw [Coordinates.hol, hu, hv]
  intro x hx
  change (1/2:ℂ)*(dc u f).val x + (-I/2)*(dc v f).val x = 0
  rw [dc_zero_on ho hf u x hx, dc_zero_on ho hf v x hx, mul_zero, mul_zero, add_zero]

omit [MeasurableSpace X] in
theorem dc_conjugate (u x : X) (f : Coef X) :
    (dc u (Normal.conjugate f)).val x = conj ((dc u f).val x) := by
  have h := conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
    (diff_of_smooth (coeff_smooth f) x).hasFDerivAt
  change fderiv ℝ (conjCLE.toContinuousLinearMap ∘ f.val) x u = _
  rw [h.fderiv]
  rfl

theorem hol_conjugate (ha : Straight a) (f : Coef X) (j : ι) (x : X) :
    ((a.hol j).d (Normal.conjugate f)).val x = conj (((a.bar j).d f).val x) := by
  obtain ⟨u,hu⟩ := ha.real j
  obtain ⟨v,hv⟩ := ha.imag j
  rw [Coordinates.hol, Coordinates.bar, hu, hv]
  change (1/2:ℂ)*(dc u (Normal.conjugate f)).val x + (-I/2)*(dc v (Normal.conjugate f)).val x =
    conj ((1/2:ℂ)*(dc u f).val x + (I/2)*(dc v f).val x)
  simp only [dc_conjugate,map_add,map_mul,map_div₀,map_one,map_ofNat,conj_I]

theorem pluri_real (ha : Straight a) (ho : IsOpen Ω) (hf : HolSlope a f)
    (hg : ∀ x ∈ Ω, g.val x = (f.val x).re) : PluriOn a g := by
  have eq : vanishesOn Ω (g - (1/2:ℂ) • (f + Normal.conjugate f) : Coef X) := by
    intro x hx
    change g.val x - (1/2:ℂ)*(f.val x + conj (f.val x)) = 0
    rw [hg x hx, add_conj, ofReal_mul, ofReal_ofNat]
    ring
  intro k j x hx
  have hF := hol_zero_on ha ho (hf k) j x hx
  have hG := bar_zero_on ha ho (f := (a.hol j).d (Normal.conjugate f))
    (fun y hy => by rw [hol_conjugate ha, hf j y hy, map_zero]) k x hx
  have he := bar_zero_on ha ho (hol_zero_on ha ho eq j) k x hx
  rw [map_sub, map_smul, map_add, map_sub, map_smul, map_add, (a.compatible k j).1 f] at he
  change ((a.bar k).d ((a.hol j).d g)).val x - (1/2:ℂ) *
    (((a.hol j).d ((a.bar k).d f)).val x +
      ((a.bar k).d ((a.hol j).d (Normal.conjugate f))).val x) = 0 at he
  rwa [hF,hG,add_zero,mul_zero,sub_zero] at he

end
end OnePatch.Physical
