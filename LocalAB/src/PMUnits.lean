import MDInner
import MRSupport

/-! Scalar multiplication on the physical representatives of the test domain.
Pointwise existence suffices for linearity and symmetry on that domain. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Real
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6400

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*}


def PreservesPhysical (a : ℝ × E → E → ℝ) : Prop :=
  ∀ v : Test E, ∃ z : Test E, ∀ y q, physical z y q = (a y q : ℂ) * physical v y q

section One
variable {a : ℝ × E → E → ℝ}

theorem PreservesPhysical.operator (ha : PreservesPhysical a) :
    ∃ P : Op (Test E), ∀ v : Test E, ∀ y q,
      physical (applyOp P v) y q = (a y q : ℂ) * physical v y q := by
  choose f hf using ha
  have hadd (u v : Test E) : f (u+v) = f u + f v := by
    apply physical_injective
    funext y q
    rw [hf,physical_add,physical_add,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,
      hf,hf,mul_add]
  have hsmul (r : ℝ) (v : Test E) : f (r • v) = r • f v := by
    apply physical_injective
    funext y q
    simp only [hf,physical_smul,Pi.smul_apply,Complex.real_smul]
    exact mul_left_comm _ _ _
  let L : Module.End ℝ (Test E) := ⟨⟨f,hadd⟩,hsmul⟩
  have hsym (v u : Test E) : ⟪L v,u⟫ = ⟪v,L u⟫ := by
    change ⟪f v,u⟫ = ⟪v,f u⟫
    apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    rw [physical_inner,physical_inner]
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    rw [hf,hf,← Complex.real_smul,← Complex.real_smul,
      real_inner_smul_left,real_inner_smul_right]
  exact ⟨bundle L L hsym,hf⟩
end One

section Families
variable {a b p : Setting Ψ → ℝ × E → E → ℝ}
  {P Q : Family E Ψ} {U : (Family E Ψ)ˣ}

theorem scalar_family (ha : ∀ w, PreservesPhysical (a w)) :
    ∃ Q : Family E Ψ, ∀ w, ScalarAction w Q (a w) := by
  choose Q hQ using fun w => (ha w).operator
  exact ⟨Q,hQ⟩

theorem ScalarAction.unique (hP : ∀ w, ScalarAction w P (a w))
    (hQ : ∀ w, ScalarAction w Q (a w)) : P = Q := by
  apply action_ext
  intro w v
  apply physical_injective
  funext y q
  rw [hP w,hQ w]

theorem ScalarAction.symmetric (hP : ∀ w, ScalarAction w P (a w)) : star P = P :=
  physical_symmetric fun w => ⟨a w,hP w⟩

theorem ScalarAction.commute (hP : ∀ w, ScalarAction w P (a w))
    (hQ : ∀ w, ScalarAction w Q (b w)) : P * Q = Q * P := by
  apply action_ext
  intro w v
  apply physical_injective
  funext y q
  change physical (action w P (action w Q v)) y q =
    physical (action w Q (action w P v)) y q
  rw [hP w,hQ w,hQ w,hP w,mul_left_comm]

theorem ScalarAction.inverse_pair (hP : ∀ w, ScalarAction w P (a w))
    (hQ : ∀ w, ScalarAction w Q (b w)) (hab : ∀ w y q, a w y q * b w y q = 1) :
    P * Q = 1 := by
  apply action_ext
  intro w v
  apply physical_injective
  funext y q
  change physical (action w P (action w Q v)) y q = physical v y q
  rw [hP w,hQ w,← mul_assoc,← Complex.ofReal_mul,hab,Complex.ofReal_one,one_mul]

theorem scalar_unit (ha : ∀ w, PreservesPhysical (a w)) (hb : ∀ w, PreservesPhysical (b w))
    (hab : ∀ w y q, a w y q * b w y q = 1) :
    ∃ U : (Family E Ψ)ˣ, (∀ w, ScalarAction w U.val (a w)) ∧
      ∀ w, ScalarAction w U.inv (b w) := by
  obtain ⟨P,hP⟩ := scalar_family ha
  obtain ⟨Q,hQ⟩ := scalar_family hb
  have h := ScalarAction.inverse_pair hP hQ hab
  exact ⟨⟨P,Q,h,(ScalarAction.commute hQ hP).trans h⟩,hP,hQ⟩

theorem exponential_unit (hp : ∀ w, PreservesPhysical (fun y q => exp (w.N * p w y q)))
    (hn : ∀ w, PreservesPhysical (fun y q => exp (-(w.N * p w y q)))) :
    ∃ U : (Family E Ψ)ˣ, ∀ w, Multiplies w U (p w) := by
  obtain ⟨U,hU,_⟩ := scalar_unit
    (a := fun w y q => exp (w.N * p w y q))
    (b := fun w y q => exp (-(w.N * p w y q)))
    hp hn (by intro w y q; rw [← Real.exp_add,add_neg_cancel,Real.exp_zero])
  exact ⟨U,hU⟩

theorem ScalarAction.commute_weight (ha : ∀ w, ScalarAction w Q (a w))
    (hp : ∀ w, Multiplies w U (p w)) : Q * ↑U = ↑U * Q :=
  ScalarAction.commute (b := fun w y q => exp (w.N * p w y q)) ha hp

theorem Multiplies.commute_weight {V : (Family E Ψ)ˣ}
    (hp : ∀ w, Multiplies w U (p w)) (ha : ∀ w, Multiplies w V (a w)) :
    (↑U : Family E Ψ) * ↑V = ↑V * ↑U :=
  ScalarAction.commute_weight (a := fun w y q => exp (w.N * p w y q)) hp ha

end Families

variable {w : Setting Ψ} {U : (Family E Ψ)ˣ} {p : ℝ × E → E → ℝ}

theorem Multiplies.inverse (h : Multiplies w U p) : Multiplies w U⁻¹ (-p) := by
  intro v y q
  have h' := h (action w U.inv v) y q
  have hu : action w U.val (action w U.inv v) = v := by
    change action w (U.val * U.inv) v = _
    rw [U.val_inv]
    rfl
  rw [hu,OnePatch.Packets.attenuate] at h'
  change physical (action w U.inv v) y q =
    (exp (w.N * -p y q) : ℂ) * physical v y q
  rw [h',← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,mul_neg,neg_add_cancel,
    Real.exp_zero,Complex.ofReal_one,one_mul]

end
end OnePatch.Angular.Calculus.Realization
