import CRAction
import AllRadial

namespace OnePatch.Concrete
open MeasureTheory Curvature Cutoff Residual
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {Ω Λ : Set X} {s : Form X ι} {h A L K δ m r d N lam : ℝ}
    {φ χ P : Coef X} {n : ℕ} {k : Test μ Λ} {β : ι → X}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

def holOn (s : Form X ι) (β : ι → X) (χ : Coef X) (k : Test μ Λ) : Prop :=
  ∀ j, ∀ x ∈ Function.support χ.val, ((bar μ Λ (s.U j) (β j)).op k).val x = 0

omit [Fintype ι] in
theorem cr_transform (ha : A = h*L) (he : holOn s β χ k) :
    ∀ j, mult μ Λ χ (crOp s β μ Λ h A φ j (mult μ Λ (weight L φ) k)) = 0 := by
  intro j
  refine CR.transform (X := bar μ Λ (s.U j) (β j)) (M := mult μ Λ)
    (cr_weight μ Λ (s.U j) (β j) φ ha) ?_
  apply Subtype.ext
  funext x
  change χ.val x * ((bar μ Λ (s.U j) (β j)).op k).val x = 0
  by_cases h0 : χ.val x = 0
  · exact mul_eq_zero_of_left h0 _
  · exact mul_eq_zero_of_right _ (he j x h0)

def crLoss (ι : Type*) [Fintype ι] (n : ℕ) (K δ r d : ℝ) :=
  crConstant ι n K δ * (RadialFactor n r d + δ⁻¹)

set_option maxHeartbeats 900000 in
theorem cr_normalized (e : Ω ⊆ Λ) (hχ : tsupport χ.val ⊆ Ω)
    (ha : A = h*L) (he : holOn s β χ k) (hp : CRProfile s β Λ P χ n (K/(δ*A)))
    (hh : 0 < h) (hs : h ≤ r) (ht : h ≤ 1) (hd : 0 ≤ d) (hm : 0 ≤ m)
    (hk : 0 ≤ K) (ha' : 0 < A) (hδ : 0 < δ)
    (hN : 0 < N) (hlo : m * Real.exp (-lam*L) ≤ N)
    (hw : Window H (mult μ Λ P) (coord μ Λ s.T)
      (mult μ Λ (weight L φ) k) n h r d (m * Real.exp (-5*lam*L)))
    (hz : ∀ i, ‖mult μ Λ P (D (coord μ Λ (s.Z i)) h (mult μ Λ (weight L φ) k))‖ ≤
      δ⁻¹ * (m*Real.exp (-5*lam*L))) :
    crError s β h A φ n (localized φ χ hχ L k) / N ≤
      crLoss ι n K δ r d * (h/A) * Real.exp (-4*lam*L) := by
  have hb : 0 ≤ m * Real.exp (-5*lam*L) := by positivity
  have hf := radial_nonneg n r d
  let b := (RadialFactor n r d + δ⁻¹) * (m * Real.exp (-5*lam*L))
  have h₁ : RadialFactor n r d * (m * Real.exp (-5*lam*L)) ≤ b :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hb
  have h₂ : δ⁻¹ * (m * Real.exp (-5*lam*L)) ≤ b :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hf) hb
  have hu := cr_local β (mult μ Λ (weight L φ) k) (cr_transform ha he) hp hh ht hk
    (show 0 ≤ b by unfold b; positivity) ha' hδ
    (fun i hi => (all_controls hw hh hs hd hb i hi).trans h₁) (fun i => (hz i).trans h₂)
  rw [cr_extend β e,extend_local e hχ k,← Module.End.mul_apply,← map_mul,
    mul_comm (weight L φ) χ,map_mul,Module.End.mul_apply]
  apply Collars.normalize_error hN hlo
  · unfold crLoss crConstant
    positivity
  · exact hu.trans_eq (by unfold crLoss b; ring)

end
end OnePatch.Concrete
