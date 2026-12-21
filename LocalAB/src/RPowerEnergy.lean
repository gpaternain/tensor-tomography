import RPowerIdentity
import RPowerSpectral

/-! Conjugated denominator coercivity directly on the slab domain. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5200

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
variable {Ψ : ℝ → Type*}


structure Separator (U : (Family E Ψ)ˣ) (w : Setting Ψ) : Prop where
  comm : expOp E Ψ * ↑U = ↑U * expOp E Ψ
  sym : ∀ i : Index E, star (shiftDir U i) = shiftDir U i
  small : ∀ v, 4 * (∑ i : Index E, ‖action w (shiftDir U i) v‖^2) ≤ s w ^ 2 * ‖v‖^2

variable {U : (Family E Ψ)ˣ} {w : Setting Ψ} (h : Separator U w)
include h

theorem Separator.form_lap (I : Finset (Index E)) (v : Test E) :
    let A := expOp E Ψ
    let q := dirs etaProj (E := E) (Ψ := Ψ)
    ⟪action w (conjugate U (A * Denominator.lap I q)) v,v⟫ =
      ⟪action w (A * Denominator.lap I q) v,v⟫ +
      ∑ i ∈ I, ⟪action w A (action w (shiftDir U i) v),action w (shiftDir U i) v⟫ := by
  intro A q
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp [Denominator.lap]
  | @insert i I hi ih =>
    have hh : Denominator.lap (insert i I) q = q i * q i + Denominator.lap I q :=
      Finset.sum_insert hi
    rw [hh,mul_add,map_add,Finset.sum_insert hi]
    have he : conjugate U (A * (q i * q i)) = A*((q i + shiftDir U i)*(q i + shiftDir U i)) := by
      rw [map_mul,map_mul,fix U A h.comm]
      dsimp only [q,shiftDir]
      rw [add_sub_cancel]
    rw [he]
    change ⟪action w (A*((q i + shiftDir U i)*(q i + shiftDir U i))) v +
      action w (conjugate U (A * Denominator.lap I q)) v,v⟫ =
      ⟪action w (A*(q i * q i)) v + action w (A * Denominator.lap I q) v,v⟫ + _
    have hs : star (q i) = -q i := freqDir_skew _
    rw [inner_add_left,inner_add_left,ih]
    have ht := square_shift w v hs (h.sym i) (exp_dir_comm i) (shift_comm U h.comm i)
    change ⟪action w (A*((q i + shiftDir U i)*(q i + shiftDir U i))) v,v⟫ =
      ⟪action w (A*(q i * q i)) v,v⟫ +
      ⟪action w A (action w (shiftDir U i) v),action w (shiftDir U i) v⟫ at ht
    rw [ht]
    ring

theorem Separator.form (v : Test E) :
    ⟪action w (conjugate U (baseB E Ψ)) v,v⟫ =
      ⟪action w (baseB E Ψ) v,v⟫ -
        ∑ i : Index E, ⟪action w (expOp E Ψ) (action w (shiftDir U i) v),
          action w (shiftDir U i) v⟫ := by
  let S : Family E Ψ := constantFamily (fun w => s w ^ 2)
  let T : Family E Ψ := expOp E Ψ * Denominator.lap Finset.univ (dirs etaProj)
  have he : baseB E Ψ = S - T := rfl
  have hs : conjugate U S = S := fix U _ ((constant_acts _).central _)
  rw [he,map_sub,hs]
  change ⟪action w S v - action w (conjugate U T) v,v⟫ =
    ⟪action w S v - action w T v,v⟫ - _
  rw [inner_sub_left,inner_sub_left]
  have ht := h.form_lap Finset.univ v
  change ⟪action w (conjugate U T) v,v⟫ = ⟪action w T v,v⟫ + _ at ht
  rw [ht]
  ring

theorem Separator.coercive (v : Test E) :
    s w ^ 2 * ‖v‖^2 / 2 ≤ ⟪action w (conjugate U (baseB E Ψ)) v,v⟫ := by
  rw [h.form]
  have t := Finset.sum_le_sum (s := Finset.univ)
    (fun (i : Index E) _ => exp_energy_upper w (action w (shiftDir U i) v))
  rw [← Finset.mul_sum] at t
  linarith only [t,h.small v,baseB_energy_lower w v]

end
end OnePatch.Angular.Calculus.Realization
