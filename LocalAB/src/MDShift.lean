import MDPhysical
import MRWeight
import MDOperators

/-! Conjugating the slope operator by a physical exponential. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 7000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*}


variable {U : (Family E Ψ)ˣ} {w : Setting Ψ}
  {p : ℝ × E → E → ℝ} {g : ℝ × E → E → E}

theorem Multiplies.commute_exp {p : Setting Ψ → ℝ × E → E → ℝ}
    (hU : ∀ w, Multiplies w U (p w)) : expOp E Ψ * ↑U = ↑U * expOp E Ψ := by
  apply action_ext
  intro w v
  have he (v : Test E) (y : ℝ × E) (q : E) :
      physical (action w (expOp E Ψ) v) y q =
        (timeFactor y.1 : ℂ) * physical v y q := by
    simpa only [pow_one] using physical_exp_pow w v y q 1
  apply physical_injective
  funext y q
  change physical (action w (expOp E Ψ) (action w U.val v)) y q =
    physical (action w U.val (action w (expOp E Ψ) v)) y q
  rw [he,hU w,hU w,attenuate,attenuate,he]
  ring

theorem Multiplies.shift_on_image (hU : Multiplies w U p)
    (hp : ∀ y q, HasFDerivAt (p y) (innerSL ℝ (g y q)) q)
    (i : Index E) (v : Test E) (y : ℝ × E) (q : E) :
    physical (action w (shiftDir U i) (action w U.val v)) y q =
      ((w.N * ⟪g y q,stdOrthonormalBasis ℝ E i⟫ : ℝ):ℂ) *
        physical (action w U.val v) y q := by
  let b := stdOrthonormalBasis ℝ E i
  let d := dirs etaProj i (Ψ := Ψ)
  have hl : HasDerivAt (fun t : ℝ => q + t • b) b 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add q)
  have ht : HasDerivAt (fun t : ℝ => p y (q + t • b)) ⟪g y q,b⟫ 0 :=
    (hp y q).comp_hasDerivAt_of_eq 0 hl (by simp)
  have ha := (((ht.const_mul (w.N:ℝ)).exp).ofReal_comp).mul (physical_direction w i v y q)
  have hd := physical_direction w i (action w U.val v) y q
  simp_rw [hU v y,attenuate] at hd
  have hs := hd.unique ha
  simp only [zero_smul,add_zero,Complex.ofReal_mul] at hs
  have hh : shiftDir U i * U.val = U.val * d - d * U.val := by
    rw [shiftDir,sub_mul,push]
  change physical (action w (shiftDir U i * U.val) v) y q = _
  rw [hh,map_sub]
  change physical (action w U.val (action w d v) - action w d (action w U.val v)) y q = _
  rw [physical_sub,Pi.sub_apply,Pi.sub_apply,hU,hU,attenuate,attenuate,sub_eq_add_neg]
  dsimp only [d,b] at hs ⊢
  rw [hs,Complex.ofReal_mul]
  ring

theorem Multiplies.shift_formula (hU : Multiplies w U p)
    (hp : ∀ y q, HasFDerivAt (p y) (innerSL ℝ (g y q)) q)
    (i : Index E) (v : Test E) (y : ℝ × E) (q : E) :
    physical (action w (shiftDir U i) v) y q =
      ((w.N * ⟪g y q,stdOrthonormalBasis ℝ E i⟫ : ℝ):ℂ) * physical v y q := by
  have he : action w U.val (action w (↑(U⁻¹) : Family E Ψ) v) = v := by
    change action w (U.val * (↑(U⁻¹) : Family E Ψ)) v = v
    rw [Units.mul_inv,map_one]
    rfl
  simpa only [he] using hU.shift_on_image hp i (action w (↑(U⁻¹) : Family E Ψ) v) y q

end
end OnePatch.Angular.Calculus.Realization
