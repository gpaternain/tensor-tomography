import RQuotients
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function ProductRule SymbolAction
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6400
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*}


/-- Complex-valued multipliers, including the Fourier phases of the directions. -/
def PointSymbol (P : Family E Ψ) (w : Setting Ψ) (z : Phase E) (a : ℂ) : Prop :=
  ∀ v : Test E, rep (action w P v) z = a * rep v z

namespace PointSymbol
variable {P Q : Family E Ψ} {w : Setting Ψ} {z : Phase E} {a b : ℂ}

theorem add (h : PointSymbol P w z a) (k : PointSymbol Q w z b) :
    PointSymbol (P+Q) w z (a+b) := by
  intro v
  change rep (action w P v + action w Q v) z = _
  rw [map_add,SchwartzMap.add_apply,h v,k v,add_mul]

theorem mul (h : PointSymbol P w z a) (k : PointSymbol Q w z b) :
    PointSymbol (P*Q) w z (a*b) := by
  intro v
  change rep (action w P (action w Q v)) z = _
  rw [h _,k v,mul_assoc]

theorem congr (h : PointSymbol P w z a) (e : a = b) : PointSymbol P w z b :=
  e ▸ h

theorem real {f : Setting Ψ → Phase E → ℝ} (h : Acts P f) :
    PointSymbol P w z (f w z : ℂ) := by
  intro v
  rw [h w v z,Complex.real_smul]

end PointSymbol

def ratioScalarAt (w : Setting Ψ) (z : Phase E) := scalarRational w.N (gap w) (bb w z)

theorem orig_logs :
    Acts (orig E Ψ).l₁ (fun w z => (ratioScalarAt w z).l₁) ∧
    Acts (orig E Ψ).l₂ (fun w z => (ratioScalarAt w z).l₂) ∧
    Acts (orig E Ψ).l₃ (fun w z => (ratioScalarAt w z).l₃) := by
  have m : Acts (orig E Ψ).m (fun w z => (ratioScalarAt w z).m) := mass_acts
  have u : Acts (orig E Ψ).u (fun w z => (ratioScalarAt w z).u) := by
    apply (num_acts.mul T_inv_acts).congr
    intro w z
    exact (div_eq_mul_inv _ _).symm
  have b : Acts (orig E Ψ).b (fun w z => (ratioScalarAt w z).b) := B_inv_acts
  have t : Acts (orig E Ψ).t (fun w z => (ratioScalarAt w z).t) := T_inv_acts
  have c := ((((m.mul b).mul b).mul b).add
    (((u.mul t).mul b).mul b)).add (((u.mul t).mul t).mul b)
  exact ⟨m.mul b,(((m.mul b).mul b).add ((u.mul t).mul b)).neg,c.add c⟩

/-- The first and second derivatives of the denominator with their Fourier phases. -/
def sprayD (i : E) : Family E Ψ :=
  (expOp E Ψ + expOp E Ψ) * freqDir ((innerSL ℝ i).comp etaProj)

def sprayDD (i j : E) : Family E Ψ :=
  -(expOp E Ψ * constantFamily (fun _ => 2 * ⟪i,j⟫))

theorem sprayD_symbol (w : Setting Ψ) {t : ℝ} (ht : |t| ≤ 1/4) (x y i : E) :
    PointSymbol (sprayD i) w (t,x,y) (Complex.I * (slopeD t y i : ℂ)) := by
  intro v
  change rep (action w (expOp E Ψ + expOp E Ψ)
    (action w (freqDir ((innerSL ℝ i).comp etaProj)) v)) (t,x,y) = _
  rw [(exp_acts.add exp_acts) w _ _,freqDir_apply]
  change (timeFactor t + timeFactor t) • (⟪i,y⟫ • (Complex.I * rep v (t,x,y))) = _
  rw [real_inner_comm y i,timeFactor_eq ht,slopeD,Complex.real_smul,Complex.real_smul]
  push_cast
  ring

theorem sprayDD_symbol (w : Setting Ψ) {t : ℝ} (ht : |t| ≤ 1/4) (x y i j : E) :
    PointSymbol (sprayDD i j) w (t,x,y) (Complex.I^2 * (slopeDD t i j : ℂ)) := by
  apply (PointSymbol.real (exp_acts.mul (constant_acts (fun _ => 2 * ⟪i,j⟫))).neg).congr
  dsimp only
  rw [timeFactor_eq ht,Complex.I_sq,neg_one_mul,slopeDD,Complex.ofReal_neg]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem ratioScalarAt_eq (w : Setting Ψ) {t : ℝ} (ht : |t| ≤ 1/4) (x y : E) :
    ratioScalarAt w (t,x,y) = slopeR w.N (gap w) (s w) t y := by
  simp only [ratioScalarAt,bb,timeFactor_eq ht,slopeR,slopeB]

end
end OnePatch.Angular.Calculus.Realization
