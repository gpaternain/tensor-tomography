import RWeights
import RatioScalarDenom

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*}
variable (E Ψ) in
abbrev Family := Setting Ψ → Op (Test E)
variable {P Q : Family E Ψ} {a b : Setting Ψ → Phase E → ℝ}

def Acts (P : Family E Ψ) (a : Setting Ψ → Phase E → ℝ) : Prop :=
  ∀ w v z, rep (action w P v) z = a w z • rep v z

theorem Acts.ext (ha : Acts P a) (hb : Acts Q a) : P = Q :=
  action_ext fun w v => test_ext fun z => (ha w v z).trans (hb w v z).symm

theorem Acts.congr (ha : Acts P a) (h : ∀ w z, a w z = b w z) : Acts P b :=
  (funext fun w => funext (h w) : a = b) ▸ ha

theorem Acts.add (ha : Acts P a) (hb : Acts Q b) :
    Acts (P+Q) (fun w z => a w z + b w z) := by
  intro w v z
  change rep (action w P v + action w Q v) z = _
  rw [map_add,SchwartzMap.add_apply,ha w v z,hb w v z,add_smul]

theorem Acts.mul (ha : Acts P a) (hb : Acts Q b) :
    Acts (P*Q) (fun w z => a w z * b w z) := by
  intro w v z
  change rep (action w P (action w Q v)) z = _
  rw [ha w _ z,hb w v z,smul_smul]

theorem Acts.neg (ha : Acts P a) : Acts (-P) (fun w z => -a w z) := by
  intro w v z
  change rep (-action w P v) z = _
  rw [map_neg]
  change -(rep (action w P v) z) = -a w z • rep v z
  rw [ha w v z,neg_smul]

theorem Acts.sub (ha : Acts P a) (hb : Acts Q b) :
    Acts (P-Q) (fun w z => a w z - b w z) := by
  simp only [sub_eq_add_neg]
  exact ha.add hb.neg

theorem Acts.one : Acts (1 : Family E Ψ) (fun _ _ => 1) := by
  intro w v z
  rw [one_smul]
  rfl

theorem Acts.nat (n : ℕ) : Acts (n : Family E Ψ) (fun _ _ => n) := by
  induction n with
  | zero =>
    intro w v z
    simp
  | succ n ih =>
    simp only [Nat.cast_succ]
    exact ih.add Acts.one

theorem Acts.sum {ι : Type*} (I : Finset ι)
    {p : ι → Family E Ψ} {c : ι → Setting Ψ → Phase E → ℝ}
    (h : ∀ i, Acts (p i) (c i)) :
    Acts (∑ i ∈ I, p i) (fun w z => ∑ i ∈ I, c i w z) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro w v z
    simp
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem Acts.sym (ha : Acts P a) : star P = P := by
  apply action_ext
  intro w v
  apply ext_inner_right ℝ
  intro u
  rw [action_adj,inner_rep,inner_rep]
  simp_rw [ha w,real_inner_smul_left,real_inner_smul_right]

theorem Acts.inverse (ha : Acts P a) (hb : Acts Q (fun w z => (a w z)⁻¹))
    (hn : ∀ w z, 1 ≤ a w z) : Denominator.isInverse P Q := by
  have h : ∀ w z, a w z ≠ 0 := fun w z => (zero_lt_one.trans_le (hn w z)).ne'
  exact ⟨((ha.mul hb).congr (fun w z => mul_inv_cancel₀ (h w z))).ext Acts.one,
    ((hb.mul ha).congr (fun w z => inv_mul_cancel₀ (h w z))).ext Acts.one⟩

theorem Acts.central {k : Setting Ψ → ℝ} (ha : Acts P (fun w _ => k w))
    (Q : Family E Ψ) : P*Q = Q*P := by
  have hs (w : Setting Ψ) (u : Test E) : action w P u = k w • u := by
    apply test_ext
    intro z
    rw [ha w u z,map_smul,SchwartzMap.smul_apply]
  apply action_ext
  intro w v
  change action w P (action w Q v) = action w Q (action w P v)
  rw [hs,hs]
  exact (map_smul (Q w).val.1 (k w) v).symm

theorem Acts.dominated {k : Mode E E → ℝ} (ha : Acts P a)
    (hn : ∀ p, 0 ≤ k p) (he : ∀ w z, |z.1| ≤ 1/4 → a w z = k (modeAt w z)) :
    (fourier E Ψ).Dominated action P k := by
  apply FourierData.of_real hn
  intro w v
  refine Eventually.of_forall fun z => ?_
  change rep (action w P v) z = k (modeAt w z) • rep v z
  rw [ha w v z]
  rcases le_total |z.1| (1/4) with h|h
  · rw [he w z h]
  · rw [rep_zero v z h,smul_zero,smul_zero]

def familyMult {a : Setting Ψ → Phase E → ℝ} (ha : ∀ w, HasTemperateGrowth (a w)) :
    Family E Ψ := fun w => mult (ha w)
theorem acts_mult (ha : ∀ w, HasTemperateGrowth (a w)) :
    Acts (familyMult ha) a := fun w => rep_mult (ha w)

end
end OnePatch.Angular.Calculus.Realization
