import NormalForm

/-! The formal adjoint on compactly supported smooth tests. Commute the
nonradial momentum through the conjugate coefficient first. The same
path expansion then normal-orders the remaining radial polynomial. -/
namespace OnePatch.Physical.Normal
open Concrete MeasureTheory Curvature Complex Perturbation
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def conjugate (a : Coef X) : Coef X :=
  ⟨fun x => conj (a.val x), conjCLE.toContinuousLinearMap.contDiff.comp (coeff_smooth a)⟩

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω : Set X} {h : ℝ} {t : X}

def Adj (P Q : Op (Test μ Ω)) := ∀ u v, ⟪P u,v⟫_ℂ = ⟪u,Q v⟫_ℂ

theorem mult_adj (a : Coef X) : Adj (mult μ Ω a) (mult μ Ω (conjugate a)) := by
  intro x y
  rw [inner_integral,inner_integral]
  apply integral_congr_ae
  filter_upwards with z
  change y.val z * conj (a.val z * x.val z) = (conj (a.val z) * y.val z) * conj (x.val z)
  rw [map_mul]
  ring

def adjTerm (p : Term (coord μ Ω t) h) (i : Bool × Path p.n) (c : ℝ) :
    Term (coord μ Ω t) h :=
  let b := conjugate p.a
  let a := if i.1 then b else (-I*(h:ℂ)) • p.X.d b
  let d := coeff h (dc t) 0 a i.2
  if i.1 then ⟨p.X,d,degree i.2,|c|,abs_nonneg _,p.radial⟩
  else ⟨unitDir _ _,d,degree i.2,|c|,abs_nonneg _,Commute.one_left _⟩

theorem adj_order (p : Term (coord μ Ω t) h) (i : Bool × Path p.n) (c : ℝ) :
    (adjTerm p i c).n ≤ p.n := by
  unfold adjTerm
  dsimp only
  split <;> exact degree_le _

theorem adj_expand (p : Term (coord μ Ω t) h) (c : Bool × Path p.n → ℝ) :
    block (fun i => adjTerm p i (c i)) =
      Model.D (coord μ Ω t) h ^ p.n * (p.X.op * mult μ Ω (conjugate p.a)) := by
  have hc := p.X.rule (conjugate p.a)
  rw [Curvature.comm] at hc
  have h₁ := with_direction (coord μ Ω t) h p.radial.symm 0 1 (conjugate p.a) p.n
  have h₂ := with_direction (coord μ Ω t) h (Commute.one_right _) 0 1
    ((-I*(h:ℂ)) • p.X.d (conjugate p.a)) p.n
  simp only [map_one,one_mul,map_zero,add_zero,mul_one] at h₁ h₂
  rw [sub_eq_iff_eq_add.mp hc,add_comm,← map_smul,mul_add,h₁,h₂]
  simp only [block,Fintype.sum_prod_type,Fintype.sum_bool,adjTerm,Term.op,Term.bare,
    if_true, Bool.false_eq_true, if_false,unitDir,one_mul]
  rfl

variable [FiniteDimensional ℝ X]

theorem adj_term (p : Term (coord μ Ω t) h) (c : Bool × Path p.n → ℝ) :
    Adj p.op (block (fun i => adjTerm p i (c i))) := by
  rw [adj_expand]
  have ht (n : ℕ) (x y : Test μ Ω) :
      ⟪(Model.D (coord μ Ω t) h ^ n) x,y⟫_ℂ =
        ⟪x,(Model.D (coord μ Ω t) h ^ n) y⟫_ℂ := by
    induction n generalizing x y with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply,symmetric,ih,← pow_succ',pow_succ,Module.End.mul_apply]
  intro u v
  rw [Term.op,Term.bare,Module.End.mul_apply,mult_adj _ _ _,Module.End.mul_apply,
    p.X.sym,ht,Module.End.mul_apply,Module.End.mul_apply]

variable {ι : Type*} [Fintype ι]
abbrev Dual (z : ι → Term (coord μ Ω t) h) := (i : ι) × Bool × Path (z i).n

def adjFamily (z : ι → Term (coord μ Ω t) h) (c : Dual z → ℝ) (i : Dual z) :=
  adjTerm (z i.1) i.2 (c i)

theorem adj_block (z : ι → Term (coord μ Ω t) h) (c : Dual z → ℝ) :
    Adj (block z) (block (adjFamily z c)) := by
  intro u v
  unfold block
  rw [Fintype.sum_sigma]
  simp only [LinearMap.sum_apply,sum_inner,inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h₁ := adj_term (z i) (fun j => c ⟨i,j⟩) u v
  simpa only [block,LinearMap.sum_apply,inner_sum,adjFamily] using h₁

end
end OnePatch.Physical.Normal
