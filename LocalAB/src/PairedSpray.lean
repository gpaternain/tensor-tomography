import OrderedAdjoint
import OrderedSpray

/-! For the two symmetric parts, pair the original coefficient with the
undifferentiated coefficient in its adjoint. This keeps the imaginary
coefficient small even if the real coefficient is much larger. -/
namespace OnePatch.Physical.Normal
open Concrete MeasureTheory Curvature Complex Perturbation
open scoped InnerProductSpace ComplexConjugate
noncomputable section

def top (n : ℕ) : Bool × Path n := (true,fun _ => true)

theorem degree_top (n : ℕ) : degree (fun _ : Fin n => true) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [degree]; exact congrArg Nat.succ ih

theorem coeff_top {R : Type*} [CommRing R] [Algebra ℂ R]
    (h : ℝ) (d : Module.End ℂ R) (w a : R) (n : ℕ) :
    coeff h d w a (fun _ : Fin n => true) = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [coeff]; exact ih

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure] {Ω : Set X} {h : ℝ} {t : X}

theorem adj_top (p : Term (coord μ Ω t) h) (c : ℝ) :
    (adjTerm p (top p.n) c).X = p.X ∧
    (adjTerm p (top p.n) c).n = p.n ∧
    (adjTerm p (top p.n) c).a = conjugate p.a := by
  simp [adjTerm,top,degree_top,coeff_top]

def original (p : Term (coord μ Ω t) h) (i : Bool × Path p.n) : Coef X :=
  if i = top p.n then p.a else 0

def pair (p : Term (coord μ Ω t) h) (a b : ℂ) (i : Bool × Path p.n) (c : ℝ) :=
  let r := adjTerm p i c
  {r with a := a • original p i + b • r.a}

theorem pair_order (p : Term (coord μ Ω t) h) (a b : ℂ) (i : Bool × Path p.n) (c : ℝ) :
    (pair p a b i c).n ≤ p.n := adj_order _ _ _

theorem pair_top (p : Term (coord μ Ω t) h) (a b : ℂ) (c : ℝ) :
    (pair p a b (top p.n) c).a = a • p.a + b • conjugate p.a := by
  simp only [pair,original,if_true,(adj_top p c).2.2]

theorem pair_op (p : Term (coord μ Ω t) h) (a b : ℂ) (i : Bool × Path p.n) (c : ℝ) :
    (pair p a b i c).op =
      (if i = top p.n then a • p.op else 0) + b • (adjTerm p i c).op := by
  change mult μ Ω (a • original p i + b • (adjTerm p i c).a) * (adjTerm p i c).bare = _
  rw [map_add,map_smul,map_smul,add_mul,smul_mul_assoc,smul_mul_assoc]
  congr 1
  by_cases he : i = top p.n
  · subst i
    simp only [original,if_true,Term.op,Term.bare,(adj_top p c).1,(adj_top p c).2.1]
  · simp [original,he]

variable {ι : Type*} [Fintype ι]

def paired (z : ι → Term (coord μ Ω t) h) (a b : ℂ) (c : Dual z → ℝ) (i : Dual z) :=
  pair (z i.1) a b i.2 (c i)

theorem pair_block (z : ι → Term (coord μ Ω t) h) (a b : ℂ) (c : Dual z → ℝ) :
    block (paired z a b c) = a • block z + b • block (adjFamily z c) := by
  simp only [block,Fintype.sum_sigma,paired,pair_op,Finset.sum_add_distrib,adjFamily]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.smul_sum]

theorem sym_pair [FiniteDimensional ℝ X] (z : ι → Term (coord μ Ω t) h) (a : ℂ)
    (c : Dual z → ℝ) : Model.Sym (block (paired z a (conj a) c)) := by
  have ha := adj_block z c
  have hb (x y) : ⟪block (adjFamily z c) x,y⟫_ℂ = ⟪x,block z y⟫_ℂ := by
    rw [← inner_conj_symm, ← ha, inner_conj_symm]
  rw [pair_block]
  intro x y
  simp only [LinearMap.add_apply,LinearMap.smul_apply,inner_add_left,inner_add_right,
    inner_smul_left, inner_smul_right,conj_conj,ha x y,hb x y]
  ring

def fSpray (z : ι → Term (coord μ Ω t) h) (c : Dual z → ℝ) :=
  paired z (1/2) (conj (1/2)) c

def gSpray (z : ι → Term (coord μ Ω t) h) (c : Dual z → ℝ) :=
  paired z (-I/2) (conj (-I/2)) c

theorem split_block (z : ι → Term (coord μ Ω t) h) (c d : Dual z → ℝ) :
    plus (block (fSpray z c)) (block (gSpray z d)) = block z := by
  have h₀ : block (adjFamily z c) = block (adjFamily z d) := by
    rw [block,block,Fintype.sum_sigma,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    exact (adj_expand (z i) (fun j => c ⟨i,j⟩)).trans (adj_expand (z i) (fun j => d ⟨i,j⟩)).symm
  rw [plus,fSpray,gSpray,pair_block,pair_block,h₀]
  simp only [map_div₀,map_one,map_ofNat,map_neg,conj_I]
  match_scalars <;> ring_nf <;> rw [I_sq] <;> ring

end
end OnePatch.Physical.Normal
