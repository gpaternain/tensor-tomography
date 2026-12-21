import PairedSpray

/-! Normal ordering of the weighted principal operator. In particular
the term −i h φᵣᵧ belongs to the imaginary operator, even though its
coefficient is imaginary. Both cross products are needed for symmetry. -/
namespace OnePatch.Physical.Normal
open Concrete MeasureTheory Curvature Complex Perturbation
open scoped InnerProductSpace ComplexConjugate
noncomputable section

section Algebra
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem drift (S T Y f₀ f t₀ t y d : Op E) (h A : ℂ) (hd : T * y - y * T = (-I*h) • d) :
    (S + (-I*A) • f) - (T + (-I*A) • t) * (Y + (-I*A) • y) =
    S - T * Y + A^2 • (t * y) +
      I • (A • (t₀ * Y - f₀) + A • (-(f - f₀) + (-I*h) • d) +
        A • ((t - t₀) * Y) + A • (y * T)) := by
  rw [add_mul,mul_add,mul_add,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    sub_eq_iff_eq_add.mp hd,sub_mul]
  match_scalars <;> ring_nf
  rw [I_sq]
  ring

theorem slope (U B Z z : Op E) (A : ℂ) :
    (U + I • B) * (Z + (-I*A) • z) =
      U * Z + A • (B * z) + I • (B * Z + A • -(U * z)) := by
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
  match_scalars <;> ring_nf
  rw [I_sq]
  ring

end Algebra

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {Ω : Set X} (s : Form X ι) (F : Model.Frame ι (mult μ Ω))
    (h A : ℝ) (φ₀ φ : Coef X)

structure Matches : Prop where
  S : F.S = coord μ Ω s.S
  T : F.T = coord μ Ω s.T
  Y : F.Y = coord μ Ω s.Y
  Z : ∀ j, F.Z j = coord μ Ω (s.Z j)
  b : ∀ j, s.b j = F.u j + I • F.β j

variable [Fintype ι]

def aReal :=
  ((A:ℂ)^2) • (dc s.T φ * dc s.Y φ) + ∑ j, (A:ℂ) • (F.β j * dc (s.Z j) φ)

def aImag :=
  (A:ℂ) • (-(dc s.S φ - dc s.S φ₀) + (-I*(h:ℂ)) • dc s.T (dc s.Y φ)) +
    ∑ j, (A:ℂ) • -(F.u j * dc (s.Z j) φ)

def principal :=
  let P := Concrete.momentum μ Ω h A φ
  P s.S + (-1:ℂ) • (P s.T ^ 1 * P s.Y) + ∑ i, mult μ Ω (s.b i) * P (s.Z i)

def gOp :=
  let M := mult μ Ω
  M (aImag s F h A φ₀ φ) +
    M ((A:ℂ) • (dc s.T φ - dc s.T φ₀)) * Model.D (coord μ Ω s.Y) h +
    M ((A:ℂ) • dc s.Y φ) * Model.D (coord μ Ω s.T) h

set_option maxHeartbeats 900000 in
theorem principal_split (he : Matches s F) :
    principal (μ := μ) (Ω := Ω) s h A φ =
      plus (F.U h + mult μ Ω (aReal s F A φ)) (F.V h A φ₀ + gOp s F h A φ₀ φ) := by
  let M := mult μ Ω
  let D := fun x => Model.D (coord μ Ω x) h
  let m := fun x => M (dc x φ)
  let m₀ := fun x => M (dc x φ₀)
  have hd := drift (D s.S) (D s.T) (D s.Y) (m₀ s.S) (m s.S) (m₀ s.T) (m s.T)
    (m s.Y) (M (dc s.T (dc s.Y φ))) h A (Model.cDM (coord μ Ω s.T) (dc s.Y φ) h)
  have hx (j : ι) := slope (M (F.u j)) (M (F.β j)) (D (s.Z j)) (m (s.Z j)) A
  dsimp only [principal,plus,Model.Frame.U,Model.Frame.V,gOp,aReal,aImag]
  rw [pow_one,neg_one_smul ℂ,← sub_eq_add_neg]
  simp only [he.S,he.T,he.Y,he.Z,he.b,Concrete.momentum,Cutoff.D,map_add,map_sub,
    map_neg,map_sum,map_smul,map_mul,smul_mul_assoc]
  simp only [D,m,m₀,M,Model.D] at hd hx
  rw [hd]
  simp only [hx, Finset.sum_add_distrib, ← Finset.smul_sum]
  simp only [Model.D,coord,smul_mul_assoc,Finset.sum_neg_distrib]
  simp only [smul_add]
  abel

variable [FiniteDimensional ℝ X]

def mono (t : X) (x : Option X) (n : ℕ) (a : Coef X) (c : ℝ) :
    Term (coord μ Ω t) h :=
  ⟨axis μ Ω h x,a,n,|c|,abs_nonneg _,axis_comm μ Ω h _ _⟩

def fWeight (c : ℝ) (_ : Unit) : Term (coord μ Ω s.T) h :=
  mono h s.T none 0 (aReal s F A φ) c

def gWeight (d : Unit ⊕ Bool → ℝ) : Unit ⊕ Bool → Term (coord μ Ω s.T) h
  | .inl i => mono h s.T none 0 (aImag s F h A φ₀ φ) (d (.inl i))
  | .inr true => mono h s.T (some s.Y) 0 ((A:ℂ) • (dc s.T φ - dc s.T φ₀)) (d (.inr true))
  | .inr false => mono h s.T none 1 ((A:ℂ) • dc s.Y φ) (d (.inr false))

theorem fWeight_eq (c : ℝ) : block (fWeight s F h A φ c) = mult μ Ω (aReal s F A φ) := by
  simp only [block,Fintype.sum_unique,fWeight,mono,Term.op,Term.bare,axis,unitDir,pow_zero,mul_one]

theorem gWeight_eq (d : Unit ⊕ Bool → ℝ) :
    block (gWeight s F h A φ₀ φ d) = gOp s F h A φ₀ φ := by
  simp only [block,Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_bool,
    gWeight,mono,Term.op,Term.bare,axis,unitDir,Perturbation.momentum,pow_zero,mul_one,pow_one,
    one_mul,gOp,add_assoc]

end
end OnePatch.Physical.Normal
