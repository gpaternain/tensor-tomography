import NormalForm

/-! A finite family of terms for the full conjugated operator.
The radial polynomials, including the multiplier r on the right,
are indexed before normal ordering. The index sets are independent
of the coefficient bounds and all scale parameters. -/
namespace OnePatch.Physical.Normal
open Concrete MeasureTheory Curvature Complex Perturbation
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The two choices are the unshifted derivative and its multiplier. -/
abbrev Branch (ι : Type*) :=
  Unit ⊕ Bool ⊕ (ι × Bool) ⊕ Fin 4 ⊕ ((ι × Fin 3) × Bool) ⊕ Fin 3

def order : Branch ι → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (.inl j))) => j.val
  | .inr (.inr (.inr (.inr (.inl p)))) => p.1.2.val
  | .inr (.inr (.inr (.inr (.inr j)))) => j.val

theorem order_le (i : Branch ι) : order i ≤ 3 := by
  rcases i with i | i | i | i | i | i <;> simp only [order] <;> omega

abbrev Index (ι : Type*) := (i : Branch ι) × Path (order i)

structure Factors (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  a : Coef X
  b : Coef X
  x : Option X

def shift (A : ℝ) (φ : Coef X) (x : X) := (-I * (A:ℂ)) • dc x φ

def split (A : ℝ) (φ a : Coef X) (x : X) (z : Bool) : Factors X :=
  if z then ⟨a,1,some x⟩ else ⟨a,shift A φ x,none⟩

variable (s : Form X ι) (A : ℝ) (φ : Coef X)

def factors : Branch ι → Factors X
  | .inl _ => ⟨1,shift A φ s.S,none⟩
  | .inr (.inl z) => split A φ (-1) s.Y z
  | .inr (.inr (.inl p)) => split A φ (s.b p.1) (s.Z p.1) p.2
  | .inr (.inr (.inr (.inl j))) => ⟨s.q j,s.r,none⟩
  | .inr (.inr (.inr (.inr (.inl p)))) => split A φ (s.g p.1) (s.U p.1.1) p.2
  | .inr (.inr (.inr (.inr (.inr j)))) => ⟨s.c j,1,none⟩

variable [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  (μ : Measure X) [μ.IsAddHaarMeasure] (Ω : Set X) (h : ℝ)

def axis : Option X → Direction (mult μ Ω) h
  | none => unitDir (mult μ Ω) h
  | some x => Perturbation.momentum (coord μ Ω x) (symmetric x h)

theorem axis_comm (t : X) (x : Option X) :
    Commute (axis μ Ω h x).op (Model.D (coord μ Ω t) h) := by
  cases x with
  | none => exact Commute.one_left _
  | some x => exact commute_D μ Ω x t h

def entry (i : Index ι) (c : ℝ) : Term (coord μ Ω s.T) h :=
  let f := factors s A φ i.1
  ⟨axis μ Ω h f.x, f.a * coeff h (dc s.T) (shift A φ s.T) f.b i.2, degree i.2,
    |c|,abs_nonneg c,axis_comm μ Ω h s.T _⟩

theorem entry_order (i : Index ι) (c : ℝ) :
    (entry s A φ μ Ω h i c).n ≤ 3 := (degree_le i.2).trans (order_le i.1)

def rawOp (t : X) (n : ℕ) (f : Factors X) :=
  mult μ Ω f.a * (Concrete.momentum μ Ω h A φ t ^ n *
    (mult μ Ω f.b * (axis μ Ω h f.x).op))

theorem sum_entry (c : Index ι → ℝ) (i : Branch ι) :
    (∑ p : Path (order i), (entry s A φ μ Ω h ⟨i,p⟩ (c ⟨i,p⟩)).op) =
      rawOp A φ μ Ω h s.T (order i) (factors s A φ i) :=
  (with_direction (coord μ Ω s.T) h (axis_comm μ Ω h s.T (factors s A φ i).x).symm
    (shift A φ s.T) (factors s A φ i).a (factors s A φ i).b (order i)).symm

theorem sum_split (t : X) (n : ℕ) (a : Coef X) (x : X) :
    (∑ z, rawOp A φ μ Ω h t n (split A φ a x z)) =
      mult μ Ω a * (Concrete.momentum μ Ω h A φ t ^ n * Concrete.momentum μ Ω h A φ x) := by
  rw [Fintype.sum_bool]
  change mult μ Ω a * (_ * (mult μ Ω 1 * Model.D (coord μ Ω x) h)) +
    mult μ Ω a * (_ * (mult μ Ω (shift A φ x) * 1)) = _
  rw [map_one,one_mul,mul_one,← mul_add,← mul_add]
  rfl

theorem raw_unit (t : X) (n : ℕ) (a b : Coef X) :
    rawOp A φ μ Ω h t n ⟨a,b,none⟩ =
      mult μ Ω a * (Concrete.momentum μ Ω h A φ t ^ n * mult μ Ω b) := by
  simp only [rawOp,axis,unitDir,mul_one]

variable [Fintype ι]

set_option maxHeartbeats 1200000 in
theorem normal_order (c : Index ι → ℝ) :
    physical s μ Ω h A φ = Model.D (coord μ Ω s.S) h +
      block (fun i => entry s A φ μ Ω h i (c i)) := by
  rw [block,Fintype.sum_sigma]
  simp_rw [sum_entry s A φ μ Ω h c]
  simp only [Branch,Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_prod_type,
    order,factors]
  simp_rw [sum_split,raw_unit]
  simp only [pow_zero,one_mul,map_one,mul_one,map_neg,neg_mul]
  change physical s μ Ω h A φ = Model.D (coord μ Ω s.S) h +
    (mult μ Ω (shift A φ s.S) + _)
  dsimp only [physical]
  rw [show Concrete.momentum μ Ω h A φ s.S =
    Model.D (coord μ Ω s.S) h + mult μ Ω (shift A φ s.S) from rfl]
  simp only [Fintype.sum_prod_type,add_assoc]
  rw [show ∀ z : Op (Test μ Ω), (-1:ℂ) • z = (-1 : Op (Test μ Ω))*z from
    fun z => by rw [neg_one_smul ℂ,neg_one_mul]]

end
end OnePatch.Physical.Normal
