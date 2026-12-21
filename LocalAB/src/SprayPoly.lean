import TailJets

/-! Coefficients of the rescaled spray as actual polynomials in a
commuting radial variable R. Substitution t = -R is made before the
radial monomials are normally ordered. The radial coordinate multiplier
in q is still applied on the right, as in the concrete operator. -/
namespace OnePatch.Physical.Geometry.SprayPoly
open Concrete MeasureTheory Complex
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

abbrev Slot (ι : Type*) := Bool ⊕ ι
abbrev S {ι : Type*} : Slot ι := .inl true
abbrev Y {ι : Type*} : Slot ι := .inl false

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev Gamma (X ι : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  Slot ι → Slot ι → Slot ι → Coef X

def B (u v : ι → Coef X) (i : ι) := u i + I • v i
def slope (u v : ι → Coef X) (u₀ : ι → ℝ) (d₀ : ℝ) (i : ι) :=
  ((u₀ i):ℂ) • (1:Coef X) + (d₀:ℂ) • B u v i

def deg : Slot ι → ℕ
  | .inl true => 0
  | .inl false => 1
  | .inr _ => 0

theorem deg_le (i : Slot ι) : deg i ≤ 1 := by
  rcases i with a | k
  · cases a <;> simp [deg]
  · simp [deg]

def idx (i j : Slot ι) : Fin 3 :=
  ⟨deg i + deg j, by have := deg_le i; have := deg_le j; omega⟩

variable (Γ : Gamma X ι) (b : ι → Coef X)

/-- Coefficient of the sole monomial in each component of V(−R). -/
def factor : Slot ι → Coef X
  | .inl true => 1
  | .inl false => -1
  | .inr i => b i

def V (t : Coef X) : Slot ι → Coef X
  | .inl true => 1
  | .inl false => t
  | .inr i => b i

theorem factor_eq (R : Coef X) (i : Slot ι) :
    factor b i * R ^ deg i = V b (-R) i := by
  rcases i with a | i
  · cases a
    · change (-1:Coef X) * R ^ (1:ℕ) = -R
      rw [pow_one]
      exact neg_one_mul R
    · change (1:Coef X) * R ^ (0:ℕ) = 1
      rw [pow_zero,mul_one]
  · simp [factor,deg,V]

def piece (i k l : Slot ι) (j : Fin 3) : Coef X :=
  if j = idx k l then -(Γ i k l * factor b k * factor b l) else 0

theorem piece_eq (R : Coef X) (i k l : Slot ι) :
    ∑ j, piece Γ b i k l j * R ^ j.val =
      -(Γ i k l * V b (-R) k * V b (-R) l) := by
  simp only [piece,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [← factor_eq,← factor_eq,idx,pow_add]
  ring

variable [Fintype ι]

def accel (i : Slot ι) (j : Fin 3) := ∑ k, ∑ l, piece Γ b i k l j
def G (t : Coef X) (i : Slot ι) := ∑ k, ∑ l, -(Γ i k l * V b t k * V b t l)

def qRaw : Fin 4 → Coef X
  | 0 => accel Γ b Y 0
  | 1 => accel Γ b Y 1 + accel Γ b S 0
  | 2 => accel Γ b Y 2 + accel Γ b S 1
  | 3 => accel Γ b S 2

def q (d₀ : ℝ) (j : Fin 4) := (d₀:ℂ) • qRaw Γ b j

def g (p : ι × Fin 3) :=
  accel Γ b (.inr p.1) p.2 - b p.1 * accel Γ b S p.2

def c (d₀ h m : ℝ) (j : Fin 3) :=
  (-I*(h:ℂ)) • (((m-1:ℝ):ℂ) • ((d₀:ℂ) • accel Γ b S j))

def eval {n : ℕ} (f : Fin n → Coef X) (R : Coef X) := ∑ j, f j * R ^ j.val

theorem accel_eq (R : Coef X) (i : Slot ι) :
    eval (accel Γ b i) R = G Γ b (-R) i := by
  simp only [eval,accel,Finset.sum_mul,G]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun l _ => piece_eq Γ b R i k l)

theorem q_eq (R : Coef X) (d₀ : ℝ) :
    eval (q Γ b d₀) R = (d₀:ℂ) • (G Γ b (-R) Y - (-R) * G Γ b (-R) S) := by
  rw [← accel_eq,← accel_eq]
  simp only [eval,q,smul_mul_assoc,← Finset.smul_sum]
  congr 1
  simp [Fin.sum_univ_succ,qRaw]
  ring

theorem g_eq (R : Coef X) (i : ι) :
    eval (fun j => g Γ b (i,j)) R = G Γ b (-R) (.inr i) - b i * G Γ b (-R) S := by
  rw [← accel_eq,← accel_eq]
  simp only [eval,g,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]

theorem c_eq (R : Coef X) (d₀ h m : ℝ) :
    eval (c Γ b d₀ h m) R =
      (-I*(h:ℂ)*(d₀:ℂ)) • (((m-1:ℝ):ℂ) • G Γ b (-R) S) := by
  rw [← accel_eq]
  simp only [eval,c,smul_mul_assoc,← Finset.smul_sum,smul_smul]
  rw [show -I*(h:ℂ)*(((m-1:ℝ):ℂ)*(d₀:ℂ)) = -I*(h:ℂ)*(d₀:ℂ)*((m-1:ℝ):ℂ) by ring]

end
end OnePatch.Physical.Geometry.SprayPoly
