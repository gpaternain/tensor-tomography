import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# The Cauchy–Riemann commutators in Section 6

R is the algebra of coefficients and H is a common domain of test vectors.
M represents multiplication by coefficients. All operators are algebraic
endomorphisms on H, with no boundedness or completeness assumptions.
-/

namespace OnePatch.Curvature
open Complex
noncomputable section

variable {R H ι : Type*} [CommRing R] [Algebra ℂ R] [AddCommGroup H] [Module ℂ H]

/-- A coordinate derivative acting on the coefficients and the inputs. -/
structure Diff (M : R →ₐ[ℂ] Module.End ℂ H) where
  d : Module.End ℂ R
  op : Module.End ℂ H
  product : ∀ f g, d (f * g) = d f * g + f * d g
  leibniz : ∀ f x, op (M f x) = M (d f) x + M f (op x)

variable {M : R →ₐ[ℂ] Module.End ℂ H}

namespace Diff

def compatible (X Y : Diff M) : Prop :=
  (∀ f, X.d (Y.d f) = Y.d (X.d f)) ∧ (∀ x, X.op (Y.op x) = Y.op (X.op x))

theorem compatible.symm {X Y : Diff M} (h : X.compatible Y) : Y.compatible X :=
  ⟨fun f => (h.1 f).symm, fun x => (h.2 x).symm⟩

/-- Linear combinations include the two Wirtinger derivatives. -/
def mix (X Y : Diff M) (a b : ℂ) : Diff M where
  d := a • X.d + b • Y.d
  op := a • X.op + b • Y.op
  product f g := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, X.product, Y.product,
      smul_add, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    abel
  leibniz f x := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, X.leibniz, Y.leibniz,
      map_add, map_smul, smul_add]
    abel

theorem compatible.mix_left {X Y Z : Diff M} (hx : X.compatible Z) (hy : Y.compatible Z)
    (a b : ℂ) : (mix X Y a b).compatible Z := by
  constructor
  · intro f
    simp only [mix, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, hx.1, hy.1]
  · intro x
    simp only [mix, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, hx.2, hy.2]

/-- A conjugated first derivative, including its zeroth-order term. -/
def weighted (X : Diff M) (a b : ℂ) (φ : R) : Module.End ℂ H := a • X.op + b • M (X.d φ)

private theorem mult_comm (f g : R) (x : H) : M f (M g x) = M g (M f x) := by
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, mul_comm, map_mul]

theorem weighted_comm {X Y : Diff M} (h : X.compatible Y) (a b c d : ℂ) (φ : R) (x : H) :
    X.weighted a b φ (Y.weighted c d φ x) - Y.weighted c d φ (X.weighted a b φ x) =
      (a * d - b * c) • M (X.d (Y.d φ)) x := by
  simp only [weighted, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    X.leibniz, Y.leibniz]
  rw [← h.1 φ, ← h.2 x, mult_comm (M := M) (X.d φ) (Y.d φ)]
  module

theorem weighted_product (X : Diff M) (a b : ℂ) (φ f : R) (x : H) :
    X.weighted a b φ (M f x) = a • M (X.d f) x + M f (X.weighted a b φ x) := by
  simp only [weighted, LinearMap.add_apply, LinearMap.smul_apply, X.leibniz,
    map_add, map_smul, smul_add]
  rw [mult_comm (M := M) f (X.d φ)]
  abel

end Diff

/-- The independent real coordinates u and β of B = u + iβ. -/
structure Coordinates (ι : Type*) [DecidableEq ι] (M : R →ₐ[ℂ] Module.End ℂ H) where
  U : ι → Diff M
  V : ι → Diff M
  u : ι → R
  β : ι → R
  uu : ∀ k j, (U k).compatible (U j)
  uv : ∀ k j, (U k).compatible (V j)
  vv : ∀ k j, (V k).compatible (V j)
  du : ∀ k j, (U k).d (u j) = if k = j then 1 else 0
  db : ∀ k j, (V k).d (β j) = if k = j then 1 else 0
  ub : ∀ k j, (U k).d (β j) = 0
  vu : ∀ k j, (V k).d (u j) = 0

namespace Coordinates
variable [DecidableEq ι] (s : Coordinates ι M)

def bar (k : ι) := (s.U k).mix (s.V k) (1 / 2) (I / 2)
def hol (j : ι) := (s.U j).mix (s.V j) (1 / 2) (-I / 2)
def Bstar (j : ι) := s.u j - I • s.β j

theorem compatible (k j : ι) : (s.bar k).compatible (s.hol j) := by
  have hu := (s.uu k j).mix_left (s.uv j k).symm (1 / 2) (I / 2)
  have hv := (s.uv k j).mix_left (s.vv k j) (1 / 2) (I / 2)
  exact (hu.symm.mix_left hv.symm _ _).symm

theorem bar_Bstar (k j : ι) : (s.bar k).d (s.Bstar j) = if k = j then 1 else 0 := by
  simp only [bar, Bstar, Diff.mix, LinearMap.add_apply, LinearMap.smul_apply,
    map_sub, map_smul, s.du, s.db, s.vu, s.ub]
  by_cases h : k = j
  · simp only [if_pos h, smul_zero, sub_zero, zero_sub, smul_neg, smul_smul,
      div_mul_eq_mul_div, I_mul_I]
    match_scalars
    ring_nf
    rw [I_sq]
    ring
  · simp [h]

/-- The mixed complex Hessian vanishes. -/
def Pluriharmonic (φ : R) : Prop := ∀ k j, (s.bar k).d ((s.hol j).d φ) = 0

/-- In particular take G to be the conjugate of holomorphic F. -/
theorem real_part {F G : R} (hf : ∀ k, (s.bar k).d F = 0) (hg : ∀ j, (s.hol j).d G = 0) :
    s.Pluriharmonic ((1 / 2 : ℂ) • (F + G)) := by
  intro k j
  rw [map_smul, map_add, hg, add_zero, map_smul, (s.compatible k j).1, hf, map_zero, smul_zero]

variable [Fintype ι]

def betaSq := ∑ j, (s.β j) ^ 2

theorem hol_betaSq (j : ι) : (s.hol j).d s.betaSq = (-I) • s.β j := by
  have h (i : ι) : (s.hol j).d (s.β i ^ 2) = if j = i then (-I) • s.β i else 0 := by
    rw [sq, (s.hol j).product]
    simp only [hol, Diff.mix, LinearMap.add_apply, LinearMap.smul_apply, s.ub, s.db, smul_zero,
      zero_add, smul_mul_assoc, mul_smul_comm]
    by_cases he : j = i
    · simp only [if_pos he, one_mul, mul_one]
      module
    · simp [he]
  simp [betaSq, map_sum, h]

theorem hessian_betaSq (k j : ι) :
    (s.bar k).d ((s.hol j).d s.betaSq) = if k = j then (1 / 2 : ℂ) • (1 : R) else 0 := by
  rw [s.hol_betaSq, map_smul]
  simp only [bar, Diff.mix, LinearMap.add_apply, LinearMap.smul_apply, s.ub, s.db, smul_zero,
    zero_add, smul_smul, ← mul_div_assoc, neg_mul, I_mul_I, neg_neg]
  split <;> simp

/-- The two first-order operators after conjugation. The sign change in
the differential part of Ds is the sign from integration by parts. -/
def D (h A : ℂ) (φ : R) (k : ι) := (s.bar k).weighted h A φ
def Ds (h A : ℂ) (φ : R) (j : ι) := (s.hol j).weighted (-h) A φ

def weight (q δ A : ℂ) (φ : R) := φ + (q / (δ * A) ^ 2) • s.betaSq

omit [Fintype ι] in
theorem mixed_hessian (h A : ℂ) (φ : R) (k j : ι) (x : H) :
    s.D h A φ k (s.Ds h A φ j x) - s.Ds h A φ j (s.D h A φ k x) =
      (2 * h * A) • M ((s.bar k).d ((s.hol j).d φ)) x := by
  rw [D, Ds, Diff.weighted_comm (s.compatible k j)]
  ring_nf

/-- The exact curvature of the pluriharmonic plus Gaussian weight. -/
theorem curvature {φ : R} (hf : s.Pluriharmonic φ) {δ A : ℂ} (hd : δ ≠ 0) (ha : A ≠ 0)
    (h q : ℂ) (k j : ι) (x : H) :
    s.D h A (s.weight q δ A φ) k (s.Ds h A (s.weight q δ A φ) j x) -
      s.Ds h A (s.weight q δ A φ) j (s.D h A (s.weight q δ A φ) k x) =
      if k = j then (h * q / (δ ^ 2 * A)) • x else 0 := by
  rw [s.mixed_hessian, weight, map_add, map_smul, map_add, map_smul, hf, s.hessian_betaSq]
  by_cases he : k = j
  · simp only [if_pos he, zero_add, map_smul, map_one, LinearMap.smul_apply,
      Module.End.one_apply, smul_smul]
    congr 1
    field_simp
    ring
  · simp [he]

/-- Restrict scalars to the real space used by the matrix test. -/
theorem real_curvature [Module ℝ H] [IsScalarTower ℝ ℂ H] {φ : R}
    (hf : s.Pluriharmonic φ) {δ A : ℝ} (hd : 0 < δ) (ha : 0 < A)
    (h q : ℝ) (k j : ι) (x : H) :
    let W := s.weight q δ A φ
    let F := fun i => (s.D h A W i).restrictScalars ℝ
    let G := fun i => (s.Ds h A W i).restrictScalars ℝ
    F k (G j x) - G j (F k x) = if k = j then (h * q / (δ ^ 2 * A)) • x else 0 := by
  have hδ : (δ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hd.ne'
  have hA : (A : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  dsimp only [LinearMap.restrictScalars_apply]
  rw [s.curvature hf hδ hA]
  split
  · rw [← ofReal_mul, ← ofReal_pow, ← ofReal_mul, ← ofReal_div]
    exact algebraMap_smul ℂ (h * q / (δ ^ 2 * A)) x
  · rfl

end Coordinates

section Inner
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {N : R →ₐ[ℂ] Module.End ℂ E} [DecidableEq ι] (s : Coordinates ι N)

/-- Integration by parts in real coordinates, and reality of the two
first derivatives of the weight, identify the formal adjoint. -/
theorem Coordinates.adjoint (k : ι) (φ : R)
    (hu : ∀ x y, ⟪x, (s.U k).op y⟫_ℂ = -⟪(s.U k).op x, y⟫_ℂ)
    (hv : ∀ x y, ⟪x, (s.V k).op y⟫_ℂ = -⟪(s.V k).op x, y⟫_ℂ)
    (hfu : ∀ x y, ⟪x, N ((s.U k).d φ) y⟫_ℂ = ⟪N ((s.U k).d φ) x, y⟫_ℂ)
    (hfv : ∀ x y, ⟪x, N ((s.V k).d φ) y⟫_ℂ = ⟪N ((s.V k).d φ) x, y⟫_ℂ)
    (h A : ℝ) (x y : E) : ⟪x, s.Ds h A φ k y⟫_ℂ = ⟪s.D h A φ k x, y⟫_ℂ := by
  simp only [Ds, D, bar, hol, Diff.weighted, Diff.mix, LinearMap.add_apply, LinearMap.smul_apply,
    map_add, map_smul, inner_add_right, inner_add_left, inner_smul_right, inner_smul_left,
    hu, hv, hfu, hfv, map_div₀, map_ofNat, map_one, conj_I, conj_ofReal]
  ring

/-- The unweighted norm identity used to control the two real
derivatives in (6.1). -/
theorem Coordinates.bar_norm (k : ι)
    (hu : ∀ x y, ⟪x, (s.U k).op y⟫_ℂ = -⟪(s.U k).op x, y⟫_ℂ)
    (hv : ∀ x y, ⟪x, (s.V k).op y⟫_ℂ = -⟪(s.V k).op x, y⟫_ℂ)
    (x : E) : 4 * ‖(s.bar k).op x‖ ^ 2 = ‖(s.U k).op x‖ ^ 2 + ‖(s.V k).op x‖ ^ 2 := by
  have hcross : ⟪(s.U k).op x, (s.V k).op x⟫_ℂ = ⟪(s.V k).op x, (s.U k).op x⟫_ℂ := by
    apply neg_injective
    rw [← hu, ← hv, (s.uv k k).2]
  have h : 4 * ⟪(s.bar k).op x, (s.bar k).op x⟫_ℂ =
      ⟪(s.U k).op x, (s.U k).op x⟫_ℂ + ⟪(s.V k).op x, (s.V k).op x⟫_ℂ := by
    simp only [bar, Diff.mix, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, hcross,
      map_div₀, map_ofNat, map_one, conj_I]
    linear_combination -⟪(s.V k).op x, (s.V k).op x⟫_ℂ * I_sq
  simp only [inner_self_eq_norm_sq_to_K] at h
  apply ofReal_injective
  simpa only [ofReal_mul, ofReal_add, ofReal_ofNat, ofReal_pow] using h

end Inner

def comm (E F : Module.End ℂ H) := E * F - F * E

private theorem comm_sub (E F G : Module.End ℂ H) :
    comm E (F - G) = comm E F - comm E G := by
  simp only [comm, mul_sub, sub_mul]
  abel

private theorem comm_add (E F G : Module.End ℂ H) :
    comm E (F + G) = comm E F + comm E G := by
  simp only [comm, mul_add, add_mul]
  abel

private theorem comm_mul (E F G : Module.End ℂ H) :
    comm E (F * G) = comm E F * G + F * comm E G := by
  simp only [comm, mul_sub, sub_mul, mul_assoc]
  abel

private theorem comm_sum [Fintype ι] (E : Module.End ℂ H) (F : ι → Module.End ℂ H) :
    comm E (∑ j, F j) = ∑ j, comm E (F j) := by
  simp only [comm, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

namespace Diff

/-- Dₓ + iAφₓ for an ordinary real partial derivative X. -/
def momentum (X : Diff M) (h A : ℂ) (φ : R) := X.weighted (-I * h) (I * A) φ

end Diff

namespace Coordinates
variable [DecidableEq ι] (s : Coordinates ι M)

/-- The mixed derivative term from commuting across an adjoint momentum. -/
def cost (k : ι) (X : Diff M) (h A : ℂ) (φ : R) :=
  (2 * I * h * A) • M ((s.bar k).d (X.d φ))

theorem comm_momentum {k : ι} {X : Diff M} (hx : (s.bar k).compatible X)
    (h A : ℂ) (φ : R) :
    comm (s.D h A φ k) (X.momentum h A φ) = s.cost k X h A φ := by
  ext x
  simp only [comm, cost, D, Diff.momentum, Module.End.mul_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, Diff.weighted_comm hx]
  ring_nf

theorem comm_Bstar (k j : ι) (h A : ℂ) (φ : R) :
    comm (s.D h A φ k) (M (s.Bstar j)) =
      if k = j then h • (1 : Module.End ℂ H) else 0 := by
  ext x
  simp only [comm, D, Module.End.mul_apply, LinearMap.sub_apply, Diff.weighted_product,
    add_sub_cancel_right, s.bar_Bstar]
  split <;> simp

variable [Fintype ι]

/-- The adjoint of the conjugated spray-free model, with reversed
order in the two-derivative term. -/
def model (S Y T : Diff M) (Z : ι → Diff M) (h A : ℂ) (φ : R) :=
  S.momentum h A φ - Y.momentum h A φ * T.momentum h A φ +
    ∑ j, M (s.Bstar j) * (Z j).momentum h A φ

/-- Full commutator in the spray-free case of (6.4). The bare principal
term is h times the k-th transverse momentum. Every cost in the remaining
terms has a mixed derivative of the weight. -/
theorem model_comm {k : ι} {S Y T : Diff M} {Z : ι → Diff M}
    (hs : (s.bar k).compatible S) (hy : (s.bar k).compatible Y)
    (ht : (s.bar k).compatible T) (hz : ∀ j, (s.bar k).compatible (Z j))
    (h A : ℂ) (φ : R) :
    comm (s.D h A φ k) (s.model S Y T Z h A φ) =
      s.cost k S h A φ -
        (s.cost k Y h A φ * T.momentum h A φ + Y.momentum h A φ * s.cost k T h A φ) +
      (h • (Z k).momentum h A φ + ∑ j, M (s.Bstar j) * s.cost k (Z j) h A φ) := by
  rw [model, comm_add, comm_sub, comm_mul, s.comm_momentum hs, s.comm_momentum hy,
    s.comm_momentum ht, comm_sum]
  simp only [comm_mul, s.comm_Bstar, s.comm_momentum (hz _), Finset.sum_add_distrib]
  simp [ite_mul, smul_mul_assoc]

end Coordinates
end
end OnePatch.Curvature

#print axioms OnePatch.Curvature.Coordinates.real_part
#print axioms OnePatch.Curvature.Coordinates.adjoint
#print axioms OnePatch.Curvature.Coordinates.bar_norm
#print axioms OnePatch.Curvature.Coordinates.real_curvature
#print axioms OnePatch.Curvature.Coordinates.model_comm
