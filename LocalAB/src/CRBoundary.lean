import Jets
import Transverse

/-!
The Cauchy–Riemann cutoff error and its complete matrix of Z derivatives.
The loss K for derivatives of the cutoff is typically C/(δ A). There is
exactly one factor h in front of every residual. No coefficient estimates
for the Gaussian weight enter, because the local holomorphic equation is
applied before taking norms.
-/
namespace OnePatch.Cutoff.CR
open Curvature Complex Transverse
noncomputable section
variable {E R ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CommRing R] [Algebra ℂ R] {M : R →ₐ[ℂ] Module.End ℂ E}
    {h B K : ℝ} {T X Z : Diff M} {v w : E} {a χ : R} {n : ℕ}
    {Q : Op E}

/-- Weighted Cauchy–Riemann operator h∂̄ + a. -/
def op (X : Diff M) (h : ℝ) (a : R) : Op E := (h:ℂ) • X.op + M a

/-- Multiplication by the weight transforms a local holomorphic solution
to a solution of the conjugated equation. -/
theorem transform {b : R} (he : (h:ℂ) • X.d b = -(a * b))
    (hw : M χ (X.op w) = 0) : M χ (op X h a (M b w)) = 0 := by
  have e (f g : R) (u : E) : M f (M g u) = M (f*g) u := by rw [map_mul]; rfl
  have hb : (h:ℂ) • M (X.d b) w = -M a (M b w) := by
    rw [← LinearMap.smul_apply,← map_smul,he,map_neg,LinearMap.neg_apply,e]
  simp only [op,LinearMap.add_apply,LinearMap.smul_apply,X.leibniz,smul_add,hb]
  have hc : M χ (M b (X.op w)) = 0 := by rw [e,mul_comm,← e,hw,map_zero]
  rw [show -M a (M b w) + (h:ℂ) • M b (X.op w) + M a (M b w) =
    (h:ℂ) • M b (X.op w) by abel,map_smul,hc,smul_zero]

theorem exact_error (hp : M χ (op X h a v) = 0) :
    op X h a (M χ v) = (h:ℂ) • M (X.d χ) v := by
  have e : M a (M χ v) = M χ (M a v) := by
    rw [← Module.End.mul_apply,← map_mul,mul_comm,map_mul,Module.End.mul_apply]
  simp only [op,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul] at hp
  simp only [op,LinearMap.add_apply,LinearMap.smul_apply,X.leibniz,smul_add,e,add_assoc,hp,add_zero]

/-- Support and size of ∂̄χ and finitely many of its ordinary derivatives.
The matrix term requires just one additional Z derivative. -/
def Supported (Q : Op E) (a : R) (K : ℝ) :=
  ∀ u, ‖M a u‖ ≤ K * ‖Q u‖

theorem radial (hp : M χ (op X h a v) = 0)
    (hc : ∀ i ≤ n, Supported (M := M) Q ((T.d ^ i) (X.d χ)) K)
    (hh : 0 ≤ h) (ht : h ≤ 1) (hk : 0 ≤ K) (hb : Control Q T h v n B) :
    ‖(D T h ^ n) (op X h a (M χ v))‖ ≤ h * (2^n * (K*B)) := by
  have p : Jets (1 : Op E) T h (X.d χ) v n (K*B) := by
    intro i j hij
    rw [Module.End.one_apply]
    exact (hc i (by omega) _).trans (mul_le_mul_of_nonneg_left (hb j (by omega)) hk)
  rw [exact_error hp,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hh]
  exact mul_le_mul_of_nonneg_left (p.product hh ht) hh

theorem horizontal (hp : M χ (op X h a v) = 0)
    (hc : Supported (M := M) Q (X.d χ) K)
    (hd : Supported (M := M) Q (Z.d (X.d χ)) K)
    (hh : 0 ≤ h) (ht : h ≤ 1) (hk : 0 ≤ K)
    (hv : ‖Q v‖ ≤ B) (hz : ‖Q (D Z h v)‖ ≤ B) :
    ‖D Z h (op X h a (M χ v))‖ ≤ h * (2 * (K*B)) := by
  rw [exact_error hp,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hh,product]
  apply mul_le_mul_of_nonneg_left _ hh
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_mul,norm_neg,norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg hh]
  have h₁ := (hc _).trans (mul_le_mul_of_nonneg_left hz hk)
  have h₂ := (mul_le_of_le_one_left (norm_nonneg _) ht).trans
    ((hd _).trans (mul_le_mul_of_nonneg_left hv hk))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

omit [NormedSpace ℂ E] in
theorem family [Fintype ι] {v : ι → E} (hb : 0 ≤ B) (hv : ∀ i, ‖v i‖ ≤ B) :
    size v ≤ Real.sqrt (Fintype.card ι) * B := by
  apply (sq_le_sq₀ (size_nonneg _) (by positivity)).mp
  rw [size_sq,mul_pow,Real.sq_sqrt (by positivity)]
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hv i) 2)


variable [Fintype ι] (Y Zs : ι → Diff M) (b : ι → R)

/-- Use the collar bounds only on v and on D_Z v. For radial order n
the relevant bounds concern T^i v for i ≤ n. -/
theorem residual (hp : ∀ j, M χ (op (Y j) h (b j) v) = 0)
    (hc : ∀ j, ∀ i ≤ n, Supported (M := M) Q ((T.d ^ i) ((Y j).d χ)) K)
    (hh : 0 ≤ h) (ht : h ≤ 1) (hk : 0 ≤ K) (hb : 0 ≤ B)
    (hv : Control Q T h v n B) :
    size (fun j => (D T h ^ n) (op (Y j) h (b j) (M χ v))) ≤
      Real.sqrt (Fintype.card ι) * (h * (2^n * (K*B))) :=
  family (by positivity) (fun j => radial (hp j) (hc j) hh ht hk hv)

/-- Hilbert sum over all l² entries (not just the diagonal). -/
theorem matrix (hp : ∀ j, M χ (op (Y j) h (b j) v) = 0)
    (hc : ∀ j, Supported (M := M) Q ((Y j).d χ) K)
    (hd : ∀ j i, Supported (M := M) Q ((Zs i).d ((Y j).d χ)) K)
    (hh : 0 ≤ h) (ht : h ≤ 1) (hk : 0 ≤ K) (hb : 0 ≤ B)
    (hv : ‖Q v‖ ≤ B) (hz : ∀ i, ‖Q (D (Zs i) h v)‖ ≤ B) :
    size (fun p : ι × ι => D (Zs p.2) h (op (Y p.1) h (b p.1) (M χ v))) ≤
      (Fintype.card ι : ℝ) * (h * (2 * (K*B))) := by
  have hs : Real.sqrt (Fintype.card (ι × ι)) = (Fintype.card ι : ℝ) := by
    rw [Fintype.card_prod,Nat.cast_mul,← sq,Real.sqrt_sq (by positivity)]
  rw [← hs]
  exact family (by positivity) (fun p =>
    horizontal (hp p.1) (hc p.1) (hd p.1 p.2) hh ht hk hv (hz p.2))

variable {δ A k : ℝ}

/-- One cutoff scale K=k/(δ A) is sufficient for every transverse
derivative and one further Z derivative. -/
theorem scaled (hp : ∀ j, M χ (op (Y j) h (b j) v) = 0)
    (hc : ∀ j, ∀ i ≤ n, Supported (M := M) Q ((T.d ^ i) ((Y j).d χ)) (k/(δ*A)))
    (hd : ∀ j i, Supported (M := M) Q ((Zs i).d ((Y j).d χ)) (k/(δ*A)))
    (hh : 0 ≤ h) (ht : h ≤ 1) (hk : 0 ≤ k) (hb : 0 ≤ B)
    (ha : 0 < A) (hδ : 0 < δ)
    (hv : Control Q T h v n B) (hz : ∀ i, ‖Q (D (Zs i) h v)‖ ≤ B) :
    size (fun j => (D T h ^ n) (op (Y j) h (b j) (M χ v))) +
      size (fun p : ι × ι => D (Zs p.2) h (op (Y p.1) h (b p.1) (M χ v))) ≤
      (Real.sqrt (Fintype.card ι) * 2^n + 2 * (Fintype.card ι : ℝ)) *
        (k/δ) * (h/A) * B := by
  have hv' : ‖Q v‖ ≤ B := by simpa using hv 0 (Nat.zero_le _)
  have hc' (j) : Supported (M := M) Q ((Y j).d χ) (k/(δ*A)) := by
    simpa using hc j 0 (Nat.zero_le _)
  have h₁ := residual Y b hp hc hh ht (by positivity) hb hv
  have h₂ := matrix Y Zs b hp hc' hd hh ht (by positivity) hb hv' hz
  exact (add_le_add h₁ h₂).trans_eq (by field_simp; ring)

end
end OnePatch.Cutoff.CR
