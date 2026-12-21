import Curvature

/-!
# The principal commutator in (6.2)

Take the spray-free weight depending on S and r only. The β Gaussian
does not enter the conjugated spray in this model. We work on the same
common invariant domain as in Curvature. The momentum Y is kept as an
operator throughout. The coefficient functions are frozen only after
passing to the quadratic form.
-/

namespace OnePatch.Model
open OnePatch.Curvature Complex
noncomputable section

variable {R H ι : Type*} [CommRing R] [Algebra ℂ R] [AddCommGroup H] [Module ℂ H]
    {M : R →ₐ[ℂ] Module.End ℂ H}

/-- Semiclassical momentum associated with an ordinary partial derivative. -/
def D (X : Diff M) (h : ℂ) : Module.End ℂ H := (-I * h) • X.op

private theorem cAdd (E F G : Module.End ℂ H) :
    comm E (F + G) = comm E F + comm E G := by
  simp only [Curvature.comm, mul_add, add_mul]
  abel

private theorem cSub (E F G : Module.End ℂ H) :
    comm E (F - G) = comm E F - comm E G := by
  simp only [Curvature.comm, mul_sub, sub_mul]
  abel

private theorem cMul (E F G : Module.End ℂ H) :
    comm E (F * G) = comm E F * G + F * comm E G := by
  simp only [Curvature.comm, mul_sub, sub_mul, mul_assoc]
  abel

private theorem cScale (E F : Module.End ℂ H) (a : ℂ) :
    comm E (a • F) = a • comm E F := by
  simp only [Curvature.comm, mul_smul_comm, smul_mul_assoc, smul_sub]

private theorem cSum [Fintype ι] (E : Module.End ℂ H) (F : ι → Module.End ℂ H) :
    comm E (∑ j, F j) = ∑ j, comm E (F j) := by
  simp only [Curvature.comm, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

private theorem cFlip (E F : Module.End ℂ H) : comm E F = -comm F E := by
  simp only [Curvature.comm, neg_sub]

private theorem cD {X Y : Diff M} (hc : X.compatible Y) (h : ℂ) :
    comm (D X h) (D Y h) = 0 := by
  ext x
  simp only [Curvature.comm, D, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    map_smul, hc.2, sub_self, LinearMap.zero_apply]

private theorem cM (M : R →ₐ[ℂ] Module.End ℂ H) (f g : R) : comm (M f) (M g) = 0 := by
  rw [Curvature.comm, ← map_mul, ← map_mul, mul_comm, sub_self]

/-- Product rule with the sign convention D = -ih∂. -/
theorem cDM (X : Diff M) (f : R) (h : ℂ) : comm (D X h) (M f) = (-I * h) • M (X.d f) := by
  ext x
  simp only [Curvature.comm, D, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    X.leibniz, map_smul, smul_add, add_sub_cancel_right]

/-- Independence of Y and Z. -/
def Axial (Y : Diff M) (Z : ι → Diff M) (f : R) : Prop :=
  Y.d f = 0 ∧ ∀ j, (Z j).d f = 0

/-- Independence of all variables differentiated in the model. -/
def Frozen (S T Y : Diff M) (Z : ι → Diff M) (f : R) : Prop :=
  S.d f = 0 ∧ T.d f = 0 ∧ Axial Y Z f

/-- Coordinate directions and the coefficients u and β of the transverse
momenta. T denotes the unscaled radial partial derivative here. -/
structure Frame (ι : Type*) (M : R →ₐ[ℂ] Module.End ℂ H) where
  S : Diff M
  T : Diff M
  Y : Diff M
  Z : ι → Diff M
  u : ι → R
  β : ι → R
  st : S.compatible T
  sy : S.compatible Y
  ty : T.compatible Y
  sz : ∀ j, S.compatible (Z j)
  tz : ∀ j, T.compatible (Z j)
  yz : ∀ j, Y.compatible (Z j)
  zz : ∀ j k, (Z j).compatible (Z k)
  fu : ∀ j, Frozen S T Y Z (u j)
  fb : ∀ j, Frozen S T Y Z (β j)

theorem Axial.derivative {Y X : Diff M} {Z : ι → Diff M} {f : R}
    (hf : Axial Y Z f) (hy : X.compatible Y) (hz : ∀ j, X.compatible (Z j)) :
    Axial Y Z (X.d f) := by
  constructor
  · rw [← hy.1, hf.1, map_zero]
  · intro j
    rw [← (hz j).1, hf.2, map_zero]

namespace Frame
variable [Fintype ι] (s : Frame ι M)

def U (h : ℂ) :=
  D s.S h - D s.T h * D s.Y h + ∑ j, M (s.u j) * D (s.Z j) h

def V (h A : ℂ) (φ : R) :=
  A • (M (s.T.d φ) * D s.Y h - M (s.S.d φ)) + ∑ j, M (s.β j) * D (s.Z j) h

def P (h A : ℂ) (φ : R) := s.U h + I • s.V h A φ
def Ps (h A : ℂ) (φ : R) := s.U h - I • s.V h A φ

/-- Only S and T differentiate the weight. -/
theorem cU_coeff {f : R} (hf : Axial s.Y s.Z f) (h : ℂ) :
    comm (s.U h) (M f) =
      (-I * h) • (M (s.S.d f) - M (s.T.d f) * D s.Y h) := by
  have hdz (j : ι) : comm (M f) (M (s.u j) * D (s.Z j) h) = 0 := by
    rw [cMul, cM, cFlip (M f), cDM, hf.2]
    simp
  rw [cFlip, U, cAdd, cSub, cMul, cSum, cFlip (M f) (D s.S h), cFlip (M f) (D s.T h),
    cFlip (M f) (D s.Y h), cDM, cDM, cDM, hf.1]
  simp only [hdz, Finset.sum_const_zero, map_zero, smul_zero, neg_zero, mul_zero,
    add_zero, neg_mul, smul_mul_assoc, smul_sub]
  abel

private theorem cU_momentum {X : Diff M} (hs : s.S.compatible X) (ht : s.T.compatible X)
    (hy : s.Y.compatible X) (hz : ∀ j, (s.Z j).compatible X)
    (hu : ∀ j, X.d (s.u j) = 0) (h : ℂ) :
    comm (s.U h) (D X h) = 0 := by
  have hdu (j : ι) : comm (D X h) (M (s.u j) * D (s.Z j) h) = 0 := by
    rw [cMul, cDM, hu, cD (hz j).symm]
    simp
  rw [cFlip, U, cAdd, cSub, cMul, cSum, cD hs.symm, cD ht.symm, cD hy.symm]
  simp [hdu]

theorem cU_Y (h : ℂ) : comm (s.U h) (D s.Y h) = 0 :=
  s.cU_momentum s.sy s.ty ⟨fun _ => rfl, fun _ => rfl⟩ (fun j => (s.yz j).symm)
    (fun j => (s.fu j).2.2.1) h

theorem cU_Z (k : ι) (h : ℂ) : comm (s.U h) (D (s.Z k) h) = 0 :=
  s.cU_momentum (s.sz k) (s.tz k) (s.yz k) (fun j => s.zz j k)
    (fun j => (s.fu j).2.2.2 k) h

theorem cU_beta (h : ℂ) : comm (s.U h) (∑ j, M (s.β j) * D (s.Z j) h) = 0 := by
  rw [cSum]
  apply Finset.sum_eq_zero
  intro j _
  rw [cMul, s.cU_coeff (s.fb j).2.2, (s.fb j).1, (s.fb j).2.1, s.cU_Z]
  simp

/-- Minus the Hessian in the direction (1,-D_Y), with coefficients
acting by multiplication on the left. -/
def form (h : ℂ) (φ : R) :=
  -M (s.S.d (s.S.d φ)) + (2:ℂ) • (M (s.S.d (s.T.d φ)) * D s.Y h) -
    M (s.T.d (s.T.d φ)) * D s.Y h * D s.Y h

theorem cUV {φ : R} (hf : Axial s.Y s.Z φ) (h A : ℂ) :
    comm (s.U h) (s.V h A φ) = (-I * h * A) • s.form h φ := by
  rw [V, cAdd, s.cU_beta, add_zero, cScale, cSub, cMul, s.cU_Y, mul_zero, add_zero,
    s.cU_coeff (hf.derivative s.ty s.tz), s.cU_coeff (hf.derivative s.sy s.sz),
    ← s.st.1, smul_mul_assoc, sub_mul, form]
  module

private theorem real_imag (X Y : Module.End ℂ H) :
    comm (X - I • Y) (X + I • Y) = (2 * I) • comm X Y := by
  simp only [Curvature.comm, sub_mul, add_mul, mul_add, mul_sub, mul_smul_comm, smul_mul_assoc]
  module

/-- Exact principal commutator (6.2), before freezing the coefficients. -/
theorem principal {φ : R} (hf : Axial s.Y s.Z φ) (h A : ℂ) :
    comm (s.Ps h A φ) (s.P h A φ) = (2 * h * A) • s.form h φ := by
  rw [P, Ps, real_imag, s.cUV hf, smul_smul]
  congr 1
  ring_nf
  rw [I_sq]
  ring

end Frame

section Pairing
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {N : R →ₐ[ℂ] Module.End ℂ E} (s : Frame ι N)

/-- Symmetry on the common domain. -/
def Sym (F : Module.End ℂ E) : Prop := ∀ x y, ⟪F x, y⟫_ℂ = ⟪x, F y⟫_ℂ

namespace Sym
variable {F G : Module.End ℂ E}

theorem momentum {X : Diff N} (hx : ∀ x y, ⟪X.op x, y⟫_ℂ = -⟪x, X.op y⟫_ℂ)
    (h : ℝ) : Sym (D X h) := by
  intro x y
  simp only [D, LinearMap.smul_apply, inner_smul_left, inner_smul_right, hx,
    map_mul, map_neg, conj_I, conj_ofReal]
  ring

private theorem add (hf : Sym F) (hg : Sym G) : Sym (F + G) := by
  intro x y
  simp only [LinearMap.add_apply, inner_add_left, inner_add_right, hf x y, hg x y]

private theorem sub (hf : Sym F) (hg : Sym G) : Sym (F - G) := by
  intro x y
  simp only [LinearMap.sub_apply, inner_sub_left, inner_sub_right, hf x y, hg x y]

private theorem scale (hf : Sym F) (a : ℝ) : Sym ((a : ℂ) • F) := by
  intro x y
  simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, conj_ofReal, hf x y]

private theorem mul (hf : Sym F) (hg : Sym G) (hc : comm F G = 0) : Sym (F * G) := by
  intro x y
  rw [Module.End.mul_apply, hf, hg, ← Module.End.mul_apply, ← sub_eq_zero.mp hc]

private theorem coeff {X : Diff N} {f : R} {h : ℂ}
    (hf : Sym (N f)) (hx : Sym (D X h)) (hd : X.d f = 0) : Sym (N f * D X h) := by
  apply hf.mul hx
  rw [cFlip, cDM, hd]
  simp

private theorem sum [Fintype ι] {G : ι → Module.End ℂ E} (hg : ∀ j, Sym (G j)) :
    Sym (∑ j, G j) := by
  intro x y
  simp only [LinearMap.sum_apply, sum_inner, inner_sum, hg _ x y]

end Sym

/-- Move one Y momentum to the opposite input. No second Y derivative
is needed in a bound on the quadratic form. -/
theorem Frame.pairing {φ : R} (hf : Axial s.Y s.Z φ)
    (hy : ∀ x y, ⟪s.Y.op x, y⟫_ℂ = -⟪x, s.Y.op y⟫_ℂ)
    (h : ℝ) (w : E) :
    ⟪s.form h φ w, w⟫_ℂ = -⟪N (s.S.d (s.S.d φ)) w, w⟫_ℂ +
      2 * ⟪N (s.S.d (s.T.d φ)) (D s.Y h w), w⟫_ℂ -
      ⟪N (s.T.d (s.T.d φ)) (D s.Y h w), D s.Y h w⟫_ℂ := by
  have hsym := Sym.momentum (X := s.Y) hy h
  have hf' := ((hf.derivative s.ty s.tz).derivative s.ty s.tz).1
  have hcomm (x : E) :
      N (s.T.d (s.T.d φ)) (D s.Y h x) = D s.Y h (N (s.T.d (s.T.d φ)) x) := by
    simp only [D, LinearMap.smul_apply, map_smul, s.Y.leibniz, hf', map_zero,
      LinearMap.zero_apply, zero_add]
  simp only [form, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, Module.End.mul_apply, inner_sub_left, inner_add_left,
    inner_neg_left, inner_smul_left, map_ofNat]
  rw [hcomm, hsym]

variable [Fintype ι]

/-- Real multiplication operators and symmetric coordinate momenta
give the proposed formal adjoint, since all products here commute. -/
theorem Frame.adjoint {φ : R} (hf : Axial s.Y s.Z φ) {h : ℝ} (A : ℝ)
    (hs : Sym (D s.S h)) (ht : Sym (D s.T h)) (hy : Sym (D s.Y h))
    (hz : ∀ j, Sym (D (s.Z j) h)) (hu : ∀ j, Sym (N (s.u j)))
    (hb : ∀ j, Sym (N (s.β j))) (hfs : Sym (N (s.S.d φ))) (hft : Sym (N (s.T.d φ)))
    (x y : E) : ⟪s.P h A φ x, y⟫_ℂ = ⟪x, s.Ps h A φ y⟫_ℂ := by
  have hr : Sym (s.U h) := by
    apply (hs.sub (ht.mul hy (cD s.ty h))).add
    exact Sym.sum fun j => (hu j).coeff (hz j) ((s.fu j).2.2.2 j)
  have hi : Sym (s.V h A φ) := by
    apply (((hft.coeff hy (hf.derivative s.ty s.tz).1).sub hfs).scale A).add
    exact Sym.sum fun j => (hb j).coeff (hz j) ((s.fb j).2.2.2 j)
  simp only [P, Ps, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_I, hr x y, hi x y]
  ring

/-- Divide by 2hA and take the real part in the original L² pairing. -/
theorem Frame.energy {φ : R} (hf : Axial s.Y s.Z φ)
    (hy : ∀ x y, ⟪s.Y.op x, y⟫_ℂ = -⟪x, s.Y.op y⟫_ℂ)
    {h A : ℝ} (hh : 0 < h) (ha : 0 < A) (w : E) :
    (⟪comm (s.Ps h A φ) (s.P h A φ) w, w⟫_ℂ).re / (2 * h * A) =
      -(⟪N (s.S.d (s.S.d φ)) w, w⟫_ℂ).re +
      2 * (⟪N (s.S.d (s.T.d φ)) (D s.Y h w), w⟫_ℂ).re -
      (⟪N (s.T.d (s.T.d φ)) (D s.Y h w), D s.Y h w⟫_ℂ).re := by
  rw [s.principal hf, LinearMap.smul_apply, inner_smul_left, s.pairing hf hy]
  simp only [map_mul, map_ofNat, conj_ofReal, mul_re, mul_im, ofReal_re, ofReal_im,
    re_ofNat, im_ofNat, sub_re, add_re, neg_re, zero_mul, mul_zero, sub_zero, add_zero]
  field_simp

omit [Fintype ι] in
private theorem freeze {x y z : E} (c : ℝ) {ε : ℝ}
    (hx : ‖z - (c : ℂ) • x‖ ≤ ε) (hy : ‖y‖ ≤ 1) :
    |(⟪z, y⟫_ℂ).re - c * (⟪x, y⟫_ℂ).re| ≤ ε := by
  have h := (Complex.abs_re_le_norm ⟪z - (c : ℂ) • x, y⟫_ℂ).trans
    ((norm_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans hx))
  simpa only [inner_sub_left, inner_smul_left, conj_ofReal, sub_re, mul_re,
    ofReal_re, ofReal_im, zero_mul, sub_zero] using h

/-- Local coefficient bounds around the center (20,8,2) suffice for
the model part of (6.2). The error bound is independent of h and A. -/
theorem Frame.frozen {φ : R} (hf : Axial s.Y s.Z φ)
    (hy : ∀ x y, ⟪s.Y.op x, y⟫_ℂ = -⟪x, s.Y.op y⟫_ℂ)
    {h A ε : ℝ} (hh : 0 < h) (ha : 0 < A) {w : E}
    (hw : ‖w‖ ≤ 1) (hd : ‖D s.Y h w‖ ≤ 1)
    (hss : ‖N (s.S.d (s.S.d φ)) w - (20 : ℂ) • w‖ ≤ ε)
    (hsr : ‖N (s.S.d (s.T.d φ)) (D s.Y h w) - (8 : ℂ) • D s.Y h w‖ ≤ ε)
    (hrr : ‖N (s.T.d (s.T.d φ)) (D s.Y h w) - (2 : ℂ) • D s.Y h w‖ ≤ ε) :
    |(⟪comm (s.Ps h A φ) (s.P h A φ) w, w⟫_ℂ).re / (2 * h * A) -
      (-20 * ‖w‖ ^ 2 + 16 * (⟪D s.Y h w, w⟫_ℂ).re - 2 * ‖D s.Y h w‖ ^ 2)| ≤ 4 * ε := by
  rw [s.energy hf hy hh ha]
  have h₁ := freeze 20 hss hw
  have h₂ := freeze 8 hsr hw
  have h₃ := freeze 2 hrr hd
  have hn (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [hn] at h₁ h₃
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

end Pairing
end
end OnePatch.Model
#print axioms OnePatch.Model.Frame.principal
#print axioms OnePatch.Model.Frame.adjoint
#print axioms OnePatch.Model.Frame.energy
#print axioms OnePatch.Model.Frame.frozen
