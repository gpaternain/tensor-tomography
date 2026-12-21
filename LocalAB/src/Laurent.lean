import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Filter Set Topology
open scoped ComplexConjugate

/-!
# Negative Laurent coefficients and polynomial reconstruction

The variable η is real. The coefficient space may be a space of functions
in the base variables. Genuine convergence of a series is expressed by
HasSum. The Taylor terms are real continuous multilinear maps evaluated
on the diagonal, with complex values allowed.
-/
namespace OnePatch.Laurent
noncomputable section

section Uniqueness
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The sum of a power series on a punctured interval determines its
constant coefficient. No convergence assumption at the centre is needed. -/
private theorem constant_zero {a : ℕ → W}
    (h : ∀ᶠ t : ℝ in 𝓝[≠] 0, HasSum (fun n => t^n • a n) 0) : a 0 = 0 := by
  let q : FormalMultilinearSeries ℝ ℝ W :=
    fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (a n)
  let f : ℝ → W := fun t => if t = 0 then a 0 else 0
  have hq (n : ℕ) : q.coeff n = a n := by
    simp [q, FormalMultilinearSeries.coeff]
  have hf : HasFPowerSeriesAt f q 0 := by
    rw [hasFPowerSeriesAt_iff]
    simp only [hq,zero_add]
    filter_upwards [eventually_nhdsWithin_iff.mp h] with t ht
    by_cases ht' : t = 0
    · subst t
      have hz := hasSum_single (f := fun n => (0 : ℝ)^n • a n) 0
        (fun n hn => by simp only [zero_pow hn, zero_smul])
      simpa [f] using hz
    · simpa only [f,if_neg ht'] using ht ht'
  have hlim : Tendsto f (𝓝[≠] 0) (𝓝 (0 : W)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (if_neg (show t ≠ 0 from ht)).symm
  simpa [f] using tendsto_nhds_unique
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim

/-- Uniqueness for vector-valued series by removing successive leading
terms. The real radius of vanishing may depend on all other parameters. -/
theorem coefficients_zero {a : ℕ → W}
    (h : ∀ᶠ t : ℝ in 𝓝[≠] 0, HasSum (fun n => t^n • a n) 0) (j : ℕ) :
    a j = 0 := by
  induction j generalizing a with
  | zero => exact constant_zero h
  | succ j ih =>
    refine ih (a := fun n => a (n+1)) ?_
    have h₀ := constant_zero h
    filter_upwards [h,self_mem_nhdsWithin] with t ht hne
    have he : t ≠ 0 := hne
    have hs := ((hasSum_nat_add_iff' 1).mpr ht).const_smul t⁻¹
    simpa only [Finset.sum_range_one, h₀, smul_zero, sub_zero, pow_succ',
      mul_smul, inv_smul_smul₀ he] using hs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The homogeneous Taylor term of order n. -/
def term (p : FormalMultilinearSeries ℝ E W) (n : ℕ) (z : E) := p n fun _ => z

theorem term_smul (p : FormalMultilinearSeries ℝ E W) (n : ℕ) (t : ℝ) (z : E) :
    term p n (t • z) = t^n • term p n z := by
  simpa [term] using (p n).map_smul_univ (fun _ => t) (fun _ => z)

/-- A globally finite series vanishing near zero vanishes everywhere.
Restrict it to each real line through the origin. -/
private theorem finite_zero {q : FormalMultilinearSeries ℝ E W} {N : ℕ}
    (hfin : ∀ n, N ≤ n → q n = 0)
    (hz : ∀ᶠ z in 𝓝 (0 : E), q.sum z = 0) (y : E) : q.sum y = 0 := by
  have ht : Tendsto (fun t : ℝ => t • y) (𝓝 0) (𝓝 (0 : E)) := by
    simpa using (continuous_id.smul (continuous_const (y := y))).continuousAt
      (x := (0 : ℝ)) |>.tendsto
  have hs : ∀ᶠ t : ℝ in 𝓝[≠] 0, HasSum (fun n => t^n • term q n y) 0 := by
    filter_upwards [(ht.eventually hz).filter_mono nhdsWithin_le_nhds] with t h
    rw [← h]
    exact (q.hasSum_of_finite hfin _).congr_fun fun n => (term_smul q n t y).symm
  exact (q.hasSum_of_finite hfin y).unique
    (hasSum_zero.congr_fun fun n => coefficients_zero hs n)

/-- Polynomial identity on any nonempty open patch, using the finite
change-of-origin formula. There is no finite-dimensional hypothesis. -/
theorem term_zero {p : FormalMultilinearSeries ℝ E W} {j : ℕ} {x : E}
    (h : ∀ᶠ z in 𝓝 x, term p j z = 0) (y : E) : term p j y = 0 := by
  let q : FormalMultilinearSeries ℝ E W := fun n => if n = j then p n else 0
  have hfin : ∀ n, j+1 ≤ n → q n = 0 := fun n hn => if_neg (Nat.ne_of_gt hn)
  have hq (z : E) : q.sum z = term p j z := by
    have hh := hasSum_single (f := fun n => term q n z) j
      (fun n hn => by simp [q,term,hn])
    exact (q.hasSum_of_finite hfin z).unique (by simpa [term,q] using hh)
  have hf : ∀ n, j+1 ≤ n → q.changeOrigin x n = 0 :=
    fun _ hn => q.changeOrigin_finite_of_finite hfin hn
  have hz : ∀ᶠ z in 𝓝 (0 : E), (q.changeOrigin x).sum z = 0 := by
    have ht : Tendsto (fun z => x + z) (𝓝 (0 : E)) (𝓝 x) := by
      simpa using ((continuous_const (y := x)).add continuous_id).continuousAt
        (x := (0 : E)) |>.tendsto
    filter_upwards [ht.eventually h] with z hz
    rw [q.changeOrigin_eval_of_finite hfin,hq,hz]
  have hh := finite_zero hf hz (y-x)
  rwa [q.changeOrigin_eval_of_finite hfin,add_sub_cancel,hq] at hh

end Uniqueness

section Residues
variable {W B : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- On the contour one may take B to be a space of W-valued boundary
functions. T multiplies by t, monomial k w stands for t^k w, and R is
the normalized contour integral. Only these two identities are needed. -/
structure Contour (W B : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup B] [NormedSpace ℂ B] where
  T : B →L[ℂ] B
  R : B →L[ℂ] W
  monomial : ℤ → W → B
  shift : ∀ k w, T (monomial k w) = monomial (k+1) w
  residue : ∀ k w, R (monomial k w) = if k = -1 then w else 0

namespace Contour
variable (C : Contour W B)

/-- Convergence of the Laurent series in the contour norm. -/
def Expansion (m : ℕ) (a : ℕ → W) (U : B) : Prop :=
  HasSum (fun n : ℕ => C.monomial ((m : ℤ) - 1 - n) (a n)) U

theorem shift_power (j : ℕ) (k : ℤ) (w : W) :
    (C.T^j) (C.monomial k w) = C.monomial (k+j) w := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,ih,C.shift,Nat.cast_succ,add_assoc]

/-- Extract the j-th negative coefficient of the Laurent expansion by
multiplication on the contour and a single residue. -/
theorem extract {m : ℕ} {a : ℕ → W} {U : B} (h : C.Expansion m a U) (j : ℕ) :
    C.R ((C.T^j) U) = a (j+m) := by
  have hh := C.R.hasSum ((C.T^j).hasSum h)
  let f (n : ℕ) := C.R ((C.T^j) (C.monomial ((m : ℤ)-1-n) (a n)))
  have hf (n : ℕ) : f n = if n = j+m then a n else 0 := by
    unfold f
    rw [C.shift_power,C.residue]
    split_ifs <;> first | rfl | omega
  have hz : ∀ n, n ≠ j+m → f n = 0 := fun n hn => by rw [hf,if_neg hn]
  have he : C.R ((C.T^j) U) = f (j+m) := hh.unique (hasSum_single (j+m) hz)
  rwa [hf, if_pos rfl] at he

variable [CompleteSpace B]

/-- Apply the operator exponential of multiplication by -iηt, then R. -/
def transform (U : B) (η : ℝ) : W :=
  C.R (NormedSpace.exp ℂ (((η : ℂ) * -Complex.I) • C.T) U)

/-- The residue transform has the claimed convergent Taylor expansion
on the entire real axis. Continuity of R justifies both infinite sums. -/
theorem transform_series {m : ℕ} {a : ℕ → W} {U : B}
    (h : C.Expansion m a U) (η : ℝ) :
    HasSum (fun j : ℕ => η^j • (((-Complex.I)^j / (j.factorial : ℂ)) • a (j+m)))
      (C.transform U η) := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (((η : ℂ) * -Complex.I) • C.T)
  have hh := C.R.hasSum (((ContinuousLinearMap.apply ℂ B) U).hasSum hs)
  apply hh.congr_fun
  intro j
  change _ = C.R (((j.factorial : ℂ)⁻¹ • (((η : ℂ) * -Complex.I) • C.T)^j) U)
  rw [smul_pow,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    map_smul,map_smul,C.extract h,← Complex.coe_smul, Complex.ofReal_pow,smul_smul,smul_smul]
  congr 1
  ring

theorem negative_zero {m : ℕ} {a : ℕ → W} {U : B}
    (h : C.Expansion m a U)
    (hz : ∀ᶠ η : ℝ in 𝓝[≠] 0, C.transform U η = 0)
    (n : ℕ) (hn : m ≤ n) : a n = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  let c := fun j : ℕ => (-Complex.I)^j / (j.factorial : ℂ)
  have hs : ∀ᶠ η : ℝ in 𝓝[≠] 0,
      HasSum (fun j : ℕ => η^j • (c j • a (j+m))) 0 := by
    filter_upwards [hz] with η hη
    exact hη ▸ C.transform_series h η
  have hc : c j ≠ 0 := div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [add_comm]
  exact (smul_eq_zero.mp (coefficients_zero hs j)).resolve_left hc

end Contour
end Residues

section Reconstruction
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {p : FormalMultilinearSeries ℝ (ℝ × V) W}

/-- A vanishing patch in the slice s=1 suffices. Homogeneity first
gives an open cone and polynomial identity then gives all arguments. -/
theorem slice_zero {n : ℕ} (hz : ∀ᶠ b in 𝓝 (0 : V), term p n (1,b) = 0)
    (z : ℝ × V) : term p n z = 0 := by
  let e : ℝ × V := (1,0)
  let f (u : ℝ × V) := u.1⁻¹ • u.2
  have h₁ : e.1 ≠ 0 := one_ne_zero
  have hc : ContinuousAt f e :=
    (continuousAt_fst.inv₀ h₁).smul continuousAt_snd
  have he : f e = 0 := by simp [f,e]
  apply term_zero (x := e)
  filter_upwards [hc.tendsto.eventually (he.symm ▸ hz : ∀ᶠ b in 𝓝 (f e), term p n (1,b) = 0),
    (show ContinuousAt Prod.fst e from continuousAt_fst).eventually_ne h₁] with u hu hne
  have hu' : u.1 • ((1,f u) : ℝ × V) = u := by
    apply Prod.ext <;> simp [f,smul_inv_smul₀ hne]
  exact (congrArg (term p n) hu'.symm).trans (by rw [term_smul,hu,smul_zero])

/-- Homogeneous extension in the real variable y. For m = 0 the
exponent is genuinely -1, and the final sum is empty. -/
def extend (m : ℕ) (f : ℝ × V → W) (y : ℝ) (z : ℝ × V) : W :=
  y^((m : ℤ)-1) • f (y⁻¹ • z)

/-- Reconstruct the original cone from the surviving terms. -/
theorem reconstruct {m : ℕ} {f : ℝ × V → W}
    (hf : HasFPowerSeriesAt f p 0)
    (hz : ∀ n ≥ m, ∀ z, term p n z = 0) :
    ∀ᶠ u in 𝓝 (0 : ℝ × V), ∀ (y : ℝ) (z : ℝ × V), y ≠ 0 → y⁻¹ • z = u →
      extend m f y z = ∑ n ∈ Finset.range m, y^(m-1-n) • term p n z := by
  filter_upwards [hf.eventually_hasSum] with u hu
  intro y z hy he
  have heq : f u = ∑ n ∈ Finset.range m, term p n u := by
    rw [zero_add] at hu
    exact hu.unique (hasSum_sum_of_ne_finset_zero fun n hn =>
      hz n (le_of_not_gt (fun h => hn (Finset.mem_range.mpr h))) u)
  rw [extend,he,heq,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [← he,term_smul,smul_smul]
  have hh := Finset.mem_range.mp hn
  have hi : ((m - 1 - n : ℕ) : ℤ) = (m : ℤ) - 1 - n := by omega
  rw [← zpow_natCast y (m-1-n),hi,zpow_sub₀ hy ((m : ℤ)-1) n, zpow_natCast,div_eq_mul_inv,inv_pow]

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]

/-- Final implication of the Laurent argument. The contour expansion
and vanishing of its transform are local in b. No complex b values
or nonzero interval uniform in b are required for this implication. -/
theorem from_transform (C : Contour W B) {m : ℕ} {f : ℝ × V → W}
    (hf : HasFPowerSeriesAt f p 0) (U : V → B)
    (hU : ∀ᶠ b in 𝓝 (0 : V), C.Expansion m (fun n => term p n (1,b)) (U b))
    (hK : ∀ᶠ b in 𝓝 (0 : V), ∀ᶠ η : ℝ in 𝓝[≠] 0, C.transform (U b) η = 0) :
    ∀ᶠ u in 𝓝 (0 : ℝ × V), ∀ (y : ℝ) (z : ℝ × V), y ≠ 0 → y⁻¹ • z = u →
      extend m f y z = ∑ n ∈ Finset.range m, y^(m-1-n) • term p n z := by
  apply reconstruct hf
  intro n hn
  apply slice_zero
  filter_upwards [hU,hK] with b hb hk
  exact C.negative_zero hb hk n hn

end Reconstruction

namespace Circle
open Real MeasureTheory
open scoped BoundedContinuousFunction

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {r : ℝ}

/-- The usual positively oriented parametrization. -/
def point (r θ : ℝ) : ℂ := r * Complex.exp (θ * Complex.I)

theorem point_ne (hr : 0 < r) (θ : ℝ) : point r θ ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)

theorem point_norm (hr : 0 < r) (θ : ℝ) : ‖point r θ‖ = r := by
  rw [point,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_of_nonneg hr.le]

def power (hr : 0 < r) (k : ℤ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun θ => point r θ ^ k)
    ((show Continuous (point r) by unfold point; fun_prop).zpow₀ k (fun θ => Or.inl (point_ne hr θ)))
    (r^k) (fun θ => by rw [norm_zpow, point_norm hr])

def multiply (hr : 0 < r) : (ℝ →ᵇ W) →L[ℂ] (ℝ →ᵇ W) :=
  LinearMap.mkContinuous
    { toFun := fun f => power hr 1 • f
      map_add' := fun _ _ => smul_add _ _ _
      map_smul' := by
        intro c f
        ext θ
        exact smul_comm (power hr 1 θ) c (f θ) }
    ‖power hr 1‖ (fun _ => norm_smul_le _ _)

theorem multiply_apply (hr : 0 < r) (f : ℝ →ᵇ W) (θ : ℝ) :
    multiply hr f θ = point r θ • f θ := by
  change (point r θ ^ (1 : ℤ)) • f θ = _
  rw [zpow_one]

def mono (hr : 0 < r) (k : ℤ) (w : W) : ℝ →ᵇ W :=
  power hr k • BoundedContinuousFunction.const ℝ w

theorem mono_apply (hr : 0 < r) (k : ℤ) (w : W) (θ : ℝ) :
    mono hr k w θ = (point r θ ^ k) • w := rfl

theorem shift (hr : 0 < r) (k : ℤ) (w : W) :
    multiply hr (mono hr k w) = mono hr (k+1) w := by
  ext θ
  rw [multiply_apply,mono_apply,mono_apply,zpow_add₀ (point_ne hr θ),zpow_one,
    smul_smul,mul_comm]

/-- Integration over one period as a bounded operator. -/
def integrate : (ℝ →ᵇ W) →L[ℂ] W :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ θ in (0 : ℝ)..(2*π), f θ
      map_add' := fun f g => intervalIntegral.integral_add
        (f.continuous.intervalIntegrable _ _) (g.continuous.intervalIntegrable _ _)
      map_smul' := fun c f => intervalIntegral.integral_smul c f }
    |2*π-0| (by
      intro f
      rw [mul_comm |2*π-0|]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => f.norm_coe_le_norm θ)

def average : (ℝ →ᵇ W) →L[ℂ] W := ((2*π : ℝ) : ℂ)⁻¹ • integrate

theorem integral_power (k : ℤ) (hk : k ≠ 0) (r : ℝ) :
    (∫ θ in (0 : ℝ)..(2*π), point r θ ^ k) = 0 := by
  have h (θ : ℝ) : point r θ ^ k =
      (r : ℂ)^k * Complex.exp ((k * Complex.I) * θ) := by
    rw [point,mul_zpow,← Complex.exp_int_mul]
    congr 2
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,integral_exp_mul_complex
    (mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero)]
  rw [show (k * Complex.I) * ((2 * π : ℝ) : ℂ) = k * (2 * (π : ℂ) * Complex.I)
      by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  simp

variable [CompleteSpace W]

theorem average_mono (hr : 0 < r) (k : ℤ) (w : W) :
    average (mono hr k w) = if k = 0 then w else 0 := by
  change ((2 * π : ℝ) : ℂ)⁻¹ • (∫ θ in (0 : ℝ)..(2*π), mono hr k w θ) = _
  simp_rw [mono_apply]
  by_cases hk : k = 0
  · have hh : ((2*π : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num) pi_pos).ne'
    rw [if_pos hk,hk]
    simp only [zpow_zero,one_smul,intervalIntegral.integral_const,sub_zero]
    rw [← Complex.coe_smul,inv_smul_smul₀ hh]
  · rw [if_neg hk,intervalIntegral.integral_smul_const,integral_power k hk,zero_smul,smul_zero]

/-- The concrete contour satisfies the two identities of Contour. -/
def circle (hr : 0 < r) : Contour W (ℝ →ᵇ W) where
  T := multiply hr
  R := average.comp (multiply hr)
  monomial := mono hr
  shift := shift hr
  residue := by
    intro k w
    rw [ContinuousLinearMap.comp_apply,shift,average_mono]
    split_ifs <;> first | rfl | omega

theorem exp_apply (hr : 0 < r) (U : ℝ →ᵇ W) (c : ℂ) (θ : ℝ) :
    NormedSpace.exp ℂ (c • multiply hr) U θ =
    Complex.exp (c * point r θ) • U θ := by
  have hp (j : ℕ) :
      ((c • multiply hr)^j) U θ = (c * point r θ)^j • U θ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,
        BoundedContinuousFunction.smul_apply,multiply_apply,ih,pow_succ',smul_smul,smul_smul,
        mul_assoc]
  rw [Complex.exp_eq_exp_ℂ]
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • multiply (W := W) hr)
  have he := ((BoundedContinuousFunction.evalCLM ℂ θ).hasSum
    (((ContinuousLinearMap.apply ℂ (ℝ →ᵇ W)) U).hasSum hs))
  apply he.unique
  apply ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c * point r θ)).smul_const (U θ)).congr_fun
  intro j
  change (((j.factorial : ℂ)⁻¹ • (c • multiply hr)^j) U θ) = _
  rw [ContinuousLinearMap.smul_apply,BoundedContinuousFunction.smul_apply,hp,smul_smul]
  rfl

/-- The normalized integral after substituting t = r exp(iθ). The
factor t is the Jacobian after cancellation of i. -/
def integral (r : ℝ) (U : ℝ →ᵇ W) (η : ℝ) : W :=
  (2*π : ℝ)⁻¹ • (∫ θ in (0 : ℝ)..(2*π), point r θ •
    (Complex.exp (-Complex.I * point r θ * η) • U θ))

theorem transform_eq_integral (hr : 0 < r) (U : ℝ →ᵇ W) (η : ℝ) :
    (circle hr).transform U η = integral r U η := by
  change ((2*π : ℝ) : ℂ)⁻¹ • (∫ θ in (0 : ℝ)..(2*π),
    multiply hr (NormedSpace.exp ℂ (((η : ℂ) * -Complex.I) • multiply hr) U) θ) = _
  rw [← Complex.ofReal_inv,Complex.coe_smul]
  unfold integral
  simp_rw [multiply_apply,exp_apply]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [show (η : ℂ) * -Complex.I * point r θ = -Complex.I * point r θ * η by ring]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Laurent series in the uniform norm on the contour. -/
def boundary (hr : 0 < r) (m : ℕ) (p : FormalMultilinearSeries ℝ (ℝ × V) W)
    (b : V) : ℝ →ᵇ W :=
  ∑' n : ℕ, mono hr ((m : ℤ)-1-n) (term p n (1,b))

theorem expansion (hr : 0 < r) (m : ℕ) (p : FormalMultilinearSeries ℝ (ℝ × V) W)
    (b : V) (h : r⁻¹ • ((1,b) : ℝ × V) ∈ EMetric.ball 0 p.radius) :
    (circle hr).Expansion m (fun n => term p n (1,b)) (boundary hr m p b) := by
  let z : ℝ × V := (1,b)
  have hs : Summable fun n => r ^ ((m : ℤ)-1) * ‖term p n (r⁻¹ • z)‖ :=
    (p.summable_norm_apply h).mul_left _
  apply Summable.hasSum
  apply Summable.of_norm_bounded _ hs
  intro n
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro θ
  change ‖mono hr ((m : ℤ)-1-n) (term p n z) θ‖ ≤ _
  rw [mono_apply,norm_smul,norm_zpow,point_norm hr,term_smul,norm_smul,norm_pow,
    Real.norm_of_nonneg (inv_pos.mpr hr).le,zpow_sub₀ hr.ne' ((m : ℤ)-1) n,
    zpow_natCast,div_eq_mul_inv,inv_pow,mul_assoc]

/-- The actual circle integral has the factorially weighted Taylor
series asserted in the manuscript, with the usual sign convention. -/
theorem integral_series (hr : 0 < r) (m : ℕ)
    (p : FormalMultilinearSeries ℝ (ℝ × V) W) (b : V)
    (h : r⁻¹ • ((1,b) : ℝ × V) ∈ EMetric.ball 0 p.radius) (η : ℝ) :
    HasSum (fun j : ℕ => η^j • (((-Complex.I)^j / (j.factorial : ℂ)) •
      term p (j+m) (1,b))) (integral r (boundary hr m p b) η) := by
  rw [← transform_eq_integral hr]
  exact (circle hr).transform_series (expansion hr m p b h) η

/-- A polynomial in the contour variable contributes zero. The terms
are ordered by decreasing exponent, from N-1 through 0. -/
theorem polynomial_source (hr : 0 < r) (N : ℕ) (a : ℕ → W) (η : ℝ) :
    integral r (∑ n ∈ Finset.range N, mono hr ((N : ℤ)-1-n) (a n)) η = 0 := by
  let f (n : ℕ) := if n < N then a n else 0
  let U := ∑ n ∈ Finset.range N, mono hr ((N : ℤ)-1-n) (a n)
  have he : (circle hr).Expansion N f U := by
    let g (n : ℕ) := mono hr ((N : ℤ)-1-n) (f n)
    have hzero : ∀ n ∉ Finset.range N, g n = 0 := by
      intro n hn
      ext θ
      simp [g,mono_apply,f,show ¬n < N from fun h => hn (Finset.mem_range.mpr h)]
    have he' : (∑ n ∈ Finset.range N, g n) = U := by
      apply Finset.sum_congr rfl
      intro n hn
      simp [g,f,Finset.mem_range.mp hn]
    rw [← he']
    exact hasSum_sum_of_ne_finset_zero hzero
  rw [← transform_eq_integral hr]
  apply ((circle hr).transform_series he η).unique
  exact hasSum_zero.congr_fun (fun n => by simp [f, Nat.not_lt.mpr (Nat.le_add_left N n)])

omit [CompleteSpace W] in
/-- Any sufficiently large fixed radius works on a common real slope
neighbourhood. -/
theorem large_radius {p : FormalMultilinearSeries ℝ (ℝ × V) W} {f : ℝ × V → W}
    (hf : HasFPowerSeriesAt f p 0) :
    ∀ᶠ r : ℝ in atTop, 0 < r ∧
      ∀ᶠ b in 𝓝 (0 : V), r⁻¹ • ((1,b) : ℝ × V) ∈ EMetric.ball 0 p.radius := by
  have ht : Tendsto (fun t : ℝ => t⁻¹ • ((1,0) : ℝ × V)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul
      (tendsto_const_nhds (x := ((1,0) : ℝ × V)))
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    ht.eventually (EMetric.ball_mem_nhds (0 : ℝ × V) hf.radius_pos)] with t ht0 ht'
  have hc : Continuous (fun b : V => t⁻¹ • ((1,b) : ℝ × V)) :=
    continuous_const.smul (continuous_const.prodMk continuous_id)
  exact ⟨ht0,hc.continuousAt.tendsto.eventually (EMetric.isOpen_ball.eventually_mem ht')⟩

/-- The conclusion for the actual parametrized circle integral. The
input beyond analyticity is precisely local vanishing of that integral.
The coefficient space W may, for example, be a complex L² space. -/
theorem reconstruction {p : FormalMultilinearSeries ℝ (ℝ × V) W} {f : ℝ × V → W}
    {m : ℕ} (hf : HasFPowerSeriesAt f p 0) (hr : 0 < r)
    (hlarge : ∀ᶠ b in 𝓝 (0 : V), r⁻¹ • ((1,b) : ℝ × V) ∈ EMetric.ball 0 p.radius)
    (hK : ∀ᶠ b in 𝓝 (0 : V), ∀ᶠ η : ℝ in 𝓝[≠] 0,
      integral r (boundary hr m p b) η = 0) :
    ∀ᶠ u in 𝓝 (0 : ℝ × V), ∀ (y : ℝ) (z : ℝ × V), y ≠ 0 → y⁻¹ • z = u →
      extend m f y z = ∑ n ∈ Finset.range m, y^(m-1-n) • term p n z := by
  apply from_transform (circle hr) hf (boundary hr m p)
    (hlarge.mono fun b hb => expansion hr m p b hb)
  filter_upwards [hK] with b hb
  filter_upwards [hb] with η hη
  rw [transform_eq_integral,hη]

/-- At the positive real point of the contour the defining Laurent
series agrees with the original homogeneous function. -/
theorem boundary_at_zero (hr : 0 < r) (m : ℕ)
    {p : FormalMultilinearSeries ℝ (ℝ × V) W} {f : ℝ × V → W}
    {ρ : ENNReal} (hf : HasFPowerSeriesOnBall f p 0 ρ)
    (b : V) (h : r⁻¹ • ((1,b) : ℝ × V) ∈ EMetric.ball 0 ρ) :
    boundary hr m p b 0 = extend m f r (1,b) := by
  have h₁ := expansion hr m p b (EMetric.ball_subset_ball hf.r_le h)
  have h₂ := ((BoundedContinuousFunction.evalCLM ℂ (0 : ℝ)).hasSum h₁)
  have hs := (hf.hasSum h).const_smul (r^((m : ℤ)-1))
  rw [zero_add] at hs
  apply h₂.unique
  apply hs.congr_fun
  intro n
  change mono hr ((m : ℤ)-1-n) (term p n (1,b)) 0 =
    (r^((m : ℤ)-1)) • term p n (r⁻¹ • ((1,b) : ℝ × V))
  rw [mono_apply,show point r 0 = r by simp [point], ← Complex.ofReal_zpow,
    Complex.coe_smul,term_smul,smul_smul,zpow_sub₀ hr.ne' ((m : ℤ)-1) n,zpow_natCast,
    div_eq_mul_inv,inv_pow]

omit [CompleteSpace W] in
/-- Exponential type on the real frequency axis, for arbitrary bounded
continuous boundary values. -/
theorem integral_bound (hr : 0 < r) (U : ℝ →ᵇ W) (η : ℝ) :
    ‖integral r U η‖ ≤ r * (Real.exp (r*|η|) * ‖U‖) := by
  have hp : 0 < 2*π := mul_pos (by norm_num) pi_pos
  let A := r * (Real.exp (r*|η|) * ‖U‖)
  have hb (θ : ℝ) : ‖point r θ • (Complex.exp (-Complex.I * point r θ * η) • U θ)‖ ≤ A := by
    have hh : (-Complex.I * point r θ * η).re ≤ r * |η| := by
      apply (Complex.re_le_norm _).trans
      rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,point_norm hr,one_mul,Complex.norm_real,
        Real.norm_eq_abs]
    rw [norm_smul,norm_smul,point_norm hr,Complex.norm_exp]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.mpr hh)
      (U.norm_coe_le_norm θ) (norm_nonneg _) (Real.exp_pos _).le) hr.le
  rw [integral,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 2*π) (fun θ _ => hb θ)
  rw [sub_zero,abs_of_pos hp,mul_comm A] at hi
  exact (mul_le_mul_of_nonneg_left hi (inv_pos.mpr hp).le).trans_eq
    (inv_mul_cancel_left₀ hp.ne' A)

end Circle
end
end OnePatch.Laurent

#print axioms OnePatch.Laurent.Circle.integral_series
#print axioms OnePatch.Laurent.Circle.polynomial_source
#print axioms OnePatch.Laurent.Circle.large_radius
#print axioms OnePatch.Laurent.Circle.boundary_at_zero
#print axioms OnePatch.Laurent.Circle.integral_bound
#print axioms OnePatch.Laurent.Circle.reconstruction
