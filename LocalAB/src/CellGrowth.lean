import CellBridge
import Dyadic
import OrderedChoice

/-!
# Removing the scaled weights on fixed interior patches

The input `Interior` is a positive-frequency geometric covering estimate.
Its right side uses unweighted box data, with the factor R for the
Jacobian from r to η. No polynomial or weighted bound on those data
is assumed. We derive that bound by applying the abstract cell estimate,
recover both signs by reflection, and deduce the test-function support
criterion.
-/

open MeasureTheory Real Set
namespace OnePatch.Growth
open Bridge Combined
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] {C T : ℝ}
    {W : Type*} [NormedAddCommGroup W]

/-- The interior patch can be covered at large dyadic frequencies by
a fixed number of boxes, with d₀ bounded away from zero. The last
inequality accounts for the Jacobian of the change of coordinates
and the inclusion of K in the tuple of box data. -/
def Interior (b : Boxes Ω ι C T) (f : ℝ → W) :=
  ∃ (l₀ n : ℕ) (A D : ℝ), 0 ≤ A ∧ 0 ≤ D ∧ ∀ l : ℕ, l₀ ≤ l →
    let R := (2 : ℝ)^l
    ∃ i : Fin n → ι, (∀ t, b.L 0 (i t) ≤ A * R^2) ∧
      (∫ η in Icc R (2*R), ‖f η‖^2) ≤
        D * R * ∑ t, ∫ x, b.g (i t) x ∂(b.μ (i t))

theorem scale (b : Boxes Ω ι C T) (j : ℕ) (i : ι) :
    b.L 0 i = 2^j * b.L j i := by
  induction j with
  | zero => simp
  | succ j h =>
    rw [h, b.scale j i, pow_succ, mul_assoc]

theorem remove_weight (b : Boxes Ω ι C T) {A R : ℝ} {i : ι} {j : ℕ}
    (ha : 0 ≤ A) (hl : b.L 0 i ≤ A * R^2) (hj : R^2 ≤ 2^j) :
    (∫ x, b.g i x ∂(b.μ i)) ≤ exp (8*A) * M b j ^ 2 := by
  have hL : b.L j i ≤ A := by
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2^j)
    rw [← scale, mul_comm ((2 : ℝ)^j)]
    exact hl.trans (mul_le_mul_of_nonneg_left hj ha)
  have hm : score b j i ≤ M b j :=
    (le_ciSup (f := score b j) (b.uniform j) i).trans (le_max_right _ _)
  have hs : 0 ≤ score b j i := sqrt_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hs hm 2) (exp_pos (8*A)).le)
  unfold score Selection.mass
  rw [Real.sq_sqrt (integral_nonneg fun x => mul_nonneg (exp_pos _).le (b.data i x)),
    ← integral_const_mul]
  apply integral_mono (b.int i) ((b.wint j i).const_mul _)
  intro x
  dsimp only
  rw [← mul_assoc, ← exp_add]
  apply le_mul_of_one_le_left (b.data i x)
  apply one_le_exp
  linarith [mul_le_mul_of_nonneg_left (b.weight i x).2 (b.pos j i)]

/-- Norm symmetry, supplied in the application by conjugation. -/
theorem reflect {f : ℝ → W} (hf : Continuous f) (he : ∀ η, ‖f (-η)‖ = ‖f η‖)
    (l : ℕ) :
    (∫ η in Dyadic.shell l, ‖f η‖^2) =
      2 * ∫ η in Icc ((2:ℝ)^l) (2*2^l), ‖f η‖^2 := by
  let R := (2:ℝ)^l
  have hr : 0 < R := by unfold R; positivity
  have hs : Dyadic.shell l = Icc R (2*R) ∪ Icc (-(2*R)) (-R) := by
    ext x
    change R ≤ |x| ∧ |x| ≤ (2:ℝ)^(l+1) ↔ _
    rw [pow_succ', abs_le]
    simp only [mem_union, mem_Icc]
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
      change R ≤ x ∧ -(2*R) ≤ x ∧ x ≤ 2*R ↔ _
      constructor
      · exact fun a => Or.inl ⟨a.1,a.2.2⟩
      · rintro (a|a)
        · exact ⟨a.1, by linarith, a.2⟩
        · linarith [a.2]
    · rw [abs_of_nonpos h]
      change R ≤ -x ∧ -(2*R) ≤ x ∧ x ≤ 2*R ↔ _
      constructor
      · exact fun a => Or.inr ⟨a.2.1, by linarith [a.1]⟩
      · rintro (a|a)
        · linarith [a.1]
        · exact ⟨by linarith [a.2], a.1, by linarith⟩
  have hd : Disjoint (Icc R (2*R)) (Icc (-(2*R)) (-R)) := by
    exact disjoint_left.mpr fun _ h k => by linarith [h.1,k.2]
  rw [hs, setIntegral_union hd measurableSet_Icc
    ((hf.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    ((hf.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc),
    two_mul (∫ η in Icc ((2:ℝ)^l) (2*2^l), ‖f η‖^2)]
  apply congrArg ((∫ η in Icc R (2*R), ‖f η‖^2) + ·)
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
    ← integral_neg_eq_self]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [indicator, mem_Icc, neg_le_neg_iff, he, and_comm, R]


variable [Nonempty ι] {L₀ R₀ : ℝ}

theorem shells_of_exclusion (b : Boxes Ω ι C T)
    (hc : 0 < C) (ht : 0 ≤ T) (hr : 8*T*R₀ ≤ L₀) (h₀ : 0 ≤ L₀)
    (hnone : NoSelected b L₀ R₀)
    {f : ℝ → W} (hf : Continuous f) (he : ∀ η, ‖f (-η)‖ = ‖f η‖)
    (hv : Interior b f) :
    ∃ (k : ℕ) (P : ℝ), ∀ l : ℕ, (∫ η in Dyadic.shell l, ‖f η‖^2) ≤ P * ((2:ℝ)^l)^k := by
  obtain ⟨k,hk⟩ := polynomial_of_exclusion b hc ht hr h₀ hnone
  obtain ⟨l₀,n,A,D,ha,hd,hcov⟩ := hv
  let U := 2*D*n*exp (8*A)*(M b 0 * 2^k)^2
  let p := fun l => ∫ η in Dyadic.shell l, ‖f η‖^2
  have hp (l : ℕ) : 0 ≤ p l := integral_nonneg fun _ => sq_nonneg _
  let V := ∑ l ∈ Finset.range l₀, p l
  refine ⟨4*k+1, max U V, fun l => ?_⟩
  have hR : 1 ≤ (2:ℝ)^l := one_le_pow₀ (by norm_num)
  by_cases h : l₀ ≤ l
  · let R := (2:ℝ)^l
    obtain ⟨i,hi,hg⟩ := hcov l h
    obtain ⟨j,hj,_,hm⟩ := hk R hR
    have hm' : 0 ≤ M b j := hc.le.trans (le_max_left _ _)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ =>
      (remove_weight b ha (hi t) hj).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm' hm 2) (exp_pos _).le))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [reflect hf he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left U V) (by positivity))
    refine (mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left
      hsum (by positivity))) zero_le_two).trans_eq ?_
    unfold U R
    rw [mul_pow (2:ℝ) _ k, ← pow_mul _ 2 k, mul_comm 2 k, pow_mul _ k 2, pow_succ _ (4*k), mul_comm 4 k, pow_mul _ k 4]
    ring
  · have hle : p l ≤ V := Finset.single_le_sum (f := p)
      (fun a _ => hp a) (Finset.mem_range.mpr (lt_of_not_ge h))
    exact (hle.trans (le_max_right U V)).trans (le_mul_of_one_le_right
      ((hp l).trans (hle.trans (le_max_right _ _))) (one_le_pow₀ hR))


theorem weighted_of_exclusion (b : Boxes Ω ι C T)
    (hc : 0 < C) (ht : 0 ≤ T) (hr : 8*T*R₀ ≤ L₀) (h₀ : 0 ≤ L₀)
    (hnone : NoSelected b L₀ R₀)
    {f : ℝ → W} (hf : Continuous f) (he : ∀ η, ‖f (-η)‖ = ‖f η‖)
    (hv : Interior b f) :
    ∃ k : ℕ, Integrable (fun η => (Dyadic.weight k η * ‖f η‖)^2) := by
  obtain ⟨k,_,hk⟩ := shells_of_exclusion b hc ht hr h₀ hnone hf he hv
  exact ⟨k, Dyadic.weighted hf hk⟩

/-- The same polynomial exponent works for all exterior tests. -/
theorem support_of_exclusion [NormedSpace ℂ W] [CompleteSpace W] {μ : Measure ℝ} [SFinite μ]
    (d : Gaussian.Data W μ T) (b : Boxes Ω ι C T)
    (hc : 0 < C) (ht : 0 < T) (hr : 8*T*R₀ ≤ L₀) (h₀ : 0 ≤ L₀)
    (hnone : NoSelected b L₀ R₀)
    (he : ∀ η, ‖d.K (-η)‖ = ‖d.K η‖) (hv : Interior b d.K) :
    ∃ k : ℕ, ∀ ψ : ℝ → ℂ, Integrable ψ → Continuous ψ →
      (∀ t, ψ t ≠ 0 → 2*T ≤ |t|) →
      Integrable (fun η => (‖Gaussian.test ψ η‖ / Dyadic.weight k η)^2) →
      (∫ η, Gaussian.test ψ η • d.K η) = 0 := by
  obtain ⟨k,hk⟩ := weighted_of_exclusion b hc ht.le hr h₀ hnone (Dyadic.contour_continuous d ht) he hv
  exact ⟨k, fun _ hi hψ hs hm => Gaussian.weighted_support d ht hi hψ hs
    (fun η => (Dyadic.weight_pos k η).ne') hk hm⟩


variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype J] [DecidableEq J] {K δ q G : ℝ}

theorem shells (b : Boxes Ω ι C T)
    (hc : 0 < C) (ht : 0 ≤ T) (hr : 8*T*R₀ ≤ L₀) (h₀ : 0 ≤ L₀)
    (hlarge : max (threshold (Fintype.card J) K δ q) (5*G^2) ≤ L₀)
    (loc : Localizes b H J L₀ R₀ K δ q G)
    {f : ℝ → W} (hf : Continuous f) (he : ∀ η, ‖f (-η)‖ = ‖f η‖)
    (hv : Interior b f) :
    ∃ (k : ℕ) (P : ℝ), ∀ l : ℕ, (∫ η in Dyadic.shell l, ‖f η‖^2) ≤ P * ((2:ℝ)^l)^k := by
  exact shells_of_exclusion b hc ht hr h₀ (loc.noSelected hlarge) hf he hv

theorem weighted (b : Boxes Ω ι C T)
    (hc : 0 < C) (ht : 0 ≤ T) (hr : 8*T*R₀ ≤ L₀) (h₀ : 0 ≤ L₀)
    (hlarge : max (threshold (Fintype.card J) K δ q) (5*G^2) ≤ L₀)
    (loc : Localizes b H J L₀ R₀ K δ q G)
    {f : ℝ → W} (hf : Continuous f) (he : ∀ η, ‖f (-η)‖ = ‖f η‖)
    (hv : Interior b f) :
    ∃ k : ℕ, Integrable (fun η => (Dyadic.weight k η * ‖f η‖)^2) := by
  exact weighted_of_exclusion b hc ht hr h₀ (loc.noSelected hlarge) hf he hv

/-- The same polynomial exponent works for all exterior tests. -/
theorem support [NormedSpace ℂ W] [CompleteSpace W] {μ : Measure ℝ} [SFinite μ]
    (d : Gaussian.Data W μ T) (b : Boxes Ω ι C T)
    (hc : 0 < C) (ht : 0 < T) (hr : 8*T*R₀ ≤ L₀) (h₀ : 0 ≤ L₀)
    (hlarge : max (threshold (Fintype.card J) K δ q) (5*G^2) ≤ L₀)
    (loc : Localizes b H J L₀ R₀ K δ q G)
    (he : ∀ η, ‖d.K (-η)‖ = ‖d.K η‖) (hv : Interior b d.K) :
    ∃ k : ℕ, ∀ ψ : ℝ → ℂ, Integrable ψ → Continuous ψ →
      (∀ t, ψ t ≠ 0 → 2*T ≤ |t|) →
      Integrable (fun η => (‖Gaussian.test ψ η‖ / Dyadic.weight k η)^2) →
      (∫ η, Gaussian.test ψ η • d.K η) = 0 := by
  exact support_of_exclusion d b hc ht hr h₀ (loc.noSelected hlarge) he hv

open scoped ComplexConjugate

/-- Reality of the contour data implies norm symmetry. Parameterize
the circle by a symmetric angular interval and take c to be the
real-linear isometry given by complex conjugation of the base values. -/
theorem reality [NormedSpace ℂ W] [CompleteSpace W] {μ : Measure ℝ} [μ.IsNegInvariant]
    (d : Gaussian.Data W μ T) (c : W →ₗᵢ[ℝ] W)
    (hconj : ∀ (z : ℂ) (w : W), c (z • w) = conj z • c w)
    (hz : ∀ θ, d.z (-θ) = conj (d.z θ))
    (ha : ∀ θ, d.a (-θ) = c (d.a θ)) (η : ℝ) : ‖d.K (-η)‖ = ‖d.K η‖ := by
  have he : d.K (-η) = c (d.K η) := by
    unfold Gaussian.Data.K
    rw [← integral_neg_eq_self, ← c.integral_comp_comm]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun θ => ?_
    dsimp only
    rw [hconj, hz, ha, ← Complex.exp_conj]
    simp
  rw [he, c.norm_map]

end
end OnePatch.Growth
