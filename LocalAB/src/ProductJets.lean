import AllRadial

namespace OnePatch.Concrete
open MeasureTheory Curvature Cutoff
noncomputable section
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {Ω Λ : Set X} {s : Form X ι} {h K B δ : ℝ} {χ P : Coef X} {n : ℕ}
    {t x : X} {v : Test μ Λ}

def dominates (Λ : Set X) (t : X) (P a : Coef X) (n : ℕ) (K : ℝ) : Prop :=
  ∀ i ≤ n, ∀ y ∈ Λ, ‖((dc t ^ i) a).val y‖ ≤ K * ‖P.val y‖

structure FullProfile (s : Form X ι) (Λ : Set X) (P χ : Coef X) (n : ℕ) (K : ℝ) : Prop where
  pos : 0 ≤ K
  base : dominates Λ s.T P χ n K
  Y : dominates Λ s.T P (dc s.Y χ) n K
  Z : ∀ i, dominates Λ s.T P (dc (s.Z i) χ) n K
  U : ∀ i, dominates Λ s.T P (dc (s.U i) χ) n K

theorem jet_product (hh : 0 ≤ h) (ht : h ≤ 1) (hk : 0 ≤ K) (ha : dominates Λ t P χ n K)
    (hv : Control (mult μ Λ P) (coord μ Λ t) h v n B) :
    ‖(D (coord μ Λ t) h ^ n) (mult μ Λ χ v)‖ ≤ 2^n * (K*B) := by
  have hj : Jets (1 : Op (Test μ Λ)) (coord μ Λ t) h χ v n (K*B) := by
    intro i j hij
    rw [Module.End.one_apply]
    exact (relative_estimate (ha i (by omega)) _).trans
      (mul_le_mul_of_nonneg_left (hv j (by omega)) hk)
  exact hj.product hh ht

theorem jet_derivative (hh : 0 ≤ h) (ht : h ≤ 1) (hk : 0 ≤ K)
    (ha : dominates Λ t P χ n K) (hd : dominates Λ t P (dc x χ) n K)
    (hv : Control (mult μ Λ P) (coord μ Λ t) h v n B)
    (hx : Control (mult μ Λ P) (coord μ Λ t) h ((δ:ℂ) • D (coord μ Λ x) h v) n B)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    δ * ‖(D (coord μ Λ t) h ^ n) (D (coord μ Λ x) h (mult μ Λ χ v))‖ ≤
      2 * (2^n * (K*B)) := by
  have h₁ := jet_product hh ht hk ha hx
  rw [map_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hδ] at h₁
  have h₂ := jet_product hh ht hk hd hv
  rw [product,map_add,map_smul]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hδ).trans
  rw [mul_add,two_mul,norm_smul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_of_nonneg hh]
  exact add_le_add h₁ ((mul_le_of_le_one_left (by positivity) hδ').trans
    ((mul_le_of_le_one_left (norm_nonneg _) ht).trans h₂))

theorem directed (μ : Measure X) [μ.IsAddHaarMeasure] (Λ : Set X) (t x : X) (a h : ℝ) :
    D (coord μ Λ (t + a • x)) h =
      D (coord μ Λ t) h + (a:ℂ) • D (coord μ Λ x) h := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  funext p
  change -Complex.I * (h:ℂ) * (fderiv ℝ u.val p) (t + a • x) =
    -Complex.I * (h:ℂ) * (fderiv ℝ u.val p) t +
    (a:ℂ) * (-Complex.I * (h:ℂ) * (fderiv ℝ u.val p) x)
  rw [map_add,map_smul,Complex.real_smul]
  ring

theorem commute_D (μ : Measure X) [μ.IsAddHaarMeasure] (Λ : Set X) (t x : X) (h : ℝ) :
    Commute (D (coord μ Λ t) h) (D (coord μ Λ x) h) := by
  change _ * _ = _ * _
  apply LinearMap.ext
  intro u
  simp only [D,Module.End.mul_apply,LinearMap.smul_apply,map_smul,(compatible μ Λ t x).2]

def fullNorm (s : Form X ι) (δ h : ℝ) (n : ℕ) (w : Test μ Ω) : ℝ :=
  let R := D (coord μ Ω s.T) h ^ n
  let S := fun x => R (D (coord μ Ω x) h w)
  ‖R w‖ + ‖S s.Y‖ + δ * Transverse.size (fun i => S (s.Z i)) +
    Transverse.size (fun i => S (s.U i))

theorem full_extend (e : Ω ⊆ Λ) (w : Test μ Ω) :
    fullNorm s δ h n w = fullNorm s δ h n (extend μ e w) := by
  have hd (x : X) (m : ℕ) (u : Test μ Ω) :
      extend μ e ((D (coord μ Ω x) h ^ m) u) =
        (D (coord μ Λ x) h ^ m) (extend μ e u) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,← ih]
      rfl
  have hd' (x : X) (u : Test μ Ω) :
      extend μ e (D (coord μ Ω x) h u) = D (coord μ Λ x) h (extend μ e u) := rfl
  unfold fullNorm Transverse.size
  simp only [← hd',← hd,(extend μ e).norm_map]

end
end OnePatch.Concrete
