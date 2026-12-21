import MLDecay
import MLSeries

/-! A holomorphic Banach-valued germ from exponential real approximation
and exponential complex growth. -/
namespace OnePatch.Midpoint
open OnePatch.Physical.Geometry.Contour
open Filter Set Metric
open scoped Topology
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

variable {p : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

variable [CompleteSpace H]

private theorem exp_sum (a D : ℝ) (ha : 0 < a) :
    Summable (fun n : ℕ => D * Real.exp (-a * n)) := by
  simpa only [mul_comm (-a)] using
    (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr ha)).mul_left D

omit [NormedSpace ℂ H] [CompleteSpace H] in
private theorem recover_telescope {A : ℕ → H} {v : H}
    (hA : Tendsto A atTop (𝓝 v)) (hs : Summable (fun n => A (n+1) - A n)) :
    A 0 + (∑' n, (A (n+1) - A n)) = v := by
  have ht := hs.hasSum.tendsto_sum_nat
  simp only [Finset.sum_range_sub] at ht
  rw [tendsto_nhds_unique ht (hA.sub_const (A 0))]
  abel

/-- Holomorphic extension of the limiting real data. The radius depends only
on the original radius and the exponential rates. -/
theorem analytic_limit {F : ℕ → (Fin p → ℂ) → H} {u : (Fin p → ℝ) → H}
    {R C a b : ℝ} (hR : 0 < R) (hC : 0 < C) (ha : 0 < a) (hb : 0 ≤ b)
    (hf : ∀ᶠ N in atTop, DifferentiableOn ℂ (F N) (ball 0 R) ∧
      (∀ z ∈ ball 0 R, ‖F N z‖ ≤ C * Real.exp (b * N)) ∧
      (∀ x ∈ ball 0 R, ‖F N (realAngles x) - u x‖ ≤ C * Real.exp (-a * N))) :
    ∃ (f : (Fin p → ℂ) → H) (r : ℝ), 0 < r ∧ DifferentiableOn ℂ f (ball 0 r) ∧
      ∀ᶠ x in 𝓝 0, f (realAngles x) = u x := by
  obtain ⟨r,hr,hr',hn⟩ := normal_differences hR hC ha hb hf
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hf.and hn)
  let D := C * (Real.exp b + 1)
  let G := fun (n : ℕ) z => F (n+K+1) z - F (n+K) z
  let M := fun n : ℕ => D * Real.exp (-(a/2) * (n+K:ℕ))
  have hm : Summable M := (summable_nat_add_iff K).2 (exp_sum (a/2) D (by positivity))
  have hM : ∀ n, 0 ≤ M n := by intro n; unfold M D; positivity
  have hg : ∀ n, ∀ z ∈ ball 0 r, ‖G n z‖ ≤ M n :=
    fun n => (hK _ (Nat.le_add_left K n)).2
  have hd : ∀ n, DifferentiableOn ℂ (G n) (ball 0 r) := by
    intro n
    exact ((hK (n+K+1) (by omega)).1.1.sub (hK (n+K) (by omega)).1.1).mono
      (ball_subset_ball hr')
  have hd' := normal_series_ball hr hm hM hd hg
  refine ⟨fun z => F K z + ∑' n, G n z, r/2, by positivity,
    ((hK K le_rfl).1.1.mono (ball_subset_ball (by linarith : r/2 ≤ R))).add hd',?_⟩
  filter_upwards [ball_mem_nhds (0 : Fin p → ℝ) hr] with x hx
  have hx' : x ∈ ball 0 R := ball_subset_ball hr' hx
  have ht : Tendsto (fun n => F n (realAngles x)) atTop (𝓝 (u x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
      (hf.mono fun n h => h.2.2 x hx') (exp_sum a C ha).tendsto_atTop_zero
  let A := fun n => F (n+K) (realAngles x)
  have hs : Summable (fun n => G n (realAngles x)) :=
    .of_norm_bounded M hm (fun n => hg n _ ((angles_ball hr).mpr hx))
  have he : ∀ n, A (n+1) - A n = G n (realAngles x) := by
    intro n
    simp only [A,G,add_right_comm n 1 K]
  have hh := recover_telescope (A := A) (ht.comp (tendsto_add_atTop_nat K))
    (hs.congr (fun n => (he n).symm))
  simp only [he] at hh
  simpa only [A,zero_add] using hh

end
end OnePatch.Midpoint
