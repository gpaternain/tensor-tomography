import PhysicalResidual

/-!
Polarization for the term with one transverse derivative. The dilation
P(t/2) - 2^(-m) P(t) drops the degree from m to m-1 and scales the
linear coefficient by at least 1/4 when m ≥ 2. This requires bounds
only at real times, no completeness and no continuity of the operators.
-/
namespace OnePatch.Concrete
noncomputable section

universe u

theorem linear_coefficient (n : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : ℕ → E) {B : ℝ} (hb : 0 ≤ B)
    (hp : ∀ t : ℝ, |t| ≤ 1 → ‖∑ k ∈ Finset.range (n+2), (t:ℂ)^k • p k‖ ≤ B) :
    ‖p 1‖ ≤ 2 * 5^n * B := by
  induction n generalizing p B with
  | zero =>
    have hu := hp 1 (by norm_num)
    have hz := hp 0 (by norm_num)
    norm_num [Finset.sum_range_succ] at hu hz ⊢
    calc
      ‖p 1‖ = ‖p 0 + p 1 - p 0‖ := by rw [add_sub_cancel_left]
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith only [hu, hz])
  | succ n ih =>
    let a : ℝ := 1/2
    have ha : 0 < a := by norm_num [a]
    have hal : a ≤ 1 := by norm_num [a]
    have hpw : a^(n+2) ≤ 1/4 :=
      (pow_le_pow_of_le_one ha.le hal (by omega : 2 ≤ n+2)).trans (by norm_num [a])
    have hn : 0 ≤ a^(n+2) := by positivity
    let q : ℕ → E := fun k => ((↑(a^k - a^(n+2)) : ℂ)) • p k
    let P : ℝ → E := fun t => ∑ k ∈ Finset.range (n+2+1), (t:ℂ)^k • p k
    have he (t : ℝ) : (∑ k ∈ Finset.range (n+2), (t:ℂ)^k • q k) =
        P (t*a) - ((↑(a^(n+2)) : ℂ)) • P t := by
      have hqn : q (n+2) = 0 := by simp [q]
      calc
        _ = ∑ k ∈ Finset.range (n+2+1), (t:ℂ)^k • q k := by
          rw [Finset.sum_range_succ _ (n+2), hqn, smul_zero, add_zero]
        _ = _ := by
          unfold P
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [q, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_mul,
            smul_smul, ← sub_smul]
          congr 1
          ring
    have hq (t : ℝ) (ht : |t| ≤ 1) :
        ‖∑ k ∈ Finset.range (n+2), (t:ℂ)^k • q k‖ ≤ 5/4 * B := by
      have hta : |t*a| ≤ 1 := by
        rw [abs_mul, abs_of_pos ha]
        exact (mul_le_of_le_one_right (abs_nonneg _) hal).trans ht
      have h1 : ‖P (t*a)‖ ≤ B := hp _ hta
      have h2 : ‖P t‖ ≤ B := hp _ ht
      rw [he]
      apply (norm_sub_le _ _).trans
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
      linarith only [h1, mul_le_mul hpw h2 (norm_nonneg _) (by norm_num)]
    have hs := ih q (by positivity) hq
    have hg : 1/4 ≤ a - a^(n+2) := by linarith only [hpw, show a = 1/2 from rfl]
    unfold q at hs
    rw [pow_one, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_trans (by norm_num) hg)] at hs
    rw [pow_succ]
    linarith only [hs, mul_le_mul_of_nonneg_right hg (norm_nonneg (p 1))]

theorem polar_bound (n : ℕ) :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T X Q : Module.End ℂ E) (v : E) {B : ℝ}, 0 ≤ B → Commute T X →
    (∀ t : ℝ, |t| ≤ 1 → ‖Q (((T + (t:ℂ) • X) ^ (n+1)) v)‖ ≤ B) →
    ‖Q ((T ^ n) (X v))‖ ≤ 2*5^n*B := by
  intro E _ _ T X Q v B hb htx h
  let p : ℕ → E := fun k => Q ((X ^ k * T ^ (n+1-k) * ↑((n+1).choose k)) v)
  have hp (t : ℝ) (ht : |t| ≤ 1) :
      ‖∑ k ∈ Finset.range (n+2), (t:ℂ)^k • p k‖ ≤ B := by
    specialize h t ht
    rw [add_comm, (htx.symm.smul_left (t:ℂ)).add_pow] at h
    simpa only [smul_pow, smul_mul_assoc, LinearMap.sum_apply, LinearMap.smul_apply,
      map_sum, map_smul, p] using h
  have hs := linear_coefficient n p hb hp
  have he : p 1 = ((↑(n+1:ℕ) : ℂ)) • Q ((T ^ n) (X v)) := by
    unfold p
    rw [pow_one, Nat.add_sub_cancel, Nat.choose_one_right, (htx.symm.pow_right n).eq,
      Module.End.mul_apply, Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul ℂ,
      map_smul, map_smul, Module.End.mul_apply]
  rw [he, norm_smul, Complex.norm_natCast] at hs
  exact (le_mul_of_one_le_left (norm_nonneg _) (by simp)).trans hs

theorem polar (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T X Q : Module.End ℂ E) (v : E) {B : ℝ}, 0 ≤ B → Commute T X →
    (∀ t : ℝ, |t| ≤ 1 → ‖Q (((T + (t:ℂ) • X) ^ (n+1)) v)‖ ≤ B) →
    ‖Q ((T ^ n) (X v))‖ ≤ C*B :=
  ⟨2 * 5^n, by positivity, polar_bound n⟩

end
end OnePatch.Concrete

