import KPolyDef
import MDBase

/-! Annihilation of a local polynomial of degree at most m by any
power p of the negative slope Laplacian with 2p > m. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6500

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ} {F : E → ℂ}

private theorem form_line (l : E →L[ℝ] ℝ) (d z : E) :
    HasDerivAt (fun t : ℝ => (l (z + t • d) : ℂ)) (l d : ℂ) 0 := by
  have hd : HasDerivAt (fun t : ℝ => z + t • d) d 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add z)
  let L := Complex.ofRealCLM.comp l
  have h := (hasDerivAt_const (0:ℝ) L).clm_apply hd
  simp only [ContinuousLinearMap.zero_apply, zero_add] at h
  exact h

/-- Differentiation in one fixed direction lowers the degree by one. -/
theorem SlopeDegree.direction (h : SlopeDegree m F) (d : E) :
    ∃ G : E → ℂ, SlopeDegree (m-1) G ∧
      ∀ z, HasDerivAt (fun t : ℝ => F (z + t • d)) (G z) 0 := by
  induction h with
  | const _ c => exact ⟨_, const _ 0, fun _ => hasDerivAt_const (0:ℝ) c⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨_,h₁,hd₁⟩ := ih₁
    obtain ⟨_,h₂,hd₂⟩ := ih₂
    exact ⟨_, h₁.add h₂, fun z => (hd₁ z).add (hd₂ z)⟩
  | @linear n l F hF ih =>
    cases n with
    | zero =>
      obtain ⟨c,hc⟩ := hF.degree_zero
      refine ⟨_, const _ ((l d : ℂ) * c), ?_⟩
      intro z
      simp only [hc]
      exact (form_line l d z).mul_const c
    | succ n =>
      obtain ⟨G,hG,hd⟩ := ih
      refine ⟨_, (hF.const_mul (l d)).add (linear l hG), ?_⟩
      intro z
      simpa only [zero_smul, add_zero] using (form_line l d z).mul (hd z)

theorem MinusDirection.polynomialSlope {u v : ℝ × E → E → ℂ} {y : ℝ × E} {q d : E}
    (hd : MinusDirection d (u y) (v y)) (h : PolynomialSlope m u y q) :
    PolynomialSlope (m-1) v y q := by
  obtain ⟨F,hF,hg⟩ := h
  obtain ⟨G,hG,he⟩ := hF.direction d
  exact ⟨_, hG.neg, hd.local_eq F G hg he⟩

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*} (w : Setting Ψ)

private theorem slope_dir (v : Test E) (y : ℝ × E) (i : Index E) :
    MinusDirection (stdOrthonormalBasis ℝ E i) (physical v y)
      (physical (action w (dirs etaProj i) v) y) :=
  physical_direction w i v y

/-- A single Laplacian lowers the fibre degree by two. -/
theorem qLap_degree (v : Test E) (y : ℝ × E) (q : E) {m : ℕ}
    (h : PolynomialSlope m (physical v) y q) :
    PolynomialSlope (m-2) (physical (action w (qLap E Ψ) v)) y q := by
  classical
  have hd (i : Index E) : PolynomialSlope (m-2)
      (physical (action w (dirs etaProj i) (action w (dirs etaProj i) v))) y q :=
    (slope_dir w _ y i).polynomialSlope ((slope_dir w v y i).polynomialSlope h)
  unfold PolynomialSlope at hd
  choose F hF he using hd
  refine ⟨_,(SlopeDegree.sum Finset.univ F (fun i _ => hF i)).neg,?_⟩
  filter_upwards [eventually_all.mpr he] with z hz
  rw [physical_qLap]
  exact congrArg Neg.neg (Finset.sum_congr rfl (fun i _ => hz i))

private theorem qLap_of_affine (v : Test E) (y : ℝ × E) (q : E)
    (h : PolynomialSlope 1 (physical v) y q) :
    ∀ᶠ z in 𝓝 q, physical (action w (qLap E Ψ) v) y z = 0 := by
  have hd (i : Index E) : ∀ᶠ z in 𝓝 q,
      physical (action w (dirs etaProj i) (action w (dirs etaProj i) v)) y z = 0 := by
    obtain ⟨_,hF,he⟩ := (slope_dir w v y i).polynomialSlope h
    obtain ⟨c,hc⟩ := hF.degree_zero
    exact (slope_dir w _ y i).local_const (c := c) (he.mono fun z hz => hz.trans (hc z))
  filter_upwards [eventually_all.mpr hd] with z hz
  rw [physical_qLap, Finset.sum_eq_zero (fun i _ => hz i), neg_zero]

/-- Polynomial cancellation at any fixed rank, on a neighborhood of the slope. -/
theorem qLap_pow_of_polynomial (v : Test E) (y : ℝ × E) (q : E) {m p : ℕ}
    (hp : m < 2*p) (h : PolynomialSlope m (physical v) y q) :
    ∀ᶠ z in 𝓝 q, physical (action w ((qLap E Ψ)^p) v) y z = 0 := by
  induction p generalizing v m with
  | zero => omega
  | succ p ih =>
    rw [pow_succ, act_pair]
    by_cases hm : m < 2
    · exact qLap_pow_of_local_zero w _ y q (qLap_of_affine w v y q (h.mono (by omega))) p
    · exact ih _ (show m-2 < 2*p by omega) (qLap_degree w v y q h)

end
end OnePatch.Angular.Calculus.Realization
