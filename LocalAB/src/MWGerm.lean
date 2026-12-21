import MWTube
import MIBound

/-! A common open complex ball from the one-weight estimate. The only
condition on the observation is local equality on the plateau. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Real OnePatch.Packets
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6500
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
variable {Ψ : ℝ → Type*} {C : Coefficients E Ψ}
    {U : (Family E Ψ)ˣ} {P F χ D : Family E Ψ}

open OnePatch.Midpoint Metric
variable {p : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  [Measure.IsAddHaarMeasure (volume : Measure (ℝ × E))]
  {e : (Fin p → ℝ) → E} {T : Lp ℂ 2 (volume : Measure (ℝ × E)) →L[ℂ] H}

theorem weighted_error_germ (hc : Continuous e) (he : ∀ η, ‖η‖ ≤ ‖e η‖)
    (hv : MeasurePreserving e volume volume) (u : Test E)
    {d τ A r J : ℝ} (hd : 0 < d) (ht : 0 < τ) (hr : 0 < r)
    (h : ∀ᶠ n : ℕ in atTop, ∃ w : Setting Ψ, w.N = n ∧ w.A = A ∧
      (∀ v : Test E, ∀ x ∈ ball 0 r,
        observed e T (action w (U.val : Family E Ψ) v) x = observed e T v x) ∧
      ‖action w (U.val : Family E Ψ) (u - inverseApprox w d u)‖ ≤ J * exp (-τ*n)) :
    HolomorphicTrace (observed e T u) := by
  obtain ⟨K,hk,bnd⟩ := observation_bound T hc he hv
  apply inverse_germ (Ψ := Ψ) (A := A) hc he u hd ht hr (B := K*J^2) (by positivity)
  filter_upwards [h] with n hn
  obtain ⟨w,hN,hA,hplateau,herr⟩ := hn
  let y := u - inverseApprox w d u
  refine ⟨w,hN,hA,?_⟩
  have eq : (∫ x in ball 0 r, ‖observed e T y x‖^2) =
      ∫ x in ball 0 r, ‖observed e T (action w (U.val : Family E Ψ) y) x‖^2 := by
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    exact congrArg (fun z => ‖z‖^2) (hplateau y x hx).symm
  refine eq.le.trans ((bnd _ r).trans ?_)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) herr 2) hk).trans_eq
  rw [mul_pow,← exp_nat_mul]
  push_cast
  rw [show (2:ℝ)*(-τ*n) = -2*τ*n by ring, mul_assoc K]

theorem weighted_tube_germ (h : Shift C (conjugate U))
    (hp : Cutoff C.letters (χ*P))
    (hc : Correction C.letters (shifted (conjugate U)) (χ*conjugate U F))
    (hP : filterOp E Ψ * P * recoverOp E Ψ = P+F)
    (hχ : χ * ↑U = ↑U * χ) (hD : bracket (transport E Ψ+χ*P) ↑U = ↑U * D)
    (hec : Continuous e) (heq : ∀ η, ‖η‖ ≤ ‖e η‖) (hev : MeasurePreserving e volume volume) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε, ∀ he : 0 < ε, ε < ρ → ∀ ψ : Ψ ε,
      ∀ c M L G : ℝ, 0 < c → ∃ A₀ : ℝ, 9 ≤ A₀ ∧ ∀ A, A₀ ≤ A →
      ∀ (u f g : Test E) (S : Set E) [IsFiniteMeasure (volume.restrict S)] (K B c₀ L₀ r : ℝ),
      0 < r → (∀ᶠ N : ℕ in atTop, ∀ hn : 1 ≤ N, ∀ hA' : 9 ≤ A,
        let w : Setting Ψ := ⟨ε,ψ,A,N,he,hA',hn⟩
        Nonempty (WeightedTube w U P χ D u f g S K B c₀ L₀ c M L G) ∧
        ∀ v : Test E, ∀ x ∈ ball 0 r,
          observed e T (action w (U.val : Family E Ψ) v) x = observed e T v x) →
      HolomorphicTrace (observed e T u) := by
  have ht : 0 < log 2 / 2 := half_pos (log_pos (by norm_num))
  obtain ⟨d,hd,_,ρ,hρ,t⟩ := weighted_tube h hp hc hP hχ hD ht (by linarith)
  refine ⟨ρ,hρ,?_⟩
  intro ε he hε ψ c M L G hc'
  obtain ⟨A₀,h₀,j⟩ := t ε he hε ψ c M L G hc'
  refine ⟨A₀,h₀,?_⟩
  intro A hA u f g S _ K B c₀ L₀ r hr data
  obtain ⟨J,_,l⟩ := j A hA u f g S K B c₀ L₀
  apply weighted_error_germ (U := U) (A := A) (J := J) hec heq hev u hd ht hr
  filter_upwards [data,eventually_ge_atTop 1] with N hN hn
  obtain ⟨⟨D'⟩,hp'⟩ := hN hn (h₀.trans hA)
  exact ⟨⟨ε,ψ,A,N,he,h₀.trans hA,hn⟩,rfl,rfl,hp',l N hn (h₀.trans hA) D'⟩

end
end OnePatch.Angular.Calculus.Realization
