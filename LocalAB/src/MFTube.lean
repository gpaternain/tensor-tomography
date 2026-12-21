import MFPhysical
import MRForce
import MDSeparator

/-! From a local quadratic equation and two regular end patches to an
actual L²-valued holomorphic extension on a product neighbourhood. -/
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
variable {p : ℕ} [Measure.IsAddHaarMeasure (volume : Measure (ℝ × E))]
  {J : (Family E Ψ)ˣ}

/-- No input involving analytic regularity, growth of high derivatives,
exponential approximation or Fourier coefficients is required. -/
theorem polynomial_tube_germ (b : OrthonormalBasis (Fin p) ℝ E)
    (W : PatchWeights E U J)
    (h : Shift C (conjugate U))
    (hp : Cutoff C.letters (χ*P))
    (hc : Correction C.letters (shifted (conjugate U)) (χ*conjugate U F))
    (hP : filterOp E Ψ * P * recoverOp E Ψ = P+F)
    (hχ : χ * ↑U = ↑U * χ) (hD : bracket (transport E Ψ+χ*P) ↑U = ↑U * D) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε, ∀ he : 0 < ε, ε < ρ → ∀ ψ : Ψ ε,
      ∀ c M L G : ℝ, 0 < c → ∃ A₀ : ℝ, 9 ≤ A₀ ∧ ∀ A, A₀ ≤ A →
      ∀ (u f g : Test E) (S : Set E) [IsFiniteMeasure (volume.restrict S)] (K r : ℝ),
      0 ≤ K → 0 < r → (∀ᶠ N : ℕ in atTop, ∀ hn : 1 ≤ N, ∀ hA : 9 ≤ A,
        let w : Setting Ψ := ⟨ε,ψ,A,N,he,hA,hn⟩
        Nonempty (PolynomialPatch W w P χ D u f g S c M L G K) ∧
        ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, W.p w y (slopeFrame b x) = 0) →
      PhysicalGerm b u r := by
  have ht : 0 < log 2 / 2 := half_pos (log_pos (by norm_num))
  obtain ⟨d,hd,_,rate⟩ := single_weight_rate (E := E) (Ψ := Ψ) ht (by linarith)
  obtain ⟨ρ,hρ,t⟩ := patch_decay h hp hc hP hχ hD
  refine ⟨ρ,hρ,?_⟩
  intro ε he hε ψ c M L G hc'
  obtain ⟨A₁,h₁,j⟩ := t ε he hε ψ c M L hc'
  let R := 4 * (Module.finrank ℝ E : ℝ) * G^2
  refine ⟨max A₁ R,h₁.trans (le_max_left _ _),?_⟩
  intro A hA u f g S _ K r hK hr data
  obtain ⟨ha,hg⟩ := max_le_iff.mp hA
  have hsq : R ≤ A^2 := hg.trans (by nlinarith [h₁.trans ha])
  let w₀ : Setting Ψ := ⟨ε,ψ,A,1,he,h₁.trans ha,le_rfl⟩
  obtain ⟨H,hH,l⟩ := j A ha u S (polynomialCost w₀ u f g K)
  apply physical_error_germ (U := U) (A := A) (J := 2^8*H) b u hd ht hr
  filter_upwards [data,eventually_ge_atTop 1] with N hN hn
  let w : Setting Ψ := ⟨ε,ψ,A,N,he,h₁.trans ha,hn⟩
  obtain ⟨⟨a⟩,hflat⟩ := hN hn (h₁.trans ha)
  have hu : Separator U w := physical_separator W.main W.dp w G a.bound hsq
  have hj : Separator J w := physical_separator W.ends W.dj w G a.endBound hsq
  refine ⟨w,rfl,rfl,fun v x hx y hy => (W.main w).plateau v y _ (hflat x hx y hy),
    rate w U u H hH hu ?_⟩
  apply l N hn (h₁.trans ha) (W.p w) (W.g w) a.slope a.support ((W.main w).matches u)
  rw [polynomialCost_eq w₀ w rfl]
  exact a.forcing_le hK hu hj

end
end OnePatch.Angular.Calculus.Realization
