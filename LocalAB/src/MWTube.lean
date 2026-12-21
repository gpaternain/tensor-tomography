import MWSingle

/-! Uniform parameters for the one-weight extraction on the Fourier slab. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Real OnePatch.Packets
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6500
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
variable {Ψ : ℝ → Type*} {C : Coefficients E Ψ}
    {U : (Family E Ψ)ˣ} {P F χ D : Family E Ψ}

/-- Local input only. There is no auxiliary split of the filtered function. -/
structure WeightedTube (w : Setting Ψ) (U : (Family E Ψ)ˣ) (P χ D : Family E Ψ)
    (u f g : Test E) (S : Set E) (K B c₀ L₀ c M L G : ℝ) where
  phase : ℝ × E → E → ℝ
  slope : ℝ × E → E → E
  cut : ∀ y, SlopeCutoff (phase y) (slope y) c M L
  support : ∀ y z, z ∉ S → phase y z = -10 ∧ slope y z = 0
  matchesWeight : MatchesWeight U w u phase
  directions : ∀ i : Index E, ∀ v, ‖action w (shiftDir U i) v‖ ≤ G * w.N * ‖v‖
  localData : TubeData w U P χ D u f g K B c₀ L₀

theorem weighted_tube (h : Shift C (conjugate U))
    (hp : Cutoff C.letters (χ*P))
    (hc : Correction C.letters (shifted (conjugate U)) (χ*conjugate U F))
    (hP : filterOp E Ψ * P * recoverOp E Ψ = P+F)
    (hχ : χ * ↑U = ↑U * χ) (hD : bracket (transport E Ψ+χ*P) ↑U = ↑U * D)
    {τ : ℝ} (ht : 0 < τ) (hb : 2*τ ≤ log 2) :
    ∃ d : ℝ, 0 < d ∧ d < 1/2 ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε, ∀ he : 0 < ε, ε < ρ → ∀ ψ : Ψ ε,
      ∀ c M L G : ℝ, 0 < c → ∃ A₀ : ℝ, 9 ≤ A₀ ∧ ∀ A, A₀ ≤ A →
      ∀ (u f g : Test E) (S : Set E) [IsFiniteMeasure (volume.restrict S)] (K B c₀ L₀ : ℝ),
      ∃ H : ℝ, 0 ≤ H ∧ ∀ N, ∀ hn : 1 ≤ N, ∀ hA : 9 ≤ A,
      let w : Setting Ψ := ⟨ε,ψ,A,N,he,hA,hn⟩
      WeightedTube w U P χ D u f g S K B c₀ L₀ c M L G →
      ‖action w (U.val : Family E Ψ) (u - inverseApprox w d u)‖ ≤
        H * exp (-τ*N) := by
  obtain ⟨d,hd,hd',rate⟩ := single_weight_rate (E := E) (Ψ := Ψ) ht hb
  obtain ⟨ρ,hρ,t⟩ := patch_decay h hp hc hP hχ hD
  refine ⟨d,hd,hd',ρ,hρ,?_⟩
  intro ε he hε ψ c M L G hc'
  obtain ⟨A₁,h₁,j⟩ := t ε he hε ψ c M L hc'
  let R := 4 * (Module.finrank ℝ E : ℝ) * G^2
  refine ⟨max A₁ R,h₁.trans (le_max_left _ _),?_⟩
  intro A hA u f g S _ K B c₀ L₀
  obtain ⟨ha,hg⟩ := max_le_iff.mp hA
  have hsq : R ≤ A^2 := hg.trans (by nlinarith [h₁.trans ha])
  obtain ⟨H,hH,l⟩ := j A ha u S (forceCost A u f g K B L₀)
  refine ⟨2^8*H,by positivity,?_⟩
  intro N hn hA' w data
  exact rate w U u H hH (h.separator hsq data.directions)
    (l N hn hA' data.phase data.slope data.cut data.support
      data.matchesWeight data.localData.forcing_le)

end
end OnePatch.Angular.Calculus.Realization
