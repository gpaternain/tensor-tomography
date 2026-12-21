import ContourCells
import LineRegular
import CapGrowth

namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Laurent.Circle Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] {a₀ c q T δ d B A M σ₀ K C₁ K₁ K₂ rank : ℝ}
    {U : Site V → ℝ →ᵇ ℂ}

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [DecidableEq ι]
    (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]
    {C D : ℝ} {E : ι → V}

/-- Data on a fixed complex neighbourhood of the scaled cell. The real
slice is prescribed by the original contour trace. No norm comparison or
weighted integral appears in these data. -/
def Cell (E : ι → V) (U : Site V → ℝ →ᵇ ℂ) (i : Index V a₀) (j : ℕ)
    (c q δ K C₁ K₁ K₂ T rank M σ₀ C D : ℝ) : Prop :=
    let h := (R i)⁻¹
    let L := Recenter.L j i
    let A := h*L
    ∃ hh : 0 < h,
    let ρ := BoxMass.scaled μ ν h
    letI := BoxMass.scaled_haar μ ν hh
    ∃ (Λ : Set (Phase V)) (s : Form (Phase V) ι) (k : Test ρ Λ) (β : ι → Phase V)
      (a : Chart ρ Λ s β) (S Y : Coef (Phase V)) (Z : ι → Coef (Phase V))
      (u₀ z₀ : ι → ℝ) (y₀ d₀ σ : ℝ) (Γ : SprayPoly.Gamma (Phase V) ι) (e : V →ₗ[ℝ] (ι → ℝ)),
      omega V c c 7 ⊆ Λ ∧
      s.Y = (((0,1,0,0,0) : Coord V),0) ∧
      (∀ b, s.Z b = (((0,0,E b,0,0) : Coord V),0)) ∧
      u₀ = e i.val.2.2.2.1 ∧ z₀ = e i.val.2.2.1 ∧
      y₀ = i.val.2.1 ∧ d₀ = depth a₀ i.val ∧
      Restriction k.val T U i c ∧
      σ ≤ σ₀ ∧
      WideInput a S Y Z u₀ z₀ y₀ d₀ c M σ δ A e ∧
      FrameSpray a Γ u₀ d₀ h rank M σ ∧
      ∀ φstar φ₀ : Coef (Phase V),
      PhaseResult a S Y Z u₀ z₀ y₀ d₀ φstar φ₀ q →
      let φ := a.a.weight (q*c^2 : ℝ) δ A φ₀
      let W₀ := central a S Y Z u₀ z₀ y₀ d₀
      ∃ χ P P₁ : Coef (Phase V),
      let Ω := omega V c (δ*A) 2
      let v := mult ρ Λ (weight L φ) k
      tsupport χ.val ⊆ Ω ∧
      (∀ x ∈ omega V c (δ*A) 1, χ.val x = 1) ∧
      Function.support P.val ⊆ collar V c (δ*A) ∧
      (∀ x ∈ collar V c (δ*A), ‖P.val x‖ ≤ 1) ∧
      TupleData c C D (R i) (initial δ h L s.Y s.Z (raw k) W₀) ∧
      family s (LineInput ι c (δ*A) q L h C₁ T v.val) ∧
      LineInput ι c (δ*A) q L h C₁ T (CoreNorm.momentum h s.Y v).val s.T ∧
      Profile s Λ P χ K ∧
      (∀ x ∈ Function.support χ.val, ((spray s ρ Λ).operator h k).val x = 0) ∧
      Function.support P₁.val ⊆ closedOmega V c (δ*A) (33/16) ∧
      (∀ x ∈ closedOmega V c (δ*A) (33/16), ‖P₁.val x‖ ≤ 1) ∧
      FullInput ι c (δ*A) q L h C₁ T v.val s.T ∧
      FullInput ι c (δ*A) q L h C₁ T (CoreNorm.momentum h s.Y v).val s.T ∧
      (∀ i, FullInput ι c (δ*A) q L h C₁ T
        ((δ:ℂ) • CoreNorm.momentum h (s.Z i) v).val s.T) ∧
      (∀ i, ∀ t : ℝ, |t| ≤ 1 → FullInput ι c (δ*A) q L h C₁ T v.val (s.T + t • s.U i)) ∧
      holOn s β χ k ∧
      FullProfile s Λ P₁ χ 6 K₁ ∧ 0 ≤ K₂ ∧ CRProfile s β Λ P χ 0 (K₂/(δ*A))


def Cells (E : ι → V) (U : Site V → ℝ →ᵇ ℂ)
    (a₀ c q δ d K C₁ K₁ K₂ T rank M σ₀ : ℝ) : Prop :=
  ∃ C D R₀ : ℝ, D < d ∧ ∀ (j : ℕ) (i : Index V a₀),
    R₀ < R i → (R i)⁻¹ ≤ c/8 → L j i < 8*T*R i →
    Cell μ ν E U i j c q δ K C₁ K₁ K₂ T rank M σ₀ C D

theorem to_realizes {J : ℝ} (par : Parameters c q (8*T) δ d B J)
    (ht : 0 < T) (hU : ContDiff ℝ ∞ U) (hs : HasCompactSupport U)
    (hz : ∀ x : Site V, x.1.1 < 0 → U x = 0)
    (r : Cells μ ν E U a₀ c q δ d K C₁ K₁ K₂ T rank M σ₀) :
    Realizes μ ν ι (signals ht E hU hs hz) a₀ c q δ d B K C₁ K₁ K₂ T rank M σ₀ := by
  obtain ⟨C,D,R₀,hD,b⟩ := r
  obtain ⟨R₁,cap⟩ := eventually_atTop.1 (cap_growth (ι := ι) (C := C) μ par.cpos par.wide hD)
  refine ⟨max R₀ R₁,?_⟩
  intro j i hr hsmall hL A
  obtain ⟨hh,Λ,s,k,β,a,S,Y,Z,u₀,z₀,y₀,d₀,σ,Γ,e,hΛ,hy,hZ,hu,hz₀,hy₀,hd₀,hk,hσ,wide,
    frame,nextBox⟩ := b j i ((le_max_left _ _).trans_lt hr) hsmall hL
  letI := BoxMass.scaled_haar μ ν hh
  refine ⟨hh,Λ,s,k,β,a,S,Y,Z,u₀,z₀,y₀,d₀,σ,Γ,e,hσ,wide,frame,?_⟩
  intro φstar φ₀ hp φ W₀
  obtain ⟨χ,P,P₁,hχ,hi,hP,hP',hf,rest⟩ := nextBox φstar φ₀ hp
  refine ⟨χ,P,P₁,hχ,hi,hP,hP',?_,rest⟩
  have hA : A ≤ 8*T := by
    have hR : 0 < R i := lt_of_lt_of_le (by norm_num) (R_ge i)
    rw [show A = (R i)⁻¹ * L j i from rfl, inv_mul_le_iff₀ hR, mul_comm (R i)]
    exact hL.le
  have hW : ∀ x ∈ Q V (6*c), W₀ (x,0) = (centralReal a₀ i.val x : ℂ) :=
    fun _ hx => wide.coords.central_real i (hΛ (fixed_real par.cpos
      (ball_subset_closedBall hx))) hu hz₀ hy₀ hd₀
  exact tuple_input μ par hA _ j i _ hf
    (cap (R i) ((le_max_right _ _).trans hr.le) _ hf.growth)
    (line_regular par.cpos hf.smooth hf.cr)
    (restriction_identity ht E hU hs hz δ j i (k := raw k) hy hZ hk hW)

end
end OnePatch.Physical.Geometry.Contour
