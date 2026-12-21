import FixedWidth
import ScaleBudget

namespace OnePatch.Physical.Geometry
open Set MeasureTheory Boxes Filter CoreNorm Concrete
noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {c A₀ T : ℝ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {q δ d B J : ℝ}
  (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]

set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000


def PreparedBox (ι : Type*) [DecidableEq ι] [Fintype ι]
    (c q δ K C₁ K₁ K₂ T rank M σ₀ h A L : ℝ)
    (requirement : (Phase V → Data ι) → Prop) : Prop :=
    ∃ hh : 0 < h,
    let ρ := BoxMass.scaled μ ν h
    letI := BoxMass.scaled_haar μ ν hh
    ∃ (Λ : Set (Phase V)) (s : Form (Phase V) ι) (k : Test ρ Λ) (β : ι → Phase V)
      (a : Chart ρ Λ s β) (S Y : Coef (Phase V)) (Z : ι → Coef (Phase V))
      (u₀ z₀ : ι → ℝ) (y₀ d₀ σ : ℝ) (Γ : SprayPoly.Gamma (Phase V) ι) (e : V → ι → ℝ),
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
      requirement (initial δ h L s.Y s.Z (raw k) W₀) ∧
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

variable {K C₁ K₁ K₂ rank M σ₀ h A L N τ η : ℝ}

theorem PreparedBox.candidate {P : (Phase V → Data ι) → Prop}
    (b : PreparedBox μ ν ι c q δ K C₁ K₁ K₂ T rank M σ₀ h A L P)
    (p : Accept ι c M rank q δ τ η σ₀)
    (hs : h ≤ c/8) (ha : 0 < A) (hm : A ≤ M) :
    Candidate μ ν ι c q δ (graphShift ι (upperCost ι M)) (SprayPoly.cap ι M rank) K (upperCost ι M) C₁ K₁ K₂ T rank M σ₀ h A L P := by
  obtain ⟨hh,Λ,s,k,β,a,S,Y,Z,u₀,z₀,y₀,d₀,σ,Γ,e,hσ,r,u,nextBox⟩ := b
  letI := BoxMass.scaled_haar μ ν hh
  obtain ⟨t,_⟩ := p hh hs ha hm r.box.sig hσ
  obtain ⟨φstar,φ₀,W,ph,rfl⟩ := r.realize t
  obtain ⟨incl,g,hwb,hco,inner,spray⟩ := r.package t u ph rfl
  obtain ⟨χ,p₀,p₁,hχ,hi,hP,hP',sel,f,y,hp,heq,hQ,hQ',fv,fy,fz,fu,hol,hf,hk,hcr⟩ :=
    nextBox φstar φ₀ ph
  exact ⟨hh,Λ,s,k,_,χ,p₀,p₁,_,incl,hχ,hi,hP,hP',sel,g,f,y,hp,hwb,hco,heq,hQ,hQ',fv,fy,fz,fu,
    β,hol,hf,hk,hcr,_,S,Y,φstar,φ₀,Z,u₀,z₀,y₀,d₀,σ,Γ,hσ,inner,spray⟩

end
end OnePatch.Physical.Geometry

