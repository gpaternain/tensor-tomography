import FrameBound
import OrderedChoice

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


def Candidate (ι : Type*) [DecidableEq ι] [Fintype ι]
    (c q δ J C₀ K C C₁ K₁ K₂ T rank M σ₀ h A L : ℝ)
    (requirement : (Phase V → Data ι) → Prop) : Prop :=
    ∃ hh : 0 < h,
    let ρ := BoxMass.scaled μ ν h
    letI := BoxMass.scaled_haar μ ν hh
    ∃ (Λ : Set (Phase V)) (s : Form (Phase V) ι) (k : Test ρ Λ) (φ χ P P₁ : Coef (Phase V)) (W₀ : Phase V → ℂ),
      let Ω := omega V c (δ*A) 2
      let v := mult ρ Λ (weight L φ) k
      Ω ⊆ Λ ∧ tsupport χ.val ⊆ Ω ∧
      (∀ x ∈ omega V c (δ*A) 1, χ.val x = 1) ∧
      Function.support P.val ⊆ collar V c (δ*A) ∧
      (∀ x ∈ collar V c (δ*A), ‖P.val x‖ ≤ 1) ∧
      requirement (initial δ h L s.Y s.Z (raw k) W₀) ∧
      PhaseBounds c q δ A J s φ W₀ ∧
      family s (LineInput ι c (δ*A) q L h C₁ T v.val) ∧
      LineInput ι c (δ*A) q L h C₁ T (CoreNorm.momentum h s.Y v).val s.T ∧
      Profile s Λ P χ K ∧ WeightBounds s Λ φ A C ∧ Bounded s Λ C₀ ∧
      (∀ x ∈ Function.support χ.val, ((spray s ρ Λ).operator h k).val x = 0) ∧
      Function.support P₁.val ⊆ closedOmega V c (δ*A) (33/16) ∧
      (∀ x ∈ closedOmega V c (δ*A) (33/16), ‖P₁.val x‖ ≤ 1) ∧
      FullInput ι c (δ*A) q L h C₁ T v.val s.T ∧
      FullInput ι c (δ*A) q L h C₁ T (CoreNorm.momentum h s.Y v).val s.T ∧
      (∀ i, FullInput ι c (δ*A) q L h C₁ T
        ((δ:ℂ) • CoreNorm.momentum h (s.Z i) v).val s.T) ∧
      (∀ i, ∀ t : ℝ, |t| ≤ 1 → FullInput ι c (δ*A) q L h C₁ T v.val (s.T + t • s.U i)) ∧
      ∃ (β : ι → Phase V), holOn s β χ k ∧
      FullProfile s Λ P₁ χ 6 K₁ ∧ 0 ≤ K₂ ∧ CRProfile s β Λ P χ 0 (K₂/(δ*A)) ∧
      ∃ (a : Chart ρ Ω s β) (S Y φstar φ₀ : Coef (Phase V)) (Z : ι → Coef (Phase V))
        (u₀ z₀ : ι → ℝ) (y₀ d₀ σ : ℝ) (Γ : SprayPoly.Gamma (Phase V) ι),
      σ ≤ σ₀ ∧
      FrameInput a S Y Z u₀ z₀ φstar φ₀ φ y₀ d₀ c M σ q δ A ∧
      FrameSpray a Γ u₀ d₀ h rank M σ

variable {C₀ K C C₁ K₁ K₂ rank M σ₀ h A L N τ η : ℝ}

theorem Candidate.implies {P Q : (Phase V → Data ι) → Prop}
    (b : Candidate μ ν ι c q δ J C₀ K C C₁ K₁ K₂ T rank M σ₀ h A L P)
    (f : ∀ w, P w → Q w) : Candidate μ ν ι c q δ J C₀ K C C₁ K₁ K₂ T rank M σ₀ h A L Q := by
  obtain ⟨hh,Λ,s,k,φ,χ,p,p₁,W₀,e₁,hχ,hi,hP,hP',sel,rest⟩ := b
  exact ⟨hh,Λ,s,k,φ,χ,p,p₁,W₀,e₁,hχ,hi,hP,hP',f _ sel,rest⟩

def Accept (ι : Type*) [Fintype ι] (c M rank q δ τ η σ₀ : ℝ) : Prop :=
  ∀ {h A σ : ℝ}, 0 < h → h ≤ c/8 → 0 < A → A ≤ M → 0 ≤ σ → σ ≤ σ₀ →
    FrameSize ι c M σ q δ h A ∧ Margin (frameCap ι M rank) (q+σ) σ τ η h A

theorem impossible
    (p : Accept ι c M rank q δ τ η σ₀)
    (bad : Excluded μ ν ι c q A₀ δ d B J C₀ K C C₁ K₁ K₂ T
      (cellCost ι (frameCap ι M rank)) τ η (20400*c) L)
    (hm : A₀ ≤ M) (hs : h ≤ c/8) (hl : 0 < L) (ha : A = h*L) (hA : A ≤ A₀) (hn : 1 ≤ N)
    (b : Candidate μ ν ι c q δ J C₀ K C C₁ K₁ K₂ T rank M σ₀ h A L (Selection μ c δ d B A h N)) : False := by
  obtain ⟨hh,Λ,s,k,φ,χ,p₀,p₁,W₀,e₁,hχ,hi,hP,hP',sel,g,f,y,hp,hwb,hco,heq,hQ,hQ',fv,fy,fz,fu,
    β,hol,hf,hk,hcr,a,S,Y,φstar,φ₀,Z,u₀,z₀,y₀,d₀,σ,Γ,hσ,r,u⟩ := b
  letI := BoxMass.scaled_haar μ ν hh
  have ha' : 0 < A := ha.symm ▸ mul_pos hh hl
  obtain ⟨t,pm⟩ := p hh hs ha' (hA.trans hm) r.box.sig hσ
  exact bad hh hs ha hA hn Λ s k φ χ p₀ p₁ W₀ e₁ hχ hi hP hP' sel g f y hp hwb hco
    heq hQ hQ' fv fy fz fu β hol hf hk hcr a φstar φ₀ _ _ u₀ d₀ (r.real t)
    pm.cap0 pm.capA _ (r.phase t) (r.raw_bounds t u pm)

end
end OnePatch.Physical.Geometry

