import ComponentBounds

namespace OnePatch.Physical.Geometry
open Concrete MeasureTheory Curvature Model Perturbation
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω D D' : Set X} {s : Form X ι} {β : ι → X} {w f g : Coef X}
  {n m : ℕ} {x : X} {K L : ℝ}

variable [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  {μ : Measure X} [μ.IsAddHaarMeasure] [Fintype ι] [DecidableEq ι]
  {h A M H ρ τ σ η δ q ε : ℝ}
  {φ W φ₀ : Coef X} {a : Chart μ Ω s β}

variable (a : Chart μ Ω s β) (φ W : Coef X) (hr : Normal.Reality a.frame W)
    (p : Margin H ρ σ τ η h A)
local notation "P" => (costTable μ Ω s W H ρ σ h A)
local notation "E" => (Normal.expansion a φ W hr (Margin.cap0 p) (Margin.capA p) P)


theorem from_components (u : Components a φ φ₀ W h A M ρ σ H)
    (hW : W = a.a.weight q δ A φ₀)
    (hb : ∀ x ∈ Ω, ∑ i, ‖(a.a.β i).val x‖^2 ≤ (2*δ*A)^2)
    (hf : Freeze s Ω φ ε)
    (hc : ∀ i, sizeOn Ω (a.a.Bstar i) 1) :
    RawBounds a φ W hr p.cap0 p.capA P φ₀ δ (cellCost ι H) q τ η ε := by
  have hle := (le_weightC ι u.w.hm).trans u.wle
  have he := mul_le_mul_of_nonneg_left hle p.ha.le
  have he' := (mul_le_mul_of_nonneg_right u.wle p.rho).trans p.weight
  have hz := cellCost_ge ι p.cap0
  refine ⟨⟨p.cap,?_,?_,?_,?_,real_components a φ W hr p u,imag_components a φ W hr p u,
    total_rates a φ W hr p⟩, u.w.axial,hW,hb,hf,adjoint_components a φ W hr p u,
    original_components a φ W hr p u,hc,raise_row (a := a) u.w.row he',row_components a φ W hr p u,
    fun i => ((adjoint_costs a φ W hr p).1 i).trans_le hz,
    fun i => ((adjoint_costs a φ W hr p).2 i).trans_le hz⟩
  · exact fun i => ((u.w.u i).mono hle).coeff (sub_full s β) (by decide)
  · exact (((u.w.main.deriv (sub_full s β (tangT s))).realScale A p.ha.le).mono he).coeff
      (sub_full s β) (by decide)
  · exact (((u.w.main.deriv (sub_full s β (tangS s))).realScale A p.ha.le).neg.mono he).coeff
      (sub_full s β) (by decide)
  · exact fun i => ((u.b i).mono he).coeff (Set.Subset.refl _) (by decide)

omit [FiniteDimensional ℝ X] [BorelSpace X] [μ.IsAddHaarMeasure] [Fintype ι] [DecidableEq ι] [MeasurableSpace X] in
theorem Original.enlarge {R : ℝ} (d : Original s β Ω M σ h A f)
    (hk : M ≤ R) (hs : 0 ≤ σ) (ha : 0 ≤ A) (hh : 0 ≤ h) :
    Original s β Ω R σ h A f :=
  ⟨d.jet.mono (mul_le_mul_of_nonneg_right hk hs),
   d.imag.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hs)
    (add_nonneg ha hh))⟩

omit [BorelSpace X] [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure] in
theorem components (v : WeightData a φ φ₀ W h A M ρ)
    (hs : 0 ≤ σ) (hs' : σ ≤ 1)
    (hr : Jet Ω (full s β) 12 s.r M)
    (he : Normal.conjugate s.r = s.r)
    (hb : ∀ i, Jet Ω (tang s) 12 (a.a.β i) (A*M))
    (hq : ∀ i, Original s β Ω M σ h A (s.q i))
    (hg : ∀ i, Original s β Ω M σ h A (s.g i))
    (hc : ∀ i, Original s β Ω M σ h A (s.c i)) :
    Components a φ φ₀ W h A M ρ σ (commonCap ι M) := by
  have hM := le_add_of_nonneg_right (zero_le_one.trans v.hm) (a := M)
  refine ⟨v,⟨v.hm.trans hM,hs,hs',v.hh,v.hh',v.ha,v.ha'.trans hM,hr.mono hM,he,
    ?_,fun _ hx => v.all hx, fun i => (hq i).enlarge hM hs v.ha v.hh,
    fun i => (hg i).enlarge hM hs v.ha v.hh,fun i => (hc i).enlarge hM hs v.ha v.hh⟩,
    le_max_left _ _,le_max_right _ _,hb⟩
  intro i
  rw [a.slope]
  simpa only [Complex.norm_I,one_mul] using (v.u i).add ((v.b i).scale Complex.I)

end
end OnePatch.Physical.Geometry

