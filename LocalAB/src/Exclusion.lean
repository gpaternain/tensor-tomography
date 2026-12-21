import Realize
import PhaseData

namespace OnePatch.Physical
open Concrete MeasureTheory Curvature Model Perturbation
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω : Set X} {s : Form X ι} {w : Test μ Ω} {h δ B A : ℝ}

variable [DecidableEq ι] [Fintype ι] [FiniteDimensional ℝ X]
  {α σ γ κ ν ξ : Type*} [Fintype α] [Fintype σ] [Fintype γ] [Fintype κ] [Fintype ν] [Fintype ξ]
  {β : ι → X} {a : Chart μ Ω s β} {W φ φ₀ : Coef X}
  {q K C e ε τ η A₀ : ℝ}

variable (p : Expansion a φ W h A α σ γ κ ν ξ)
  (b : Hypotheses p φ₀ δ B K A₀ q τ η ε e C)
  (hw : Upper s β w W h A δ B 1 1)

attribute [local instance] Perturbation.realSpace
set_option maxHeartbeats 1200000

include hw b in
theorem certified_form :
    ‖⟪comm (minus (a.frame.U h + block p.f) (a.frame.V h A φ + block p.g))
        (plus (a.frame.U h + block p.f) (a.frame.V h A φ + block p.g)) w,w⟫_ℂ -
      ⟪comm (minus (a.frame.U h) (a.frame.V h A φ))
        (plus (a.frame.U h) (a.frame.V h A φ)) w,w⟫_ℂ‖ ≤
        2*h*A * (pref K * fee τ η (h/A) B δ) := by
  have hd' := b.hdq.trans (b.hq.trans (by norm_num : (1:ℝ)/100 ≤ 1))
  have hu := model_price b.hd hd' hw.jets b.modelU b.imag
  have hv := model_price b.hd hd' hw.jets b.modelV b.real
  have hh := first_price (rowDir μ Ω h s.S) rfl rfl hw.jets b.imag
  obtain ⟨r,hr,hr'⟩ := hh.add hu
  obtain ⟨t,ht,ht'⟩ := hv.flip
  obtain ⟨l,hl,hl'⟩ := pair_block b.hd hd' hw.jets b.real b.imag
  rw [p.modelU,p.modelV]
  apply (difference _ _ _ _ (hr.sound b.hh.le b.ht) (ht.sound b.hh.le b.ht)
    (hl.sound b.hh.le b.ht)).trans
  rw [mul_assoc (2*h) A,mul_comm A]
  exact mul_le_mul_of_nonneg_left ((add_le_add (add_le_add hr' ht') hl').trans
    ((div_le_iff₀ b.ha).mp (b.rates.form b.real b.imag b.ha B δ)))
    (mul_nonneg (by norm_num) b.hh.le)

include hw b in
theorem coercive (hp : PluriOn a.a φ₀)
    (hL : Combined.threshold (Fintype.card ι) C δ q ≤ A/h) :
    1/10 ≤ ‖physical s μ Ω h A W w‖^2/(2*h*A) := by
  rw [p.identify]
  exact (localCell p b hw hp).coercive hL

include hw b in
theorem exclude (hp : PluriOn a.a φ₀)
    (hL : Combined.threshold (Fintype.card ι) C δ q ≤ A/h) : False := by
  have hmin := (le_max_left (100:ℝ) _).trans hL
  have ha := (le_div_iff₀ b.hh).mp hmin
  have hu := hw.spray
  rw [one_mul] at hu
  have hc := coercive p b hw hp hL
  have hh := b.hh
  have hA := b.ha
  have he := (le_div_iff₀ (by positivity : 0 < 2*h*A)).mp hc
  nlinarith only [he,pow_le_pow_left₀ (norm_nonneg _) hu 2,
    mul_le_mul_of_nonneg_right ha hh.le,mul_pos hh hh]

include hw b in
theorem exclude_rational {E d : Coef X} {u₀ : ι → ℝ} {d₀ q₀ : ℝ}
    (hp : PhaseData a.a s.r E d φ₀ u₀ d₀ q₀)
    (hL : Combined.threshold (Fintype.card ι) C δ q ≤ A/h) : False :=
  exclude p b hw hp.pluri hL

end
end OnePatch.Physical
