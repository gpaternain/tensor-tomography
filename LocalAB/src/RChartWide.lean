import RChartPhysical
import RChartBounds

/-! Realization of every coordinate hypothesis of WideInput directly on
the eight-box already used for the contour line estimates. -/
namespace OnePatch.Physical.Geometry.Contour.BoxFrame
open Recenter Boxes Concrete Set Metric MeasureTheory
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 190000

variable {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Fintype ι] [DecidableEq ι] {a c M σ h m δ A : ℝ} {E : ι → V} {e : V →ₗ[ℝ] (ι → ℝ)}
    {Γ : SprayPoly.Gamma (Phase V) ι}

def cellForm (E : ι → V) (e : V →ₗ[ℝ] (ι → ℝ)) (Γ : SprayPoly.Gamma (Phase V) ι)
    (i : Index V a) (h m : ℝ) :=
  form E e Γ (e i.val.2.2.2.1) (depth a i.val) h m

variable [MeasurableSpace V] {μ : Measure (Phase V)}

def cell (o : Ortho E e) (μ : Measure (Phase V)) (c : ℝ)
    (Γ : SprayPoly.Gamma (Phase V) ι) (i : Index V a) (h m : ℝ) :
    Chart μ (omega V c c 8) (cellForm E e Γ i h m) (imag E) :=
  chart o μ (omega V c c 8) Γ (e i.val.2.2.2.1) (depth a i.val) h m

theorem phase_box (o : Ortho E e) (i : Index V a)
    (hc : c ≤ 1/200) (hM : 4 ≤ M) (hσ : 0 < σ) (hσ' : σ ≤ 1) (ha : 2*a < σ^2) :
    PhaseBox (cell o μ c Γ i h m).a (full (cellForm E e Γ i h m) (imag E))
      (scalar S) (scalar Y) (fun j => scalar (Z e j)) (e i.val.2.2.2.1)
      (e i.val.2.2.1) i.val.2.1 (depth a i.val) 12 M σ := by
  have hb : ∀ v ∈ full (cellForm E e Γ i h m) (imag E), ‖v‖ ≤ 1 := o.bounded
  have hr := radius (V := V) hc
  have hm : 2 ≤ M := by linarith
  have hs : σ ≤ M * σ := le_mul_of_one_le_left hσ.le (by linarith)
  obtain ⟨hy,hz,hu,hd⟩ := centre i hσ hσ' ha
  refine ⟨by linarith,hσ.le,hσ',(jet hr hb s_le _).mono hm,(jet hr hb y_le _).mono hm,
    fun j => (jet hr hb (o.z_le j) _).mono hm,?_,
    fun j => (o.contract _ j).trans (hu.trans hs),fun j => (o.contract _ j).trans (hz.trans hs),
    hy.trans hs, hd.trans hs⟩
  intro j
  exact ((jet hr hb (o.u_le j) 12).add
    ((jet hr hb (o.b_le j) 12).scale Complex.I)).mono (by rw [Complex.norm_I]; linarith)

theorem wide (o : Ortho E e) (i : Index V a)
    (hc : 0 < c) (hc' : c ≤ 1/200) (hM : 4 ≤ M)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (ha : 2*a < σ^2) (hd : δ*A ≤ c) :
    WideInput (cell o μ c Γ i h m) (scalar S) (scalar Y) (fun j => scalar (Z e j))
      (e i.val.2.2.2.1) (e i.val.2.2.1) i.val.2.1 (depth a i.val) c M σ δ A (e : V → ι → ℝ) := by
  have u : BoxCoordinates (cell o μ c Γ i h m) (scalar S) (scalar Y) (fun j => scalar (Z e j))
      (e : V → ι → ℝ) := box o
  have hb : ∀ v ∈ full (cellForm E e Γ i h m) (imag E), ‖v‖ ≤ 1 := o.bounded
  have hΛ : omega V c (δ*A) 3 ⊆ omega V c c 8 :=
    Set.prod_mono (ball_subset_ball (by linarith : 3*c ≤ 8*c))
      (ball_subset_ball (by linarith : 3*(δ*A) ≤ 8*c))
  have hu : omega V c c 8 ⊆ omega V c (c*1) 8 := by rw [mul_one]
  refine ⟨u,phase_box o i hc' hM hσ hσ' ha,phase o (omega_open _ _ _ _),
    (jet (radius (V := V) hc') hb r_le 12).mono (by linarith), real (R (V := V)),
    fun j => real (U e j),fun j => real (B e j),hc.le,hΛ,?_,?_,?_,?_⟩
  · exact fun _ hx => (u.scalar hx (hu hx)).trans (by linarith)
  · exact fun _ hx => (u.radius hx (hu hx)).trans (by linarith)
  · exact fun j _ hx => (u.slope hx (hu hx) j).trans (by linarith)
  · exact fun j _ hx => (u.imag hx (hu hx) j).trans (by linarith)

end
end OnePatch.Physical.Geometry.Contour.BoxFrame
