import OrderedChoice
import ChristoffelOriginal

/-! The upper estimate uses only values of spray coefficients on the
outer domain. The radial multiplier has its own fixed bound of two. -/
namespace OnePatch.Physical.Geometry
open Concrete
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Λ : Set X} {s : Form X ι} {β : ι → X} {M σ h A : ℝ}

theorem radius_two {r : Coef X} {R : ℝ} (hr : nearOn Λ r 1 R) (hR : R ≤ 1) :
    sizeOn Λ r 2 := by
  intro x hx
  linarith only [norm_sub_norm_le (r.val x) (1:ℂ),hr x hx,hR,norm_one (α := ℂ)]

theorem Original.size {f : Coef X} (p : Original s β Λ M σ h A f)
    (hm : 0 ≤ M) (hσ : σ ≤ 1) : sizeOn Λ f M :=
  (p.jet.mono (mul_le_of_le_one_right hm hσ)).size

namespace SprayPoly.Data
variable [Fintype ι] {Γ : Gamma X ι} {u v : ι → Coef X} {u₀ : ι → ℝ} {d₀ : ℝ}

theorem bounded (d : Data s β Λ Γ u v u₀ d₀ M σ h A)
    (m : ℝ) (hb : s.b = B u v)
    (hq : s.q = q Γ (slope u v u₀ d₀) d₀)
    (hg : s.g = g Γ (slope u v u₀ d₀))
    (hc : s.c = c Γ (slope u v u₀ d₀) d₀ h m)
    (hr : sizeOn Λ s.r 2) : Bounded s Λ (cap ι M m) := by
  obtain ⟨r,t,w⟩ := d.original m hq hg hc
  have hp := zero_le_one.trans (d.big.trans (cap_ge ι M m))
  refine ⟨hp, hr, ?_,fun i => (r i).size hp d.sig',
    fun i => (t i).size hp d.sig',fun i => (w i).size hp d.sig'⟩
  intro i
  rw [hb]
  exact ((d.B_bound i).jet.mono ((le_max_right _ _).trans (le_max_left _ _))).size

end SprayPoly.Data
end
end OnePatch.Physical.Geometry
