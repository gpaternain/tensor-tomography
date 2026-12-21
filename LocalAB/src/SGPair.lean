import SGInterval
import SGCritical

namespace OnePatch.Physical.Geometry.Contour.Glancing
open Set Filter Topology Function
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6800

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {B : ℝ × D → ℝ}

def StrictZeros (B : ℝ × D → ℝ) (p : D) : Prop :=
  ∀ t, B (t,p) = 0 → normal B (t,p) = 0 → 0 < normal (normal B) (t,p)

theorem Critical.valid (hs : ContDiff ℝ ∞ B) {p : D} {r : ℝ × ℝ × ℝ}
    (h : Critical B p r) : Valid (fun t => B (t,p)) r.1 r.2.1 := by
  obtain ⟨ha,hb,hac,hcb,hl,hr,hc,hh⟩ := h
  refine ⟨ha,hb,hl,hr,?_,?_⟩
  · rintro t ⟨h₁,h₂⟩
    rcases h₁.eq_or_lt with he|h₁
    · exact he ▸ hl.le
    rcases h₂.eq_or_lt with he|h₂
    · exact he.symm ▸ hr.le
    exact hh t h₁ h₂
  · intro he
    have e := le_antisymm hac (hcb.trans he.ge)
    rw [(deriv_normal hs r.1 p).deriv,e,hc]

theorem Critical.pair {p : D} (hs : ContDiff ℝ ∞ B) (h : StrictZeros B p)
    {r r' : ℝ × ℝ × ℝ} (hr : Critical B p r) (hr' : Critical B p r') :
    r.1 = r'.1 ∧ r.2.1 = r'.2.1 := by
  have ht : ContDiff ℝ ∞ (fun t => B (t,p)) := hs.comp (contDiff_id.prodMk contDiff_const)
  have hd : deriv (fun t => B (t,p)) = (fun t => normal B (t,p)) :=
    funext fun t => (deriv_normal hs t p).deriv
  refine Valid.unique ht ?_ (hr.valid hs) (hr'.valid hs)
  rw [hd]
  intro t h₁ h₂
  rw [(deriv_normal (normal_smooth hs) t p).deriv]
  exact h t h₁ h₂

theorem Critical.transverse {p : D} (hs : ContDiff ℝ ∞ B) (h : StrictZeros B p)
    {r : ℝ × ℝ × ℝ} (hr : Critical B p r) (hne : r.1 ≠ r.2.1) :
    normal B (r.1,p) ≠ 0 := by
  have ht : ContDiff ℝ ∞ (fun t => B (t,p)) := hs.comp (contDiff_id.prodMk contDiff_const)
  have hd : deriv (fun t => B (t,p)) = (fun t => normal B (t,p)) :=
    funext fun t => (deriv_normal hs t p).deriv
  rw [← (deriv_normal hs r.1 p).deriv]
  refine Valid.simple ht ?_ (hr.valid hs) hne
  rw [hd]
  intro t h₁ h₂
  rw [(deriv_normal (normal_smooth hs) t p).deriv]
  exact h t h₁ h₂

theorem critical_of_interval (hs : ContDiff ℝ ∞ B)
    {x : D} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hne : a < b)
    (hl : B (a,x) = 0) (hr : B (b,x) = 0) (hm : ∀ t ∈ Icc a b, B (t,x) ≤ 0) :
    ∃ c, Critical B x (a,b,c) := by
  have hf : Continuous (fun t => B (t,x)) := hs.continuous.comp
    (continuous_id.prodMk continuous_const)
  obtain ⟨c,hc,h⟩ := exists_hasDerivAt_eq_zero (f' := fun t => normal B (t,x))
    hne hf.continuousOn (hl.trans hr.symm) (fun t _ => deriv_normal hs t x)
  exact ⟨c,ha,hb,hc.1.le,hc.2.le,hl,hr,h,fun t ht hu => hm t ⟨ht.le,hu.le⟩⟩

end
end OnePatch.Physical.Geometry.Contour.Glancing
