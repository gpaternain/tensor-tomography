import SGBoxFactor
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Uniqueness of an interval of nonpositive signed distance containing
the marked time. The strict convexity hypothesis is needed only at zeros
where the ray is tangent to the boundary. -/
namespace OnePatch.Physical.Geometry.Contour.Glancing
open Set Filter Topology Function
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6400

def Valid (B : ℝ → ℝ) (a b : ℝ) : Prop :=
  a ≤ 0 ∧ 0 ≤ b ∧ B a = 0 ∧ B b = 0 ∧ (∀ t ∈ Icc a b, B t ≤ 0) ∧
    (a = b → deriv B a = 0)

namespace Valid
variable {B : ℝ → ℝ} {a b c d t : ℝ}

/-- A tangent zero has a punctured neighborhood lying strictly outside. -/
private theorem isolated (hs : ContDiff ℝ ∞ B) (ht : B t = 0) (hd : deriv B t = 0)
    (hp : 0 < deriv (deriv B) t) :
    ∀ᶠ s in 𝓝 t, s ≠ t → 0 < B s := by
  let F := fun z : ℝ × ℝ => B (z.1 + t)
  have hf : ContDiff ℝ ∞ F := hs.comp (contDiff_fst.add contDiff_const)
  have hn (r : ℝ) : normal F (r,0) = deriv B (r+t) := by
    have h := (hs.differentiable (by simp) (r+t)).hasDerivAt.scomp r
      ((hasDerivAt_id' r).add_const t)
    rw [one_smul] at h
    exact (deriv_normal hf r 0).unique h
  have hm : normal (normal F) (0,0) = deriv (deriv B) t := by
    have h₁ : ContDiff ℝ ∞ (deriv B) := (contDiff_infty_iff_deriv.mp hs).2
    have h₂ := (h₁.differentiable (by simp) (0+t)).hasDerivAt.scomp 0
      ((hasDerivAt_id' (0:ℝ)).add_const t)
    rw [one_smul,zero_add] at h₂
    exact (deriv_normal (normal_smooth hf) 0 0).unique
      (h₂.congr_of_eventuallyEq (Eventually.of_forall hn))
  obtain ⟨R,hR,hpos,hfac⟩ := quadratic_factor hf (p := (0:ℝ)) (hm.symm ▸ hp)
  have hzero : normal F (0,0) = 0 := by rw [hn,zero_add,hd]
  have hlim : Tendsto (fun s => R (s-t,0)) (𝓝 t) (𝓝 (R (0,0))) := by
    have h : Continuous (fun s => R (s-t,0)) :=
      hR.continuous.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
    simpa only [sub_self] using h.tendsto t
  filter_upwards [hlim.eventually (lt_mem_nhds hpos)] with s hₛ hne
  have he := hfac (s-t) 0 hzero
  change B (s-t+t) = B (0+t) + (s-t)^2 * R (s-t,0) at he
  rw [sub_add_cancel,zero_add,ht,zero_add] at he
  rw [he]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hₛ

private theorem no_tangency (hs : ContDiff ℝ ∞ B)
    (h : ∀ t, B t = 0 → deriv B t = 0 → 0 < deriv (deriv B) t)
    (hn : ∀ s ∈ Icc a b, B s ≤ 0) (ha : a ≤ t) (hb : t ≤ b)
    (hlt : a < b) (ht : B t = 0) : deriv B t ≠ 0 := by
  intro hd
  have hi := isolated hs ht hd (h t ht hd)
  rcases ha.eq_or_lt with rfl | hleft
  · have he : ∀ᶠ s in 𝓝[>] a, a < s ∧ s < b ∧ (s ≠ a → 0 < B s) :=
      Filter.Eventually.and self_mem_nhdsWithin
        (Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt))
          (hi.filter_mono nhdsWithin_le_nhds))
    obtain ⟨s,hl,hr,hp⟩ := he.exists
    exact not_le_of_gt (hp hl.ne') (hn s ⟨hl.le,hr.le⟩)
  · have he : ∀ᶠ s in 𝓝[<] t, s < t ∧ a < s ∧ (s ≠ t → 0 < B s) :=
      Filter.Eventually.and self_mem_nhdsWithin
        (Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hleft))
          (hi.filter_mono nhdsWithin_le_nhds))
    obtain ⟨s,hl,hr,hp⟩ := he.exists
    exact not_le_of_gt (hp hl.ne) (hn s ⟨hr.le,hl.le.trans hb⟩)

theorem simple (hs : ContDiff ℝ ∞ B)
    (h : ∀ t, B t = 0 → deriv B t = 0 → 0 < deriv (deriv B) t)
    (v : Valid B a b) (hne : a ≠ b) : deriv B a ≠ 0 :=
  no_tangency hs h v.2.2.2.2.1 le_rfl (v.1.trans v.2.1)
    ((v.1.trans v.2.1).lt_of_ne hne) v.2.2.1

theorem simple_right (hs : ContDiff ℝ ∞ B)
    (h : ∀ t, B t = 0 → deriv B t = 0 → 0 < deriv (deriv B) t)
    (v : Valid B a b) (hne : a ≠ b) : deriv B b ≠ 0 :=
  no_tangency hs h v.2.2.2.2.1 (v.1.trans v.2.1) le_rfl
    ((v.1.trans v.2.1).lt_of_ne hne) v.2.2.2.1

private theorem overlap (v : Valid B a b) (v' : Valid B c d) :
    ∀ s ∈ Icc a d, B s ≤ 0 := by
  intro s hs
  rcases le_total s 0 with h | h
  · exact v.2.2.2.2.1 s ⟨hs.1,h.trans v.2.1⟩
  · exact v'.2.2.2.2.1 s ⟨v'.1.trans h,hs.2⟩

private theorem interior_zero (hn : ∀ s ∈ Icc a b, B s ≤ 0)
    (ha : a < t) (hb : t < b) (ht : B t = 0) : deriv B t = 0 := by
  have he : IsLocalMax B t := by
    filter_upwards [Icc_mem_nhds ha hb] with s hs
    exact (hn s hs).trans_eq ht.symm
  exact he.deriv_eq_zero

private theorem endpoints (hs : ContDiff ℝ ∞ B)
    (h : ∀ t, B t = 0 → deriv B t = 0 → 0 < deriv (deriv B) t)
    (v : Valid B a b) (v' : Valid B c d) : c ≤ a ∧ d ≤ b := by
  have hn := overlap v v'
  constructor
  · by_contra! hac
    have hcd := v'.1.trans v'.2.1
    have hd := no_tangency hs h hn hac.le hcd (hac.trans_le hcd) v'.2.2.1
    rcases hcd.eq_or_lt with he | he
    · exact hd (v'.2.2.2.2.2 he)
    · exact hd (interior_zero hn hac he v'.2.2.1)
  · by_contra! hbd
    have hab := v.1.trans v.2.1
    have hd := no_tangency hs h hn hab hbd.le (hab.trans_lt hbd) v.2.2.2.1
    rcases hab.eq_or_lt with he | he
    · exact hd (he ▸ v.2.2.2.2.2 he)
    · exact hd (interior_zero hn he hbd v.2.2.2.1)

theorem unique (hs : ContDiff ℝ ∞ B)
    (h : ∀ t, B t = 0 → deriv B t = 0 → 0 < deriv (deriv B) t)
    (v : Valid B a b) (v' : Valid B c d) : a = c ∧ b = d := by
  obtain ⟨h₁,h₂⟩ := endpoints hs h v v'
  obtain ⟨h₃,h₄⟩ := endpoints hs h v' v
  exact ⟨h₃.antisymm h₁,h₄.antisymm h₂⟩

end Valid
end
end OnePatch.Physical.Geometry.Contour.Glancing
