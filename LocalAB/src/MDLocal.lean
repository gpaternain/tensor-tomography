import MPHLinear
import MWSingle

/-! Differentiation of local identities in one fixed direction. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The sign agrees with the negative phase of physical synthesis. -/
def MinusDirection (d : E) (f g : E → ℂ) : Prop :=
  ∀ z, HasDerivAt (fun t : ℝ => f (z + t • d)) (-g z) 0

private theorem line_deriv (z d : E) :
    HasDerivAt (fun t : ℝ => z + t • d) d 0 := by
  simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add z)

variable {q d : E} {f g h : E → ℂ}

theorem MinusDirection.local_eq (hf : MinusDirection d f g) (F G : E → ℂ)
    (he : ∀ᶠ z in 𝓝 q, f z = F z)
    (hD : ∀ z, HasDerivAt (fun t : ℝ => F (z + t • d)) (G z) 0) :
    ∀ᶠ z in 𝓝 q, g z = -G z := by
  filter_upwards [he.eventually_nhds] with z hz
  have ht : Tendsto (fun t : ℝ => z + t • d) (𝓝 0) (𝓝 z) := by
    simpa using (line_deriv z d).continuousAt.tendsto
  exact neg_eq_iff_eq_neg.mp ((hf z).unique
    ((hD z).congr_of_eventuallyEq (ht.eventually hz)))

theorem MinusDirection.local_const (hf : MinusDirection d f g)
    {c : ℂ} (he : ∀ᶠ z in 𝓝 q, f z = c) :
    ∀ᶠ z in 𝓝 q, g z = 0 := by
  simpa using hf.local_eq (fun _ => c) (fun _ => 0) he
    (fun _ => hasDerivAt_const (0:ℝ) c)

theorem MinusDirection.quadratic (hf : MinusDirection d f g) (hg : MinusDirection d g h)
    {c : ℂ} {l : E →L[ℝ] ℂ} {B : E →L[ℝ] E →L[ℝ] ℂ}
    (he : ∀ᶠ z in 𝓝 q, f z = c + l z + B z z) :
    ∀ᶠ z in 𝓝 q, h z = B d d + B d d := by
  have he' : ∀ᶠ z in 𝓝 q, g z = -(l d + (B d z + B z d)) := by
    apply hf.local_eq _ _ he
    intro z
    have hd := line_deriv z d
    have hl := (hasDerivAt_const (0:ℝ) l).clm_apply hd
    have hB := ((hasDerivAt_const (0:ℝ) B).clm_apply hd).clm_apply hd
    simpa using (hl.const_add c).add hB
  have hv := hg.local_eq (fun z => -(l d + (B d z + B z d)))
    (fun _ => -(B d d + B d d)) he' (by
      intro z
      have hd := line_deriv z d
      have h₁ := (hasDerivAt_const (0:ℝ) (B d)).clm_apply hd
      have h₂ := ((hasDerivAt_const (0:ℝ) B).clm_apply hd).clm_apply
        (hasDerivAt_const (0:ℝ) d)
      simpa using ((h₁.add h₂).const_add (l d)).neg)
  simpa only [neg_neg] using hv

end
end OnePatch.Angular.Calculus.Realization
