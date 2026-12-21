import Horizontal
import Moments
import TimeTest

/-! The time derivative is applied after the time polynomial.
Its multiplier is −iη with the convention of Gaussian.test. -/
namespace OnePatch.Physical.Geometry.Frequency
open Set
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set E} {f : E × ℝ → ℂ}

def timeMonomial (j : ℕ) (f : E × ℝ → ℂ) (p : E × ℝ) :=
  (p.2:ℂ)^j * f p

def timeBlock (j : ℕ) (v : Bool) (f : E × ℝ → ℂ) (p : E × ℝ) :=
  if v then deriv (fun t => timeMonomial j f (p.1,t)) p.2 else timeMonomial j f p

def factor (v : Bool) (η : ℝ) :=
  if v then -(Complex.I*(η:ℂ)) else (1:ℂ)

theorem timeMonomial_test (j : ℕ) (hf : Transport.Test (O ×ˢ univ) f) :
    Transport.Test (O ×ˢ univ) (timeMonomial j f) :=
  hf.mul ((Complex.ofRealCLM.contDiff.comp contDiff_snd).pow j)

theorem timeBlock_test (j : ℕ) (v : Bool) (hf : Transport.Test (O ×ˢ univ) f) :
    Transport.Test (O ×ˢ univ) (timeBlock j v f) := by
  cases v
  · exact timeMonomial_test j hf
  · exact slice_vertical (timeMonomial_test j hf)

theorem timeBlock_hat (j : ℕ) (v : Bool) (hf : Transport.Test (O ×ˢ univ) f)
    (x : E) (η : ℝ) :
    hat (timeBlock j v f) x η = factor v η * hat (timeMonomial j f) x η := by
  cases v
  · rw [factor,if_neg (by decide),one_mul]
    rfl
  · rw [factor,if_pos rfl,neg_mul]
    have h := slice_test (timeMonomial_test j hf) x
    exact test_derivative h.1 h.compact η

end
end OnePatch.Physical.Geometry.Frequency
