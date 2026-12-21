import FreqWeak

/-! The adjoint transport test of one polynomial monomial.
The two differentiating terms include the divergence of the real field.
The complex zeroth order term enters with a minus sign. -/
namespace OnePatch.Physical.Geometry.Frequency
open Set
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1200000

inductive Monomial (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  | horizontal (j : ℕ) (v : E) (a : E → ℝ) (ha : ContDiff ℝ ∞ a)
  | vertical (j : ℕ) (a : E → ℝ) (ha : ContDiff ℝ ∞ a)
  | source (j : ℕ) (a : E → ℂ) (ha : ContDiff ℝ ∞ a)

namespace Monomial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {O : Set E} {f : E × ℝ → ℂ}

def term [FiniteDimensional ℝ E] (u : Monomial E) (O : Set E) : Term O :=
  match u with
  | .horizontal j v a ha =>
    ⟨(Action.horizontal O v).compose
      (Action.scale O (fun x => (a x : ℂ)) (ha.continuousLinearMap_comp Complex.ofRealCLM)),
      j,false⟩
  | .vertical j a ha =>
    ⟨Action.scale O (fun x => (a x : ℂ)) (ha.continuousLinearMap_comp Complex.ofRealCLM),j,true⟩
  | .source j a ha => ⟨Action.scale O (fun x => -a x) ha.neg,j,false⟩

def X (u : Monomial E) (p : E × ℝ) : E × ℝ :=
  match u with
  | .horizontal j v a _ => (a p.1 * p.2^j) • (v, (0:ℝ))
  | .vertical j a _ => (a p.1 * p.2^j) • ((0:E), (1:ℝ))
  | .source .. => 0

def b (u : Monomial E) (p : E × ℝ) : ℂ :=
  match u with
  | .horizontal j v a _ => (p.2:ℂ)^j * (fderiv ℝ a p.1 v : ℂ)
  | .vertical j a _ => (a p.1:ℂ) * j * (p.2:ℂ)^(j-1)
  | .source j a _ => -(a p.1 * (p.2:ℂ)^j)

private theorem dx_prod {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (hf : Transport.Test (O ×ˢ univ) f)
    (p : E × ℝ) (v : E) :
    fderiv ℝ (fun y => (a y.1:ℂ) * f y) p (v,0) =
      (a p.1:ℂ) * fderiv ℝ f p (v,0) + (fderiv ℝ a p.1 v:ℂ) * f p := by
  have h₁ := Complex.ofRealCLM.hasFDerivAt.comp p
    (((contDiff_infty_iff_fderiv.mp ha).1 p.1).hasFDerivAt.comp p hasFDerivAt_fst)
  have h₂ := ((contDiff_infty_iff_fderiv.mp hf.1).1 p).hasFDerivAt
  rw [mul_comm _ (f p)]
  exact congrArg (fun L : E × ℝ →L[ℝ] ℂ => L (v,0)) (h₁.mul h₂).fderiv

private theorem dt_prod (a : E → ℝ) (j : ℕ) (hf : Transport.Test (O ×ˢ univ) f)
    (p : E × ℝ) :
    deriv (fun t : ℝ => (t:ℂ)^j * ((a p.1:ℂ) * f (p.1,t))) p.2 =
      (a p.1:ℂ) * (p.2:ℂ)^j * fderiv ℝ f p (0,1) +
        ((a p.1:ℂ) * j * (p.2:ℂ)^(j-1)) * f p := by
  have h₁ : HasDerivAt (fun t : ℝ => (p.1,t)) (0,1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' p.2)
  have h₂ := ((contDiff_infty_iff_fderiv.mp hf.1).1 p).hasFDerivAt.comp_hasDerivAt p.2 h₁
  have h₃ := (hasDerivAt_pow j (p.2:ℂ)).comp_ofReal.mul (h₂.const_mul (a p.1:ℂ))
  convert h₃.deriv using 1
  simp only [Function.comp_apply,Prod.mk.eta,Complex.ofReal_one]
  ring

theorem time_eq [FiniteDimensional ℝ E] (u : Monomial E)
    (hf : Transport.Test (O ×ˢ univ) f) (p : E × ℝ) :
    fderiv ℝ f p (u.X p) + u.b p * f p = (u.term O).time f p := by
  cases u with
  | horizontal j v a ha =>
    change fderiv ℝ f p ((a p.1 * p.2^j) • (v,(0:ℝ))) +
      ((p.2:ℂ)^j * (fderiv ℝ a p.1 v:ℂ)) * f p =
      (p.2:ℂ)^j * fderiv ℝ (fun y => (a y.1:ℂ) * f y) p (v,0)
    rw [map_smul,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,dx_prod ha hf]
    ring
  | vertical j a ha =>
    change fderiv ℝ f p ((a p.1 * p.2^j) • ((0:E),(1:ℝ))) +
      ((a p.1:ℂ) * j * (p.2:ℂ)^(j-1)) * f p =
      deriv (fun t : ℝ => (t:ℂ)^j * ((a p.1:ℂ) * f (p.1,t))) p.2
    rw [map_smul,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,dt_prod a j hf]
  | source j a ha =>
    change fderiv ℝ f p 0 + -(a p.1 * (p.2:ℂ)^j) * f p = (p.2:ℂ)^j * (-a p.1 * f p)
    rw [map_zero]
    ring

end Monomial
end
end OnePatch.Physical.Geometry.Frequency
