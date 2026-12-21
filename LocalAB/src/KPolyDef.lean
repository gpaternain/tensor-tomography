import MDLocal

/-! Slope polynomials and their germs, with a degree bound.
The generators are complex constants and real linear forms. A factor of
a real linear form costs one degree. The coefficients may depend on the
fixed base point and no common size of the germs is required. -/
namespace OnePatch.Angular.Calculus.Realization
open Filter
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Complex-valued polynomials of degree at most the given index. -/
inductive SlopeDegree : ℕ → (E → ℂ) → Prop
  | const (m : ℕ) (c : ℂ) : SlopeDegree m (fun _ => c)
  | add {m : ℕ} {F G : E → ℂ} (hF : SlopeDegree m F) (hG : SlopeDegree m G) :
      SlopeDegree m (fun z => F z + G z)
  | linear {m : ℕ} (l : E →L[ℝ] ℝ) {F : E → ℂ} (hF : SlopeDegree m F) :
      SlopeDegree (m+1) (fun z => (l z : ℂ) * F z)

namespace SlopeDegree
variable {m n : ℕ} {F : E → ℂ}

theorem sum {ι : Type*} (s : Finset ι) (F : ι → E → ℂ)
    (h : ∀ i ∈ s, SlopeDegree m (F i)) :
    SlopeDegree m (fun z => ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (E := E) m 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem mono (h : SlopeDegree m F) (hm : m ≤ n) : SlopeDegree n F := by
  induction h generalizing n with
  | const => exact const _ _
  | add _ _ hG hH => exact (hG hm).add (hH hm)
  | linear l _ ih =>
    cases n with
    | zero => omega
    | succ n => exact linear l (ih (by omega))

theorem mul_const (h : SlopeDegree m F) (c : ℂ) :
    SlopeDegree m (fun z => F z * c) := by
  induction h with
  | const => exact const _ _
  | add _ _ hG hH => simpa only [add_mul] using hG.add hH
  | linear l _ ih => simpa only [mul_assoc] using linear l ih

theorem const_mul (h : SlopeDegree m F) (c : ℂ) :
    SlopeDegree m (fun z => c * F z) := by
  simpa only [mul_comm c] using h.mul_const c

theorem neg (h : SlopeDegree m F) : SlopeDegree m (fun z => - F z) := by
  simpa only [neg_one_mul] using h.const_mul (-1)

theorem degree_zero (h : SlopeDegree 0 F) : ∃ c : ℂ, ∀ z, F z = c := by
  generalize hm : 0 = m at h
  induction h with
  | const _ c => exact ⟨c, fun _ => rfl⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨a,ha⟩ := ih₁ hm
    obtain ⟨b,hb⟩ := ih₂ hm
    exact ⟨a+b,fun z => congrArg₂ (· + ·) (ha z) (hb z)⟩
  | linear => omega

end SlopeDegree

/-- Equality on a neighborhood of the marked slope, at a fixed base point. -/
def PolynomialSlope (m : ℕ) (v : ℝ × E → E → ℂ) (y : ℝ × E) (q : E) : Prop :=
  ∃ F : E → ℂ, SlopeDegree m F ∧ ∀ᶠ z in 𝓝 q, v y z = F z

variable {m n : ℕ} {u v : ℝ × E → E → ℂ} {y : ℝ × E} {q : E}

theorem PolynomialSlope.congr (h : PolynomialSlope m u y q)
    (heq : ∀ᶠ z in 𝓝 q, v y z = u y z) : PolynomialSlope m v y q := by
  obtain ⟨F,hF,hg⟩ := h
  exact ⟨F,hF,(heq.and hg).mono fun _ e => e.1.trans e.2⟩

theorem PolynomialSlope.mono (h : PolynomialSlope m u y q) (hm : m ≤ n) :
    PolynomialSlope n u y q := by
  obtain ⟨F,hF,hg⟩ := h
  exact ⟨F,hF.mono hm,hg⟩

end
end OnePatch.Angular.Calculus.Realization
