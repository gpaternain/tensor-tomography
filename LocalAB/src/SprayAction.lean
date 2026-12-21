import TestParts
import Realization

/-! The physical spray and conjugation on nested supports. The term
T^j ∘ r stays in its original order all the way through the proof. -/
namespace OnePatch.Concrete
open Set MeasureTheory Curvature Cutoff Complex
open scoped InnerProductSpace
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Form (X ι : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  S : X
  Y : X
  T : X
  Z : ι → X
  U : ι → X
  b : ι → Coef X
  q : Fin 4 → Coef X
  g : ι × Fin 3 → Coef X
  c : Fin 3 → Coef X
  r : Coef X
  radial : dc T r = 1

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω Λ : Set X} (s : Form X ι)

def spray (μ : Measure X) [μ.IsAddHaarMeasure] (Ω : Set X) : Spray ι (mult μ Ω) where
  S := coord μ Ω s.S
  Y := coord μ Ω s.Y
  T := coord μ Ω s.T
  Z i := coord μ Ω (s.Z i)
  U i := coord μ Ω (s.U i)
  b := s.b
  q := s.q
  g := s.g
  c := s.c
  r := s.r
  radial := s.radial

def momentum (μ : Measure X) [μ.IsAddHaarMeasure] (Ω : Set X)
    (h A : ℝ) (φ : Coef X) (v : X) : Op (Test μ Ω) :=
  D (coord μ Ω v) h + mult μ Ω ((-I * (A:ℂ)) • dc v φ)

variable [Fintype ι]

def physical (μ : Measure X) [μ.IsAddHaarMeasure] (Ω : Set X)
    (h A : ℝ) (φ : Coef X) : Op (Test μ Ω) :=
  let F := momentum μ Ω h A φ
  F s.S + (-1:ℂ) • (F s.T ^ 1 * F s.Y) +
  (∑ i, mult μ Ω (s.b i) * F (s.Z i)) +
  (∑ j, mult μ Ω (s.q j) * (F s.T ^ j.val * mult μ Ω s.r)) +
  (∑ p, mult μ Ω (s.g p) * (F s.T ^ p.2.val * F (s.U p.1))) +
  (∑ j, mult μ Ω (s.c j) * (F s.T ^ j.val))

/-- A local conjugation identity across two different domains. -/
def Acts (μ : Measure X) [μ.IsAddHaarMeasure] (e : Ω ⊆ Λ) (a : Coef X)
    (F : Op (Test μ Ω)) (G : Op (Test μ Λ)) :=
  ∀ x y, extend μ e x = mult μ Λ a y → extend μ e (F x) = mult μ Λ a (G y)

namespace Acts
variable {e : Ω ⊆ Λ} {a : Coef X} {F F' : Op (Test μ Ω)} {G G' : Op (Test μ Λ)}

theorem add (f : Acts μ e a F G) (g : Acts μ e a F' G') : Acts μ e a (F+F') (G+G') := by
  intro x y he
  rw [LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, f x y he, g x y he]

theorem mul (f : Acts μ e a F G) (g : Acts μ e a F' G') : Acts μ e a (F*F') (G*G') :=
  fun x y he => f _ _ (g x y he)

theorem scale (z : ℂ) (f : Acts μ e a F G) : Acts μ e a (z • F) (z • G) := by
  intro x y he
  rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,map_smul,f x y he]

theorem power (f : Acts μ e a F G) (n : ℕ) : Acts μ e a (F^n) (G^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact fun _ _ h => h
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul f

theorem sum {F : ι → Op (Test μ Ω)} {G : ι → Op (Test μ Λ)}
    (h : ∀ i, Acts μ e a (F i) (G i)) : Acts μ e a (∑ i, F i) (∑ i, G i) := by
  intro x y he
  simp only [LinearMap.sum_apply, map_sum, fun i => h i x y he]

theorem coefficient (b : Coef X) : Acts μ e a (mult μ Ω b) (mult μ Λ b) := by
  intro x y he
  rw [extension_mul,he,← Module.End.mul_apply,← map_mul,mul_comm,map_mul]
  rfl

theorem derivative (v : X) {h A L : ℝ} (ha : A = h * L) (φ : Coef X) :
    Acts μ e (weight L φ) (momentum μ Ω h A φ v) (D (coord μ Λ v) h) := by
  intro x y he
  have hexp : (coord μ Λ v).d (weight L φ) = -(L:ℂ) • (dc v φ * weight L φ) :=
    dc_weight L φ v
  have hscale : (h:ℂ)*L = (A:ℂ) := by rw [ha,ofReal_mul]
  unfold momentum D
  rw [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,extension_deriv,extension_mul,he]
  rw [LinearMap.smul_apply,map_smul,(coord μ Λ v).leibniz,hexp,map_smul,map_mul,
      LinearMap.smul_apply,Module.End.mul_apply,map_smul,LinearMap.smul_apply,← hscale]
  module

end Acts

theorem physical_action (μ : Measure X) [μ.IsAddHaarMeasure] (e : Ω ⊆ Λ)
    {h A L : ℝ} (ha : A = h * L) (φ : Coef X) :
    Acts μ e (weight L φ) (physical s μ Ω h A φ) ((spray s μ Λ).operator h) := by
  have f := fun v => Acts.derivative (μ := μ) (e := e) v ha φ
  have m := fun a => Acts.coefficient (μ := μ) (e := e) (a := weight L φ) a
  exact (((((f s.S).add (Acts.scale (-1) (((f s.T).power 1).mul (f s.Y)))).add
    (Acts.sum fun i => (m (s.b i)).mul (f (s.Z i)))).add
    (Acts.sum fun j : Fin 4 => (m (s.q j)).mul (((f s.T).power j.val).mul (m s.r)))).add
    (Acts.sum fun p : ι × Fin 3 => (m (s.g p)).mul
      (((f s.T).power p.2.val).mul (f (s.U p.1))))).add
    (Acts.sum fun j : Fin 3 => (m (s.c j)).mul ((f s.T).power j.val))

end
end OnePatch.Concrete
