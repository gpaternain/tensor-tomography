import FormScale
import ModelBlocks
import BetaSamples
import Upper
import LocalCurvature

namespace OnePatch.Physical
open Concrete MeasureTheory Curvature Model Perturbation
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω : Set X} {s : Form X ι} {w : Test μ Ω} {h δ B A : ℝ}

variable [DecidableEq ι] {β : ι → X}

structure Chart (μ : Measure X) (Ω : Set X) (s : Form X ι) (β : ι → X) where
  a : Coordinates ι (mult μ Ω)
  U : ∀ i, a.U i = coord μ Ω (s.U i)
  V : ∀ i, a.V i = coord μ Ω (β i)
  slope : ∀ i, s.b i = a.u i + Complex.I • a.β i
  fu : ∀ i, Frozen (coord μ Ω s.S) (coord μ Ω s.T) (coord μ Ω s.Y)
    (fun j => coord μ Ω (s.Z j)) (a.u i)
  fb : ∀ i, Frozen (coord μ Ω s.S) (coord μ Ω s.T) (coord μ Ω s.Y)
    (fun j => coord μ Ω (s.Z j)) (a.β i)

def Chart.frame (p : Chart μ Ω s β) : Frame ι (mult μ Ω) where
  S := coord μ Ω s.S
  T := coord μ Ω s.T
  Y := coord μ Ω s.Y
  Z i := coord μ Ω (s.Z i)
  u := p.a.u
  β := p.a.β
  st := compatible μ Ω _ _
  sy := compatible μ Ω _ _
  ty := compatible μ Ω _ _
  sz _ := compatible μ Ω _ _
  tz _ := compatible μ Ω _ _
  yz _ := compatible μ Ω _ _
  zz _ _ := compatible μ Ω _ _
  fu := p.fu
  fb := p.fb

def nearOn (Ω : Set X) (a : Coef X) (c : ℂ) (ε : ℝ) : Prop :=
  ∀ x ∈ Ω, ‖a.val x - c‖ ≤ ε

theorem near_est {a : Coef X} {c : ℂ} {ε : ℝ} (he : 0 ≤ ε) (hp : nearOn Ω a c ε)
    (hw : ‖w‖ ≤ 1) :
    ‖mult μ Ω a w - c • w‖ ≤ ε := by
  apply le_trans _ (mul_le_of_le_one_right he hw)
  apply bound_compare
  intro x hx
  change ‖a.val x * w.val x - c * w.val x‖ ≤ _
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (hp x hx) (norm_nonneg _)

structure Freeze (s : Form X ι) (Ω : Set X) (φ : Coef X) (ε : ℝ) : Prop where
  ss : nearOn Ω (dc s.S (dc s.S φ)) 20 ε
  sr : nearOn Ω (dc s.S (dc s.T φ)) 8 ε
  rr : nearOn Ω (dc s.T (dc s.T φ)) 2 ε
  fs : nearOn Ω (dc s.S φ) 4 ε
  fr : nearOn Ω (dc s.T φ) 2 ε

omit [DecidableEq ι] in
theorem unit_bounds [Fintype ι] (hd : 0 < δ)
    (hn : CoreNorm.N δ h s.Y s.Z w = 1) :
    ‖w‖ ≤ 1 ∧ ‖D (coord μ Ω s.Y) h w‖ ≤ 1 := by
  have hz := mul_nonneg hd.le (Transverse.size_nonneg (fun j => CoreNorm.momentum h (s.Z j) w))
  have hsum : ‖w‖ + ‖CoreNorm.momentum h s.Y w‖ ≤ 1 :=
    (le_add_of_nonneg_right hz).trans_eq hn
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hsum,
    (le_add_of_nonneg_left (norm_nonneg _)).trans hsum⟩

end
end OnePatch.Physical
