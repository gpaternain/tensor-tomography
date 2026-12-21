import PMPolySpray
import PMPolyRational
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function ProductRule SymbolAction
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6400
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*}


theorem sprayQ_match (i j k : E) :
    let W := filterOp E Ψ
    let V := recoverOp E Ψ
    q₁ W V (coordinate i) = sprayQ₁ i ∧
    q₂ W V (coordinate i) (coordinate j) = sprayQ₂ i j ∧
    q₃ W V (coordinate i) (coordinate j) (coordinate k) = sprayQ₃ i j k := by
  intro W V
  have h (w : Setting Ψ) (v : Test E) (z : Phase E) :
      rep (action w (q₁ W V (coordinate i)) v) z = rep (action w (sprayQ₁ i) v) z ∧
      rep (action w (q₂ W V (coordinate i) (coordinate j)) v) z =
        rep (action w (sprayQ₂ i j) v) z ∧
      rep (action w (q₃ W V (coordinate i) (coordinate j) (coordinate k)) v) z =
        rep (action w (sprayQ₃ i j k) v) z := by
    rcases z with ⟨t,x,y⟩
    rcases le_total |t| (1/4) with ht | ht
    · obtain ⟨a,b,c⟩ := normalized_commutators (N := w.N) (gap_nonneg w) (s_one w)
        (coordinates w t x) (filter_slice w ht x) (recover_slice w ht x) i j k
      have e := a v y
      have f := b v y
      have g := c v y
      rw [neg_neg] at e f g
      obtain ⟨u,d,r⟩ := sprayQ_symbols w ht x y i j k
      exact ⟨e.trans (u v).symm, f.trans (d v).symm, g.trans (r v).symm⟩
    · have zero (a : Test E) := rep_zero a (t,x,y) ht
      exact ⟨(zero _).trans (zero _).symm, (zero _).trans (zero _).symm,
        (zero _).trans (zero _).symm⟩
  exact ⟨action_ext fun w v => test_ext fun z => (h w v z).1,
    action_ext fun w v => test_ext fun z => (h w v z).2.1,
    action_ext fun w v => test_ext fun z => (h w v z).2.2⟩

theorem sprayQ₁_eq (i : E) :
    q₁ (filterOp E Ψ) (recoverOp E Ψ) (coordinate i) = sprayQ₁ i :=
  (sprayQ_match i i i).1

theorem sprayQ₂_eq (i j : E) :
    q₂ (filterOp E Ψ) (recoverOp E Ψ) (coordinate i) (coordinate j) = sprayQ₂ i j :=
  (sprayQ_match i j j).2.1

theorem sprayQ₃_eq (i j k : E) :
    q₃ (filterOp E Ψ) (recoverOp E Ψ) (coordinate i) (coordinate j) (coordinate k) =
      sprayQ₃ i j k :=
  (sprayQ_match i j k).2.2

def sprayE₂ (i j : E) : Family E Ψ :=
  coordinate i * sprayQ₁ j + coordinate j * sprayQ₁ i + sprayQ₂ i j

def sprayE₃ (i j k : E) : Family E Ψ :=
  coordinate i * coordinate j * sprayQ₁ k +
    coordinate i * coordinate k * sprayQ₁ j +
    coordinate j * coordinate k * sprayQ₁ i +
    coordinate i * sprayQ₂ j k + coordinate j * sprayQ₂ i k + coordinate k * sprayQ₂ i j +
    sprayQ₃ i j k

namespace SprayIdentity

theorem rational_linear (i : E) : SprayIdentity (coordinate i : Family E Ψ) (sprayQ₁ i) := by
  rw [← sprayQ₁_eq]
  exact linear i

theorem rational_quadratic (i j : E) :
    SprayIdentity (coordinate i * coordinate j : Family E Ψ) (sprayE₂ i j) := by
  simpa only [sprayE₂,e₂,sprayQ₁_eq,sprayQ₂_eq] using quadratic (Ψ := Ψ) i j

theorem rational_cubic (i j k : E) :
    SprayIdentity (coordinate i * coordinate j * coordinate k : Family E Ψ) (sprayE₃ i j k) := by
  simpa only [sprayE₃,e₃,sprayQ₁_eq,sprayQ₂_eq,sprayQ₃_eq] using cubic (Ψ := Ψ) i j k

end SprayIdentity

end
end OnePatch.Angular.Calculus.Realization
