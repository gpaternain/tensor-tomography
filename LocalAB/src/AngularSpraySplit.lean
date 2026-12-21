import SprayTerms
import ErrorPieces
import PrincipalIntegral

namespace OnePatch.Angular.Calculus
open Filter
noncomputable section

variable {Ω R D : Type*} [Ring R] [AddCommGroup D]
variable {C : Scale Ω R D} {Y : R} {L : Letters C Y}
    {g h : Grade} {P Q : R}
variable [StarRing R] {u E S S' F : R}

def residual (u E S S' F : R) := plus u E + (S'-S) + F
def symPart (u E S S' F : R) := S + plus u (residual u E S S' F)
def skewPart (u Y E S S' F : R) := Y + minus u E + minus u (residual u E S S' F)

theorem recombine (h : Half L u) :
    symPart u E S S' F + skewPart u Y E S S' F = Y + E + S' + F := by
  unfold symPart skewPart
  let a := residual u E S S' F
  have e : S + plus u a + (Y + minus u E + minus u a) =
      S + Y + minus u E + (plus u a + minus u a) := by abel
  rw [e,h.split]
  unfold a residual
  rw [show S + Y + minus u E + (plus u E + (S'-S) + F) =
      Y + (plus u E + minus u E) + S' + F by abel,h.split]

theorem spray_words {r r' : Rational R} {z : R} (h : Half L u) (H : Dual C)
    (a : StarLetters L) (p : Cutoff L E) (q : FractionData L z r r')
    (k : Change L hbGrade P Q) (c : Correction L r' F) :
    let s := transportSymbol r P
    let s' := transportSymbol r' Q
    let v := residual u E s s' F
    Word L principal s ∧ Word L skew (minus u E) ∧
    Word L remainder (plus u v) ∧ Word L remainder (minus u v) := by
  intro s s' v
  have e := p.estimates h H a
  have d := q.transport k
  have f := c.estimate q.bounds.2.2
  have b : Word L remainder v :=
    (((e.1.raise (h := remainder) (by unfold Raises; decide))).add d.diff).add f
  exact ⟨d.initial,e.2,h.parts H a b⟩

open scoped RealInnerProductSpace
variable {D' : Type*} [NormedAddCommGroup D'] [InnerProductSpace ℝ D']
    {C' : Scale Ω R D'} {L' : Letters C' Y}

/-- This uses an inner product on a common test domain. -/
theorem spray_energy {r r' : Rational R} {z : R} (h : Half L' u) (H : Dual C')
    (ip : ∀ w v x, H.pair w v x = ⟪v,x⟫) (a : StarLetters L')
    (p : Cutoff L' E) (q : FractionData L' z r r')
    (k : Change L' hbGrade P Q) (c : Correction L' r' F)
    (ss : star (transportSymbol r P) = transportSymbol r P) (sy : star Y = -Y) :
    let s := transportSymbol r P
    let s' := transportSymbol r' Q
    ∀ᶠ w in C'.along, ∀ v (N : ℕ) (low : ℝ),
      C'.n w 0 0 1 v ^ 2 / 2 - (8 + (N:ℝ)) / 2 * low ^ 2 ≤
        ‖C'.act w (symPart u E s s' F) v‖ ^ 2 +
        8 * C'.n w (-1) 0 0 (C'.act w (plus u (residual u E s s' F)) v) ^ 2 +
        ⟪C'.act w (bracket s Y) v,v⟫ →
      C'.n w 0 0 1 v ^ 2 ≤ 4 * ‖C'.act w (Y+E+s'+F) v‖ ^ 2 +
        2 * (8 + (N:ℝ)) * low ^ 2 := by
  intro s s'
  have t := spray_words h H a p q k c
  have hp : Paired C' (fun _ v x => ⟪v,x⟫) := by
    intro w v x
    have b := H.cauchy w (-1) 0 (-1) v x le_rfl (by decide)
    simpa [ip] using b
  have sym (w : Ω) (v x : D') :
      ⟪C'.act w (symPart u E s s' F) v,x⟫ = ⟪v,C'.act w (symPart u E s s' F) x⟫ := by
    have b := H.adj w (symPart u E s s' F) v x
    rw [ip,ip,symPart,star_add,h.plus_sym,show star s = s from ss] at b
    exact b
  have skewed (w : Ω) (v x : D') :
      ⟪C'.act w (skewPart u Y E s s' F) v,x⟫ = -⟪v,C'.act w (skewPart u Y E s s' F) x⟫ := by
    let B := skewPart u Y E s s' F
    have e : star B = -B := by
      unfold B skewPart
      rw [star_add,star_add,sy,h.minus_skew,h.minus_skew]
      abel
    have b := H.adj w B v x
    rw [ip,ip,e,map_neg] at b
    change ⟪-(C'.act w B v),x⟫ = _ at b
    rw [inner_neg_left] at b
    exact neg_eq_iff_eq_neg.mp b
  rw [← recombine (E := E) (S := s) h]
  exact energy t.1 t.2.1 t.2.2.1 t.2.2.2 hp sym skewed

end
end OnePatch.Angular.Calculus
