import SGPair
import SGBoxMorse

namespace OnePatch.Physical.Geometry.Contour.Glancing
open Set Filter Topology Function
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6800

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {B : ℝ × D → ℝ} {p : D}

/-- The choice between a transverse root and two colliding roots uses
only scalar strict convexity at tangencies and a uniform length bound. -/
theorem paired_times (hs : ContDiff ℝ ∞ B) (h : StrictZeros B p) (R : ℝ) :
    (∃ d : D → ℝ, ContDiff ℝ ∞ d ∧ ∀ᶠ z in 𝓝 p, ∀ a b : ℝ, -R ≤ a → b ≤ R →
      a < b → (∃ c, Critical B z (a,b,c)) → d z = a) ∨
    (∃ (r : D → ℝ) (θ : ℝ × D → ℝ), r p = 0 ∧ ContDiff ℝ ∞ r ∧ ContDiff ℝ ∞ θ ∧
      ∀ᶠ z in 𝓝 p, ∀ a b : ℝ, -R ≤ a → b ≤ R → a < b → (∃ c, Critical B z (a,b,c)) →
        0 ≤ r z ∧ θ (-Real.sqrt (r z),z) = a ∧ θ (Real.sqrt (r z),z) = b) := by
  by_cases ht : B (0,p) = 0 ∧ normal B (0,p) = 0
  · right
    have hz : Critical B p (0,0,0) := ⟨le_rfl,le_rfl,le_rfl,le_rfl,ht.1,ht.1,ht.2,
      fun _ ha hb => (lt_asymm ha hb).elim⟩
    obtain ⟨r,θ,h₀,hr,hθ,he⟩ := morse_times hs ht.1 ht.2 (h 0 ht.1 ht.2)
    let P := fun (z : D) (y : ℝ × ℝ × ℝ) =>
      y.1 < y.2.1 → B (y.1,z) = 0 → B (y.2.1,z) = 0 → 0 ≤ r z ∧
      θ (-Real.sqrt (r z),z) = y.1 ∧ θ (Real.sqrt (r z),z) = y.2.1
    have hl : ∀ y, Critical B p y → ∀ᶠ x : D × ℝ × ℝ × ℝ in 𝓝 (p,y), P x.1 x.2 := by
      intro y hy
      obtain ⟨ha,hb⟩ := hy.pair hs h hz
      let F := fun x : D × ℝ × ℝ × ℝ => (x.2.1,x.2.2.1,x.1)
      have hc : Continuous F :=
        continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk continuous_fst)
      have eq : F (p,y) = (0,0,p) := Prod.ext ha (Prod.ext hb rfl)
      have lim := hc.tendsto (p,y)
      rw [eq] at lim
      exact lim.eventually he
    refine ⟨r,θ,h₀,hr,hθ,?_⟩
    filter_upwards [critical_local (P := P) (R := R) hs hl] with z h' a b ha hb hab hcrit
    obtain ⟨c,hc⟩ := hcrit
    exact h' (a,b,c) ha hb hc hab hc.2.2.2.2.1 hc.2.2.2.2.2.1
  left
  by_cases hex : ∃ y, Critical B p y
  · obtain ⟨y,hy⟩ := hex
    have hne : y.1 ≠ y.2.1 := by
      intro eq
      have he := hy.valid hs
      have hz : y.1 = 0 := le_antisymm he.1 (eq.symm ▸ he.2.1)
      have h0 := he.2.2.2.2.2 eq
      rw [(deriv_normal hs y.1 p).deriv] at h0
      have h1 : B (y.1,p) = 0 := he.2.2.1
      rw [hz] at h1 h0
      exact ht ⟨h1,h0⟩
    obtain ⟨θ,hθ,hθ'⟩ := scalar_inverse (Eventually.of_forall fun _ => hs.contDiffAt)
      (hy.transverse hs h hne)
    let P := fun (z : D) (v : ℝ × ℝ × ℝ) => θ (B (v.1,z),z) = v.1
    have hl : ∀ v, Critical B p v → ∀ᶠ x : D × ℝ × ℝ × ℝ in 𝓝 (p,v), P x.1 x.2 := by
      intro v hv
      have ha := (hv.pair hs h hy).1
      have lim : Tendsto (fun x : D × ℝ × ℝ × ℝ => (x.2.1,x.1)) (𝓝 (p,v)) (𝓝 (y.1,p)) := by
        rw [← ha]
        exact (continuous_snd.fst.prodMk continuous_fst).tendsto _
      exact lim.eventually hθ'
    refine ⟨fun z => θ (0,z),hθ.comp (contDiff_const.prodMk contDiff_id),?_⟩
    filter_upwards [critical_local (P := P) (R := R) hs hl] with z h' a b ha hb _ hcrit
    obtain ⟨c,hc⟩ := hcrit
    have he : θ (B (a,z),z) = a := h' (a,b,c) ha hb hc
    rwa [show B (a,z) = 0 from hc.2.2.2.2.1] at he
  · refine ⟨fun _ => 0,contDiff_const,?_⟩
    have hl : ∀ y, Critical B p y → ∀ᶠ _ : D × ℝ × ℝ × ℝ in 𝓝 (p,y), False :=
      fun y hy => (hex ⟨y,hy⟩).elim
    filter_upwards [critical_local (P := fun _ _ => False) (R := R) hs hl] with
      z h' a b ha hb _ hcrit
    obtain ⟨c,hc⟩ := hcrit
    exact (h' (a,b,c) ha hb hc).elim

end
end OnePatch.Physical.Geometry.Contour.Glancing
