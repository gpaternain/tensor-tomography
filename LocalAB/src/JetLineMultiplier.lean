import JetLinePhaseReal
import JetLineDerivative
import JetLineMomentum

/-! The differentiated phase along a radial line is quadratic. Three
real samples in the coordinate chart give the multiplier bound required
for the two families of differentiated inputs. -/
namespace OnePatch.Physical.Geometry.Contour
open Boxes Topology Concrete Filter Set Metric MeasureTheory Reflected Complex
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [Fintype ι] [DecidableEq ι]
  {μ : Measure (Phase V)} {Λ : Set (Phase V)} {s : Form (Phase V) ι}
  {β : ι → Phase V} {a : Chart μ Λ s β}
  {S Y φ φ₀ W : Coef (Phase V)} {Z : ι → Coef (Phase V)}
  {u₀ z₀ : ι → ℝ} {y₀ d₀ c M σ q δ A h τ : ℝ} {e : V →ₗ[ℝ] (ι → ℝ)}
  {u : V} {D : Set (Phase V)}


def jetMultiplierBound (ι : Type*) [Fintype ι] (M : ℝ) :=
  max 1 (4 * upperCost ι M)

theorem actual_multiplier (r : WideInput a S Y Z u₀ z₀ y₀ d₀ c M σ δ A (e : V → ι → ℝ))
    (hp : PhaseResult a S Y Z u₀ z₀ y₀ d₀ φ φ₀ q)
    (hw : W = a.a.weight (q*c^2 : ℝ) δ A φ₀)
    (t : FrameSize ι c M σ q δ h A)
    (hc : 0 < c) (hb : 0 < δ*A) (hb' : δ*A ≤ c)
    (hΛ : omega V c c 7 ⊆ Λ)
    (hs : D ⊆ closedOmega V c (δ*A) (33/16))
    {v : Phase V} (hv : v ∈ tang s) {d : ℂ} (hd : ‖d‖ ≤ 1) :
    RegularMultiplier D c (jetMultiplierBound ι M)
      (fun p => d * (I * (A:ℂ) * partialD v W.val p)) (Boxes.radial V) := by
  let g : Phase V → ℂ := fun p => d * (I * (A:ℂ) * partialD v W.val p)
  have hg : Continuous g := continuous_const.mul
    (continuous_const.mul (partial_smooth (coeff_smooth W) v).continuous)
  have mem (x : D) (y : ℝ) (hy : |y| < c/4) : x.val + y • Boxes.radial V ∈ Λ :=
    jet_translated_mem hc hb' hΛ (hs x.property) (τ := 1) (u := 0) (by simp) (by simp) hy
  have hn (x : D) (y : ℝ) (hy : |y| ≤ c/8) : ‖g (x.val + y • Boxes.radial V)‖ ≤ upperCost ι M := by
    have w := hp.upper r.box (fun x hx => (r.ss x hx).trans (by norm_num)) r.radii hw
      t.ha' t.hq t.small t.ha.le
    unfold g
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans
      (w.shift.first (mem x y (by linarith)) hv)
  have hp' (x : D) : ∃ a b k : ℂ, ∀ y : ℝ, |y| < c/4 →
      g (x.val + y • Boxes.radial V) = a + b * (y:ℂ) + k * (y:ℂ)^2 := by
    have he := translated_partialD_quadratic (coeff_smooth W) v x.val (Boxes.radial V) hc
    have hi (y : ℝ) (hy : |y| < c/4) : ∀ᶠ z in 𝓝 x.val, z + y • Boxes.radial V ∈ Λ :=
      (continuous_id.add continuous_const).continuousAt.eventually
        (hp.phase.cell.eventually_mem (mem x y hy))
    have h₀ := hp.phase.cell.eventually_mem (r.contains (jet_box_three hc hb (hs x.property)))
    have ha : |c/8| < c/4 := by rw [abs_of_pos (by positivity : 0 < c/8)]; linarith
    obtain ⟨a,b,k,h⟩ := he (by
      intro y hy
      filter_upwards [h₀,hi 0 (by rw [abs_zero]; positivity),hi _ ha,hi (-(c/8))
        (by rwa [abs_neg]),hi y hy] with z hz hz₀ hz₁ hz₂ hzy
      obtain ⟨a,b,k,h⟩ := phase_radial_poly r.coords hp hw hz
      refine ⟨a,b,k,fun t ht => h t ?_⟩
      simp only [mem_insert_iff,mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact hz₀
      · exact hz₁
      · exact hz₂
      · exact hzy)
    refine ⟨d * (I * (A:ℂ) * a),d * (I * (A:ℂ) * b),d * (I * (A:ℂ) * k),?_⟩
    intro y hy
    unfold g
    rw [h y hy]
    ring
  obtain ⟨H,hH,hv',hB⟩ := regularMultiplier_quadratic hc hg hp' hn
  exact ⟨H,hH,hv',fun z hz x => (hB z hz x).trans (le_max_right _ _)⟩

end
end OnePatch.Physical.Geometry.Contour
