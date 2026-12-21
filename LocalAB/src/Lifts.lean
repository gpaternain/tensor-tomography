import Ray

/-! From an actual exceptional set and a chord map to the exclusion
theorem. In particular, the set of bad times, its compactness, and
the condition that it is nonempty are all derived. -/
namespace OnePatch.Lifts
open Boundary Projection Geometry Filter Topology Set Elimination Ray
open scoped ContDiff
noncomputable section

variable {E G V H W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
   [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
   {w₀ : E × Vel E → ℝ} {j : ℕ} {κ₀ : E × Vel E → G} {p q : G}
   {c : Atlas.Patch G H p}

/-- A finite segment on the enlarged chord, written in a trivialization
adapted to it. The chart sends the lifted curve to actual phase points,
covers the fibre of the chord map on the exceptional set and preserves
regular germs near the segment. -/
structure Chart (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (w₀ : E × Vel E → ℝ) (j : ℕ) (κ₀ : E × Vel E → G)
    {p : G} (c : Atlas.Patch G H p) (q : G) where
  a : ℝ
  b : ℝ
  w : E × V → ℝ
  P : Set (E × V → ℝ)
  ev : V → W →ₗ[ℝ] ℝ
  γ : ℝ → E × V
  η : ℝ → E × V
  ι : E × V → E × Vel E
  D : ℝ → (E × V) →L[ℝ] H
  cover : ∀ z ∈ exceptional w₀ j, κ₀ z = q → ∃ t ∈ Icc a b, ι (γ t) = z
  equiv : ∀ t ∈ Icc a b, ∀ᶠ z in 𝓝 (γ t), Regular P w z ↔
    Regular (Fibre.fields E E j) w₀ (ι z)
  enters : Regular P w (γ a)
  leaves : Regular P w (γ b)
  motion : ∀ t ∈ Ioo a b, TransportAt P w γ t
  lift : ∀ t ∈ Icc a b, HasDerivAt γ (η t) t
  chord : ∀ t ∈ Icc a b, κ₀ (ι (γ t)) = q
  smooth : ∀ t ∈ Ioo a b, ∀ᶠ x in 𝓝 (γ t), ContDiffAt ℝ ∞ (c.coord ∘ κ₀ ∘ ι) x
  cont : ∀ t ∈ Ioo a b, ContinuousAt (κ₀ ∘ ι) (γ t)
  diff : ∀ t ∈ Ioo a b, HasStrictFDerivAt (c.coord ∘ κ₀ ∘ ι) (D t) (γ t)
  sub : ∀ t ∈ Ioo a b, Function.Surjective (D t)
  dim : Module.finrank ℝ H = Module.finrank ℝ V + Module.finrank ℝ V
  variational : ∀ t ∈ Ioo a b, ∀ u ∈ Ioo a b, t ≠ u → Variation (D t) (D u) (u-t)
  sep : ∀ b : W, (∀ v, ev v b = 0) → b = 0
  pol : ∀ b : W, AnalyticOnNhd ℝ (fun v => ev v b) univ
  repr : ∀ f ∈ P, ∀ x, ∃ b, ∀ v, f (x,v) = ev v b
  angular : ∀ t ∈ Ioo a b, (∀ᶠ u in 𝓝 t, u ≠ t → Regular P w (γ u)) →
      ∃ A : Set V, IsPreconnected A ∧ IsOpen A ∧ (γ t).2 ∈ A ∧
        (∀ v ∈ A, ∀ᶠ y in 𝓝 (γ t).1, ContDiffAt ℝ ∞ (fun x => w (x,v)) y) ∧
        (∀ᶠ x in 𝓝 (γ t).1, AnalyticOnNhd ℝ (fun v => w (x,v)) A)
  cross : ∀ t ∈ Ioo a b, (∀ᶠ u in 𝓝 t, u ≠ t → Regular P w (γ u)) →
      ∀ A : Set V, IsOpen A → (γ t).2 ∈ A →
      ∀ s : E → ℝ, (∀ᶠ x in 𝓝 (γ t).1, ContDiffAt ℝ ∞ s x) → s (γ t).1 = 0 →
      fderiv ℝ s (γ t).1 ≠ 0 → fderiv ℝ s (γ t).1 (η t).1 = 0 →
      ∀ a : E → W, (∀ᶠ x in 𝓝 (γ t).1, ContDiffAt ℝ ∞ a x) →
      (∀ᶠ x in 𝓝 (γ t).1, AnalyticOnNhd ℝ (fun v => w (x,v) - ev v (a x)) A) →
      (∀ᶠ x in 𝓝 (γ t).1, s x < 0 → ∀ v ∈ A, w (x,v) - ev v (a x) = 0) →
      Regular P w (γ t)


def Chart.bad (r : Chart V W w₀ j κ₀ c q) :=
  {t | t ∈ Icc r.a r.b ∧ ¬Regular r.P r.w (r.γ t)}

theorem Chart.interior (r : Chart V W w₀ j κ₀ c q) {t} (h : t ∈ r.bad) :
    t ∈ Ioo r.a r.b :=
  ⟨lt_of_le_of_ne h.1.1 (fun eq => h.2 (eq ▸ r.enters)),
    lt_of_le_of_ne h.1.2 (fun eq => h.2 (eq.symm ▸ r.leaves))⟩

theorem Chart.compact (r : Chart V W w₀ j κ₀ c q) : IsCompact r.bad := by
  refine isCompact_Icc.of_isClosed_subset ?_ (fun _ h => h.1)
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro t ht
  by_cases h : t ∈ Icc r.a r.b
  · have hr : Regular r.P r.w (r.γ t) := Classical.byContradiction (fun z => ht ⟨h,z⟩)
    have hp := (r.lift t h).continuousAt.tendsto.eventually (regular_open.eventually_mem hr)
    exact hp.mono (fun _ hz hu => hu.2 hz)
  · exact (isClosed_Icc.isOpen_compl.eventually_mem h).mono (fun _ hu hz => hu hz.1)

def Chart.tube (r : Chart V W w₀ j κ₀ c q) (hq : q ∈ κ₀ '' exceptional w₀ j) :
    Tube E V W (κ₀ '' exceptional w₀ j) c q where
  w := r.w
  P := r.P
  E := r.ev
  γ := r.γ
  η := r.η
  F := r.bad
  κ := κ₀ ∘ r.ι
  D := r.D
  compact := r.compact
  meets := by
    obtain ⟨z,hz,he⟩ := hq
    obtain ⟨t,ht,ht'⟩ := r.cover z hz he
    refine ⟨t,ht,fun h => hz ?_⟩
    rw [← ht']
    exact (r.equiv t ht).self_of_nhds.mp h
  irregular := by
    intro t ht
    filter_upwards [isOpen_Ioo.eventually_mem (r.interior ht)] with u hu
    exact ⟨fun h => h.2,fun h => ⟨Ioo_subset_Icc_self hu,h⟩⟩
  motion t ht := r.motion t (r.interior ht)
  lift t ht := r.lift t ht.1
  chord t ht := (isOpen_Ioo.eventually_mem (r.interior ht)).mono
    fun u hu => r.chord u (Ioo_subset_Icc_self hu)
  cont t ht := r.cont t (r.interior ht)
  project t ht := (r.equiv t ht.1).mono fun z hz hn =>
    ⟨r.ι z,fun h => hn (hz.mpr h),rfl⟩
  smooth t ht := r.smooth t (r.interior ht)
  diff t ht := r.diff t (r.interior ht)
  sub t ht := r.sub t (r.interior ht)
  dim := r.dim
  variational t ht u hu := r.variational t (r.interior ht) u (r.interior hu)
  sep := r.sep
  pol := r.pol
  repr := r.repr
  angular t ht := r.angular t (r.interior ht)
  cross t ht := r.cross t (r.interior ht)

end
end OnePatch.Lifts

