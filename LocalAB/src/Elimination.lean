import Atlas

/-! The atlas is on the space of oriented unparametrized chords.
Coordinates on phase space can be chosen afresh near each chord.
No supporting function, covector or marked time is an input. -/
namespace OnePatch.Elimination
open Geometry Filter Set Topology
open scoped ContDiff
noncomputable section

variable {G H B V W : Type*} [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The linearized flow along the given chord. J is the exponential
differential. The radial identity and normality are at the initial time. -/
structure Variation (D₁ D₂ : (B × V) →L[ℝ] H) (τ : ℝ) where
  L : (B × V) →L[ℝ] (B × V)
  X : B × V
  J : B →L[ℝ] B
  a : V →L[ℝ] B
  n : B →L[ℝ] ℝ
  u : B
  invariant : ∀ x, D₂ (L x) = D₁ x
  kernel : ∀ x, D₂ x = 0 → ∃ c : ℝ, x = c • X
  variation : ∀ v, (L (0,v)).1 = J (τ • a v)
  radial : J u = X.1
  unit : n u = 1
  normal : ∀ v, n (a v) = 0
  coords : Function.Injective a
  simple : Function.Injective J

/-- Data on a chord q. A₀ is the projected exceptional set.
The projection implication is required only in germs along the lift.
The analytic obligations are the last two fields. -/
structure Tube (B V W : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A₀ : Set G) {p : G} (c : Atlas.Patch G H p) (q : G) where
  w : B × V → ℝ
  P : Set (B × V → ℝ)
  E : V → W →ₗ[ℝ] ℝ
  γ : ℝ → B × V
  η : ℝ → B × V
  F : Set ℝ
  κ : B × V → G
  D : ℝ → (B × V) →L[ℝ] H
  compact : IsCompact F
  meets : F.Nonempty
  irregular : ∀ t ∈ F, ∀ᶠ u in 𝓝 t, u ∈ F ↔ ¬Regular P w (γ u)
  motion : ∀ t ∈ F, TransportAt P w γ t
  lift : ∀ t ∈ F, HasDerivAt γ (η t) t
  chord : ∀ t ∈ F, ∀ᶠ u in 𝓝 t, κ (γ u) = q
  cont : ∀ t ∈ F, ContinuousAt κ (γ t)
  project : ∀ t ∈ F, ∀ᶠ x in 𝓝 (γ t), ¬Regular P w x → κ x ∈ A₀
  smooth : ∀ t ∈ F, ∀ᶠ x in 𝓝 (γ t), ContDiffAt ℝ ∞ (c.coord ∘ κ) x
  diff : ∀ t ∈ F, HasStrictFDerivAt (c.coord ∘ κ) (D t) (γ t)
  sub : ∀ t ∈ F, Function.Surjective (D t)
  dim : Module.finrank ℝ H = Module.finrank ℝ V + Module.finrank ℝ V
  variational : ∀ t ∈ F, ∀ u ∈ F, t ≠ u → Variation (D t) (D u) (u-t)
  sep : ∀ b : W, (∀ v, E v b = 0) → b = 0
  pol : ∀ b : W, AnalyticOnNhd ℝ (fun v => E v b) univ
  repr : ∀ a ∈ P, ∀ x, ∃ b, ∀ v, a (x,v) = E v b
  angular : ∀ t ∈ F, (∀ᶠ u in 𝓝 t, u ≠ t → Regular P w (γ u)) →
      ∃ A : Set V, IsPreconnected A ∧ IsOpen A ∧ (γ t).2 ∈ A ∧
        (∀ v ∈ A, ∀ᶠ y in 𝓝 (γ t).1, ContDiffAt ℝ ∞ (fun x => w (x,v)) y) ∧
        (∀ᶠ x in 𝓝 (γ t).1, AnalyticOnNhd ℝ (fun v => w (x,v)) A)
  cross : ∀ t ∈ F, (∀ᶠ u in 𝓝 t, u ≠ t → Regular P w (γ u)) →
      ∀ A : Set V, IsOpen A → (γ t).2 ∈ A →
      ∀ s : B → ℝ, (∀ᶠ x in 𝓝 (γ t).1, ContDiffAt ℝ ∞ s x) → s (γ t).1 = 0 →
      fderiv ℝ s (γ t).1 ≠ 0 → fderiv ℝ s (γ t).1 (η t).1 = 0 →
      ∀ a : B → W, (∀ᶠ x in 𝓝 (γ t).1, ContDiffAt ℝ ∞ a x) →
      (∀ᶠ x in 𝓝 (γ t).1, AnalyticOnNhd ℝ (fun v => w (x,v) - E v (a x)) A) →
      (∀ᶠ x in 𝓝 (γ t).1, s x < 0 → ∀ v ∈ A, w (x,v) - E v (a x) = 0) →
      Regular P w (γ t)

variable {p q : G} {c : Atlas.Patch G H p} {A : Set G}
    (r : Tube B V W A c q)

theorem Tube.unique : FibreUnique r.P := by
  intro a ha b hb x v h u
  obtain ⟨a',ha'⟩ := r.repr a ha x
  obtain ⟨b',hb'⟩ := r.repr b hb x
  have he : (fun z => r.E z a') =ᶠ[𝓝 v] fun z => r.E z b' :=
    h.mono fun z hz => (ha' z).symm.trans (hz.trans (hb' z))
  exact (ha' u).trans ((congrFun ((r.pol a').eq_of_eventuallyEq (r.pol b') he) u).trans
    (hb' u).symm)

variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

include r in
theorem Tube.no_support (hq : c.block ∈ 𝓝 q)
    {β : H → ℝ} {ℓ : H →L[ℝ] ℝ} (hz : β (c.coord q) = 0)
    (hside : ∀ b ∈ A ∩ c.block, β (c.coord b) ≤ 0)
    (hn : ℓ ≠ 0) (hd : HasStrictFDerivAt β ℓ (c.coord q))
    (hs : ContDiff ℝ ∞ β) : False := by
  have eq (t) (ht : t ∈ r.F) := (r.chord t ht).self_of_nhds
  let φ := β ∘ c.coord ∘ r.κ
  have data : ContactData r.P r.w r.γ φ r.F r.D ℓ := by
    refine ⟨r.unique,r.compact,r.irregular,r.motion,fun t ht => (r.lift t ht).continuousAt,
      ?_,?_,?_,hn,r.dim,?_⟩
    · intro t ht
      filter_upwards [r.chord t ht] with u hu
      exact (congrArg (β ∘ c.coord) hu).trans hz
    · intro t ht
      have hh := r.cont t ht
      have hp : ∀ᶠ x in 𝓝 (r.γ t), r.κ x ∈ c.block :=
        hh.tendsto.eventually (by rw [eq t ht]; exact hq)
      filter_upwards [hp,r.project t ht] with x hx hx'
      intro h
      exact Classical.byContradiction fun hu => not_lt_of_ge (hside _ ⟨hx' hu,hx⟩) h
    · intro t ht
      have hd' : HasStrictFDerivAt β ℓ ((c.coord ∘ r.κ) (r.γ t)) := by
        rw [Function.comp_apply,eq t ht]; exact hd
      exact hd'.comp _ (r.diff t ht)
    · intro t ht u hu ne
      let d := r.variational t ht u hu ne
      exact Global.exponential_test d.L d.X d.J d.a d.n (sub_ne_zero.mpr ne.symm)
        d.invariant d.kernel d.variation d.radial d.unit d.normal d.coords d.simple
  have hempty := Global.exclude data (fun t ht =>
    (r.smooth t ht).mono fun _ hx => hs.contDiffAt.comp _ hx)
    r.sub r.η r.lift r.sep r.pol r.repr r.angular r.cross
  exact r.meets.ne_empty hempty

/-- For any compact projected set, the availability of tubes at
every chord in it excludes all its points at once. -/
theorem empty [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
    (atlas : ∀ x : G, Atlas.Patch G H x) (hk : IsCompact A)
    (tubes : ∀ p : G, ∀ q ∈ A, (atlas p).block ∈ 𝓝 q →
      Nonempty (Tube B V W A (atlas p) q)) : A = ∅ := by
  by_contra h
  obtain ⟨p,q,hq,β,ℓ,hi,hz,hside,hn,hd,hs⟩ :=
    Atlas.support hk (nonempty_iff_ne_empty.mpr h) atlas
  obtain ⟨r⟩ := tubes p q hq hi
  exact r.no_support hi hz hside hn hd hs

end
end OnePatch.Elimination

