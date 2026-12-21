import Geometry
import Mathlib.Analysis.Analytic.Uniqueness

/-! Contact and the two analytic inputs.
Velocity coordinates here range over a real vector space. Sections of
the polynomial family are represented in those coordinates by E.
All geometry enters through ContactData and the lift hypotheses.
The angular estimate and the local support theorem are parameters. -/

namespace OnePatch.Global
open Geometry Filter Set Topology
open scoped ContDiff
noncomputable section

variable {B V H W : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {P : Set (B × V → ℝ)} {w : B × V → ℝ} {γ : ℝ → B × V}
  {φ : B × V → ℝ} {F : Set ℝ} {D : ℝ → (B × V) →L[ℝ] H} {ℓ : H →L[ℝ] ℝ}
  {E : V → W →ₗ[ℝ] ℝ} {A : Set V} {p : B} {v₀ : V} {s : B → ℝ}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ H] in
/-- Direct exponential-map test for the transversality hypothesis.
The two coordinate tangent spaces are identified by trivializations.
The differential of the flow is L. Its base block on vertical
vectors is the exponential differential J at the travel vector,
applied to the time-scaled normal variation. -/
theorem exponential_test {D₁ D₂ : (B × V) →L[ℝ] H}
    (L : (B × V) →L[ℝ] (B × V)) (X : B × V)
    (J : B →L[ℝ] B) (a : V →L[ℝ] B) (n : B →L[ℝ] ℝ)
    {u : B} {τ : ℝ} (ht : τ ≠ 0)
    (invariant : ∀ x, D₂ (L x) = D₁ x)
    (kernel : ∀ x, D₂ x = 0 → ∃ c : ℝ, x = c • X)
    (variation : ∀ v, (L (0,v)).1 = J (τ • a v))
    (radial : J u = X.1) (unit : n u = 1)
    (normal : ∀ v, n (a v) = 0) (coords : Function.Injective a)
    (simple : Function.Injective J) : Transverse D₁ D₂ := by
  intro v w he
  obtain ⟨c,hc⟩ := kernel (L (0,v) - (0,w)) (by rw [map_sub, invariant, he, sub_self])
  have hx := congrArg Prod.fst hc
  change (L (0,v)).1 - 0 = c • X.1 at hx
  rw [sub_zero, variation, ← radial, ← map_smul J c u] at hx
  have hh := simple hx
  have hn := congrArg n hh
  rw [map_smul, normal, smul_zero, map_smul, unit, smul_eq_mul, mul_one] at hn
  subst c
  rw [zero_smul] at hh hc
  have hv : v = 0 := coords (by rw [map_zero]; exact (smul_eq_zero.mp hh).resolve_left ht)
  subst v
  change L 0 - (0,w) = 0 at hc
  rw [map_zero, zero_sub, neg_eq_zero] at hc
  exact ⟨rfl,congrArg Prod.snd hc⟩

omit [FiniteDimensional ℝ V] in
/-- The coefficient samples work on any open patch, even if the
original regularity neighborhoods shrink as the base point varies. -/
theorem fixed_patch
    (ha : IsPreconnected A) (ho : IsOpen A) (hv : v₀ ∈ A)
    (sep : ∀ b : W, (∀ v, E v b = 0) → b = 0)
    (pol : ∀ b : W, AnalyticOnNhd ℝ (fun v => E v b) univ)
    (repr : ∀ a ∈ P, ∀ x, ∃ b, ∀ v, a (x,v) = E v b)
    (smooth : ∀ v ∈ A, ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ (fun x => w (x,v)) y)
    (ang : ∀ᶠ x in 𝓝 p, AnalyticOnNhd ℝ (fun v => w (x,v)) A)
    (side : ∀ᶠ x in 𝓝 p, s x < 0 → Regular P w (x,v₀)) :
    ∃ a : B → W, (∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ a x) ∧
      (∀ᶠ x in 𝓝 p, s x < 0 → ∀ v ∈ A, w (x,v) - E v (a x) = 0) ∧
      (∀ᶠ x in 𝓝 p, AnalyticOnNhd ℝ (fun v => w (x,v) - E v (a x)) A) := by
  have hsep (b : W) (hb : ∀ v ∈ A, E v b = 0) : b = 0 := by
    have hnear : (fun v => E v b) =ᶠ[𝓝 v₀] fun _ => (0 : ℝ) :=
      (ho.eventually_mem hv).mono hb
    exact sep b (congrFun ((pol b).eq_of_eventuallyEq analyticOnNhd_const hnear))
  have hid : ∀ᶠ x in 𝓝 p, ∀ b, (∀ᶠ v in 𝓝 v₀, w (x,v) = E v b) →
      ∀ v ∈ A, w (x,v) = E v b := by
    filter_upwards [ang] with x hx
    intro b hb v h
    exact hx.eqOn_of_preconnected_of_eventuallyEq ((pol b).mono (subset_univ A)) ha hv hb h
  obtain ⟨a,hs,hz⟩ := interpolate_side hsep repr smooth hid side
  refine ⟨a,hs,hz,?_⟩
  filter_upwards [ang] with x hx
  exact hx.sub ((pol (a x)).mono (subset_univ A))

/-- No irregular times can occur on a support chord, conditional on
angular analyticity along isolated points and one-patch continuation
for differences with a smooth polynomial. The latter input concerns
only the kinematically allowed germs on this particular lift. -/
theorem exclude
    (C : ContactData P w γ φ F D ℓ)
    (hsm : ∀ t ∈ F, ∀ᶠ p in 𝓝 (γ t), ContDiffAt ℝ ∞ φ p)
    (hsub : ∀ t ∈ F, Function.Surjective (D t))
    (η : ℝ → B × V) (hlift : ∀ t ∈ F, HasDerivAt γ (η t) t)
    (sep : ∀ b : W, (∀ v, E v b = 0) → b = 0)
    (pol : ∀ b : W, AnalyticOnNhd ℝ (fun v => E v b) univ)
    (repr : ∀ a ∈ P, ∀ x, ∃ b, ∀ v, a (x,v) = E v b)
    (angular : ∀ t ∈ F, (∀ᶠ u in 𝓝 t, u ≠ t → Regular P w (γ u)) →
      ∃ A : Set V, IsPreconnected A ∧ IsOpen A ∧ (γ t).2 ∈ A ∧
        (∀ v ∈ A, ∀ᶠ y in 𝓝 (γ t).1, ContDiffAt ℝ ∞ (fun x => w (x,v)) y) ∧
        (∀ᶠ x in 𝓝 (γ t).1, AnalyticOnNhd ℝ (fun v => w (x,v)) A))
    (cross : ∀ t ∈ F, (∀ᶠ u in 𝓝 t, u ≠ t → Regular P w (γ u)) →
      ∀ A : Set V, IsOpen A → (γ t).2 ∈ A →
      ∀ s : B → ℝ, (∀ᶠ x in 𝓝 (γ t).1, ContDiffAt ℝ ∞ s x) → s (γ t).1 = 0 →
      fderiv ℝ s (γ t).1 ≠ 0 → fderiv ℝ s (γ t).1 (η t).1 = 0 →
      ∀ a : B → W, (∀ᶠ x in 𝓝 (γ t).1, ContDiffAt ℝ ∞ a x) →
      (∀ᶠ x in 𝓝 (γ t).1, AnalyticOnNhd ℝ (fun v => w (x,v) - E v (a x)) A) →
      (∀ᶠ x in 𝓝 (γ t).1, s x < 0 → ∀ v ∈ A, w (x,v) - E v (a x) = 0) →
      Regular P w (γ t)) : F = ∅ := by
  by_contra hF
  obtain ⟨t,ht,_,hirr,hr,s,hs,hz,hn,htan,hside⟩ :=
    C.marked (nonempty_iff_ne_empty.mpr hF) hsm hsub η hlift
  obtain ⟨A,ha,ho,hv,hsmooth,hang⟩ := angular t ht hr
  obtain ⟨a,hsma,hzero,han⟩ := fixed_patch ha ho hv sep pol repr hsmooth hang hside
  exact hirr (cross t ht hr A ho hv s hs hz hn htan a hsma han hzero)

end
end OnePatch.Global
#print axioms OnePatch.Global.fixed_patch
#print axioms OnePatch.Global.exclude

