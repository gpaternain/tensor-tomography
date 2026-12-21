import SIIterate
namespace OnePatch.Physical.Geometry.Contour.IVP
open Set Filter Metric Topology Function MeasureTheory
open scoped ContDiff NNReal Nat
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

open intervalIntegral
open scoped Interval
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

abbrev Params (Y : Type) := ℝ × ℝ × Y

def timePath (s t : ℝ) : C(Window,ℝ) :=
  (constPath (Y := ℝ)) s + (t-s) • (⟨Subtype.val,continuous_subtype_val⟩ : C(Window,ℝ))

def spaceTime (s t : ℝ) (c : C(Window,Y)) : C(Window,ℝ × Y) :=
  (ContinuousLinearMap.inl ℝ ℝ Y).compLeftContinuousCompact Window (timePath s t) +
    (ContinuousLinearMap.inr ℝ ℝ Y).compLeftContinuousCompact Window c

omit [CompleteSpace Y] in
theorem spaceTime_apply (s t : ℝ) (c : C(Window,Y)) (u : Window) :
    spaceTime s t c u = (s+(t-s)*u.1,c u) := by
  change (s+(t-s)*u.1,(0:Y)) + (0,c u) = _
  simp

omit [CompleteSpace Y] in
theorem spaceTime_smooth :
    ContDiff ℝ ∞ (fun p : Params Y × C(Window,Y) => spaceTime p.1.1 p.1.2.1 p.2) := by
  have ht : ContDiff ℝ ∞ (fun p : Params Y × C(Window,Y) => timePath p.1.1 p.1.2.1) :=
    ((constPath (Y := ℝ)).contDiff.comp contDiff_fst.fst).add
      ((contDiff_fst.snd.fst.sub contDiff_fst.fst).smul contDiff_const)
  exact (((ContinuousLinearMap.inl ℝ ℝ Y).compLeftContinuousCompact Window).contDiff.comp ht).add
    (((ContinuousLinearMap.inr ℝ ℝ Y).compLeftContinuousCompact Window).contDiff.comp contDiff_snd)

variable (G : ℝ × Y → Y) (hs : ContDiff ℝ ∞ G)

/-- Time changed field on the normalized path space. -/
def velocity (p : Params Y) (c : C(Window,Y)) : C(Window,Y) :=
  (p.2.1 - p.1) • liftPath G hs.continuous (spaceTime p.1 p.2.1 c)

omit [CompleteSpace Y] in
theorem velocity_apply (p : Params Y) (c : C(Window,Y)) (u : Window) :
    velocity G hs p c u = (p.2.1 - p.1) • G (p.1 + (p.2.1 - p.1)*u.1,c u) := by
  change (p.2.1 - p.1) • G (spaceTime p.1 p.2.1 c u) = _
  rw [spaceTime_apply]

omit [CompleteSpace Y] in
theorem velocity_smooth :
    ContDiff ℝ ∞ (fun p : Params Y × C(Window,Y) => velocity G hs p.1 p.2) :=
  (contDiff_fst.snd.fst.sub contDiff_fst.fst).smul
    ((liftPath_smooth (K := Window) G hs).comp spaceTime_smooth)

def step (p : Params Y × C(Window,Y)) : C(Window,Y) :=
  picard (velocity G hs p.1) p.1.2.2 p.2

theorem step_smooth : ContDiff ℝ ∞ (step G hs) :=
  ((constPath (Y := Y)).contDiff.comp contDiff_fst.snd.snd).add
    ((intPath (Y := Y)).contDiff.comp (velocity_smooth G hs))

theorem step_contracting (hk : HasCompactSupport G) (p : Params Y) :
    ∃ (N : ℕ) (K : ℝ≥0), ∀ᶠ q in 𝓝 p, ContractingWith K (fun b => step G hs (q,b))^[N] := by
  have hd := contDiff_infty_iff_fderiv.mp hs
  obtain ⟨C,hC⟩ := hd.2.continuous.bounded_above_of_compact_support (hk.fderiv ℝ)
  have hl : LipschitzWith C.toNNReal G :=
    lipschitzWith_of_nnnorm_fderiv_le hd.1 fun x =>
      show ‖fderiv ℝ G x‖ ≤ (C.toNNReal:ℝ) from (hC x).trans (Real.le_coe_toNNReal _)
  let M : ℝ≥0 := ‖p.2.1-p.1‖₊ + 1
  have hM : ‖p.2.1-p.1‖ < (M:ℝ) := by simp [M]
  have hc : Continuous (fun q : Params Y => ‖q.2.1-q.1‖) :=
    (continuous_snd.fst.sub continuous_fst).norm
  obtain ⟨N,K,hK⟩ := picard_contracting (Y := Y) (M * C.toNNReal)
  refine ⟨N,K,?_⟩
  filter_upwards [(hc.tendsto p).eventually (gt_mem_nhds hM)] with q hq
  refine hK (velocity G hs q) q.2.2 ?_
  intro f g u
  rw [velocity_apply,velocity_apply,← smul_sub,norm_smul,NNReal.coe_mul,mul_assoc]
  apply mul_le_mul (show ‖q.2.1-q.1‖ ≤ (M:ℝ) from le_of_lt hq) _ (norm_nonneg _) M.coe_nonneg
  have h := hl.dist_le_mul (q.1 + (q.2.1 - q.1)*u.1,f u) (q.1 + (q.2.1 - q.1)*u.1,g u)
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm,dist_eq_norm] at h
  exact h

/-- Smooth dependence on both times and the initial position as an element
of the Banach space of continuous paths, with the ODE on the open interval. -/
theorem smooth_path (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (G : ℝ × Y → Y) (hs : ContDiff ℝ ∞ G) (hk : HasCompactSupport G) :
    ∃ ψ : ℝ × ℝ × Y → C(Window,Y), ContDiff ℝ ∞ ψ ∧
      (∀ s t y, ψ (s,t,y) (project 0) = y) ∧
      (∀ s t y (u:ℝ), u ∈ Ioo (-2:ℝ) 2 →
        HasDerivAt (fun r => ψ (s,t,y) (project r))
          ((t-s) • G (s+(t-s)*u,ψ (s,t,y) (project u))) u) := by
  obtain ⟨ψ,hψ,he⟩ := smooth_fixed_point (step G hs) (step_smooth G hs) (step_contracting G hs hk)
  have eq (p : Params Y) (u : ℝ) : ψ p (project u) =
      p.2.2 + intPath (Y := Y) (velocity G hs p (ψ p)) (project u) :=
    congrArg (fun c : C(Window,Y) => c (project u)) (he p).symm
  refine ⟨ψ,hψ,?_,?_⟩
  · intro s t y
    rw [eq,intPath_initial,add_zero]
  · intro s t y u hu
    have h := (intPath_derivative (velocity G hs (s,t,y) (ψ (s,t,y))) u hu).const_add y
    rw [velocity_apply] at h
    have hv : (project u).1 = u := by rw [project_of_mem (Ioo_subset_Icc_self hu)]
    rw [hv] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall (eq (s,t,y)))

end
end OnePatch.Physical.Geometry.Contour.IVP
