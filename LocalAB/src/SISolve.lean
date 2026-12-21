import SIEvolve
import STFinal

/-! Smooth initial-value problems for compactly supported smooth vector fields.

The left and right times are independent parameters. The proof first solves
the time-rescaled integral equation in a Banach space of paths. Smooth
dependence follows from the inverse function theorem for the residual of a
sufficiently high Picard iterate. Rescaling and uniqueness then recover the
original evolution and its time derivative. -/
namespace OnePatch.Physical.Geometry.Contour

/-- Global smooth evolution of a compactly supported smooth vector field. -/
theorem smooth_ivp (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    SmoothIVP Y :=
  smooth_ivp_of_smooth_path Y (IVP.smooth_path Y)

end OnePatch.Physical.Geometry.Contour
