module

public import MandelbrotArea.EdgePoissonHalf
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Geometry of the upper half disk

Its diameter contains the origin as a limit of interior points.
Real translations place the open half disk inside the collar band.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {R ε : ℝ} {x z : ℂ}

public theorem upper_open (R : ℝ) : IsOpen (upperPart R) :=
  isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)

public theorem upper_limit (a : 0 < R) : (0:ℂ) ∈ closure (upperPart R) :=
  isOpen_ball.inter_closure (t := {z : ℂ | 0 < z.im}) ⟨mem_ball_self a,by simp⟩

public theorem upper_connected (a : 0 < R) : IsConnected (upperPart R) :=
  ((convex_ball (0:ℂ) R).inter (convex_halfSpace_im_gt 0)).isConnected
    (closure_nonempty_iff.mp ⟨0,upper_limit a⟩)

public theorem upper_compact (R : ℝ) : IsCompact (upperClosed R) :=
  (isCompact_closedBall (0:ℂ) R).inter_right (isClosed_le continuous_const Complex.continuous_im)

public theorem upper_band (l : R < ε) (i : x.im = 0) (j : z ∈ upperPart R) :
    x + z ∈ band ε := by
  have u : z.im < ε := (Complex.im_le_norm z).trans_lt ((mem_ball_zero_iff.mp j.1).trans l)
  rw [band,mem_ofPred_eq,Complex.add_im,i,zero_add]
  exact ⟨j.2,u⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
