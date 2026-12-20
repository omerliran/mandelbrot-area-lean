module

public import MandelbrotArea.SurgeryRootFloorLiftVisit
public import MandelbrotArea.AttractDecay
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Multipliers at two close visits with no short return
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

/-- If all initial critical values miss a large disk, the
derivative after the first visit is small relative to the one
after the second. The test involves just their time difference. -/
public theorem gap_slope (s : c ∉ attracting) (u : i < n)
    (p : 1 ≤ R) (a : ‖critical i c‖ ≤ T*‖critical n c‖)
    (h : ∀ j < n-i, 3*(R*‖critical n c‖) ≤ ‖critical j c‖) :
    R*‖dyn c (i+1)‖ ≤ T^2*‖dyn c (n+1)‖ := by
  have N := norm_pos_iff.mpr (LocalSize.no_zero s n)
  let m := n-i-1
  have e : m+(i+1) = n := by unfold m; omega
  have g : (quad c)^[m] (critical (i+1) c) = critical n c := by
    rw [critical_eq,← iterate_add_apply,e,critical_eq]
  have V := (lift_visit (x:=critical (i+1) c) (m:=m)
    (show 0 < R*‖critical n c‖ by positivity)
    (by rw [g]; exact le_mul_of_one_le_left N.le p)
    (fun j J ↦ h j (by omega))).2
  have v : dist (critical (i+1) c) c = ‖critical i c‖^2 := by
    rw [critical_eq,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow,
      ← critical_eq]
  rw [v] at V
  have H := dyn_add c (i+1) m
  rw [e,(state _ _ _).2.deriv] at H
  change dyn c n = mulAt c (critical (i+1) c) m * dyn c (i+1) at H
  have Y := mul_le_mul_of_nonneg_right V (norm_nonneg (dyn c (i+1)))
  rw [mul_assoc (2*_),← norm_mul,← H] at Y
  have Z := pow_le_pow_left₀ (norm_nonneg _) a 2
  rw [mul_pow] at Z
  apply le_of_mul_le_mul_left _ N
  rw [critical_step c n]
  linarith only [Y,mul_le_mul_of_nonneg_right Z (norm_nonneg (dyn c n))]

end
end MandelbrotArea.Periods.Surgery.RootFloor
