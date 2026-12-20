module

public import MandelbrotArea.SurgeryRootFloorSlopingPrefix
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
# Nearest points in any prefix at least half as long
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

/-- The time factor is the number of the visit when counting from
the critical point, including the first step to the critical value. -/
@[expose] public def timed (c : ℂ) (i : ℕ) := ((i:ℝ)+1)*‖dyn c i‖

public lemma timed_nonneg (c : ℂ) (i : ℕ) : 0 ≤ timed c i := by
  unfold timed
  positivity

public lemma timed_of_slope (h : i ≤ n) (v : ‖dyn c i‖ ≤ 36*‖dyn c n‖) :
    timed c i ≤ 36*timed c n := by
  rw [timed,timed, mul_left_comm (36:ℝ)]
  exact mul_le_mul (by exact_mod_cast Nat.succ_le_succ h) v (norm_nonneg _) (by positivity)

/-- Every closest visit to the last position in a prefix of at least
half the length has a controlled time-weighted derivative. -/
public theorem timed_nearest {t : ℕ} (s : NoShort c n) (y : Visits.Near c n t i)
    (e : (n+1)/2 ≤ t) (z : t ≤ n) : timed c i ≤ 36*timed c n := by
  have l := y.1.trans_le z
  rcases eq_or_ne (critical i c) (critical n c) with u|u
  · apply timed_of_slope l.le
    linarith only [equal_segment s l u,norm_nonneg (dyn c n)]
  have p := dist_pos.mpr u
  by_cases h : i < (n+1)/2
  · have w := sloping_prefix s p (fun j v ↦ y.2 _ (v.trans_le e)) h
    apply le_of_mul_le_mul_left _ p
    unfold timed
    linarith only [w]
  have g := segment_bound s l p (fun j a ↦ y.2 _ (by omega))
    (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  apply timed_of_slope l.le
  apply le_of_mul_le_mul_left _ p
  linarith only [g,mul_nonneg p.le (norm_nonneg (dyn c n))]

end
end MandelbrotArea.Periods.Surgery.RootFloor
