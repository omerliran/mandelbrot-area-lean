module

public import MandelbrotArea.SurgeryRootFloorScaledDerivative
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
# Relative phase control along a matched orbit segment
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn
variable {ε T S K : ℝ}

open ReturnJet.Reciprocal.Translation
variable {η θ : ℝ}


open FlightWindow FlightPressure.Chart.Plane.Exchange.Duration.Duo
open FlightPressure.Chart.Plane.Punctured
variable {ν α : ℝ} {h l q : ℕ}

public lemma ratio_shift (s : InfiniteReturns c)
    (v : (quad c)^[j] x = critical i c) (h : ℕ)
    (t : deriv ((quad c)^[h+j]) x ≠ 0) :
    deriv ((quad c)^[j]) x / deriv ((quad c)^[h+j]) x = dyn c i / dyn c (h+i) := by
  have H : deriv ((quad c)^[h+j]) x =
      deriv ((quad c)^[h]) (critical i c)*deriv ((quad c)^[j]) x := by
    rw [iterate_add,← v]
    exact (((iterate_entire c h _ (mem_univ _)).differentiableAt.hasDerivAt).comp x
      (iterate_entire c j _ (mem_univ _)).differentiableAt.hasDerivAt).deriv
  rw [div_eq_div_iff t (s.nonzero _),H,dyn_add]
  ring

public lemma shifted_ratio (Ω : Source c k r R A B δ)
    (p : 0 < ν) (w : 256*ν ≤ 1) (u : x ∈ ball c (ν*R))
    (v : (quad c)^[j] x = critical i c) (l : h+j ≤ k) :
    ‖dyn c i / dyn c (h+i) - dyn c j / dyn c (h+j)‖ ≤
      6144*ν*‖dyn c j / dyn c (h+j)‖ := by
  have b := Ω.clear.pos
  have d := (Ω.deriv l (x:=x) (ball_subset_ball
    (by linarith only [mul_le_mul_of_nonneg_right w b.le,b] : ν*R ≤ R/128) u)).2
  have z : deriv ((quad c)^[h+j]) x ≠ 0 := by
    exact norm_pos_iff.mp (by linarith only [d,norm_pos_iff.mpr (Ω.returns.nonzero (h+j))])
  rw [← ratio_shift Ω.returns v h z]
  have t := quotient_error (Ω.returns.nonzero _)
    (show 0 ≤ 1536*ν by positivity) (scaled_deriv Ω (by omega : j ≤ k) w u)
    (scaled_deriv Ω l w u) d
  exact t.trans_eq (by ring)

end
end MandelbrotArea.Periods.Surgery.RootFloor
