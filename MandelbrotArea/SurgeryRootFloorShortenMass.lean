module

public import MandelbrotArea.SurgeryRootFloorEntryPrice
public import MandelbrotArea.RimReturnPlaneDuoRetarget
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
# Bounding the mass of repeated time intervals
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

open RigidReturn
open FlightPressure.Chart.Plane (scale_dist)
open Moment (visits)

variable {N : ℕ}

public lemma shorten_mass (p : 0 ≤ C) (z : i < j)
    (s : ∀ h : ℕ, h+j ≤ k →
      weights c (h+j)-weights c j ≤ C*(weights c (h+i)-weights c i)) :
    ∀ N n : ℕ, n ≤ k → n ≤ i + N*(j-i) →
      weights c n-weights c i ≤ (1+C)^N*(weights c j-weights c i) := by
  have v := sub_nonneg.mpr (weights_mono c z.le)
  intro N
  induction N with
  | zero =>
    intro n _ y
    rw [Nat.zero_mul,add_zero] at y
    exact (sub_nonpos.mpr (weights_mono c y)).trans (by positivity)
  | succ N ih =>
   intro n a d
   rw [Nat.succ_mul] at d
   have G := one_le_pow₀ (show 1 ≤ 1+C by linarith only [p]) (n:=N)
   have U := le_mul_of_one_le_left v G
   rcases le_or_gt n j with g|g
   · have V := weights_mono c g
     rw [pow_succ]
     linarith only [V,U,mul_nonneg p (mul_nonneg (zero_le_one.trans G) v)]
   have A := s (n-j) (by omega)
   rw [Nat.sub_add_cancel g.le] at A
   have F := ih (n-j+i) (by omega) (by omega)
   rw [pow_succ]
   linarith only [F,A,U,mul_le_mul_of_nonneg_left F p]

end
end MandelbrotArea.Periods.Surgery.RootFloor
