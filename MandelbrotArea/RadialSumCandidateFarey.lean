module

public import MandelbrotArea.RadialSumCandidateApery
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Small-denominator tests by a pair of rational endpoints
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate

/-- A rational strictly between Farey neighbours pays at least the sum of
their denominators. The fraction need not be in lowest terms. -/
public theorem farey {a b c d p q : ℤ}
    (hb : 0 < b) (hd : 0 < d) (hq : 0 < q) (adj : b*c - a*d = 1)
    (l : (a:ℝ)/b < (p:ℝ)/q) (u : (p:ℝ)/q < (c:ℝ)/d) : b+d ≤ q := by
  have v : a*q < p*b := by
    exact_mod_cast (div_lt_div_iff₀ (show (0:ℝ) < b by exact_mod_cast hb)
      (show (0:ℝ) < q by exact_mod_cast hq)).mp l
  have w : p*d < c*q := by
    exact_mod_cast (div_lt_div_iff₀ (show (0:ℝ) < q by exact_mod_cast hq)
      (show (0:ℝ) < d by exact_mod_cast hd)).mp u
  calc
    b+d = b*1 + d*1 := by ring
    _ ≤ b*(c*q-p*d) + d*(p*b-a*q) :=
      add_le_add (mul_le_mul_of_nonneg_left (by omega) hb.le)
        (mul_le_mul_of_nonneg_left (by omega) hd.le)
    _ = q := by linear_combination q * adj

/-- A numerical test window from an external statistical estimate of the
whole set. No theorem here places the attracting area in this window. -/
@[expose] public def Fits (x : ℝ) := 1.5065918848 ≤ x ∧ x ≤ 1.5065918956

public theorem rational_fit {p q : ℤ} (hq : 0 < q) (h : Fits ((p:ℝ)/q)) :
    10164 ≤ q := by
  apply farey (p:=p) (a:=5371) (b:=3565) (c:=9942) (d:=6599) (by decide) (by decide) hq
    (by decide)
  · calc
      _ < 1.5065918848 := by norm_num
      _ ≤ _ := h.1
  · calc
      _ ≤ 1.5065918956 := h.2
      _ < _ := by norm_num

public theorem pi_fit {p q : ℤ} (hq : 0 < q) (h : Fits (π*((p:ℝ)/q))) :
    17395 ≤ q := by
  apply farey (p:=p) (a:=1361) (b:=2838) (c:=6981) (d:=14557) (by decide) (by decide) hq
    (by decide)
  · refine lt_of_mul_lt_mul_left ?_ Real.pi_pos.le
    calc
      _ < 1.5065918848 := by push_cast; linarith [Real.pi_lt_d20]
      _ ≤ _ := h.1
  · refine lt_of_mul_lt_mul_left ?_ Real.pi_pos.le
    calc
      _ ≤ 1.5065918956 := h.2
      _ < _ := by push_cast; linarith [Real.pi_gt_d20]

end Candidate

end
end MandelbrotArea.Periods.RadialSum
