module

public import MandelbrotArea.RadialSumCandidateGridTwoOrders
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
# Error bounds for products of rounded derivative values
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Grid

namespace Blocks

open Orbit.Quadratic

variable {h t : ℕ} {C D : G} {s₀ : JetState} {z₀ : ℂ}

@[expose] public def err (h n : ℕ) := (1000000:ℝ)^n * radius h

public lemma err_step (h n : ℕ) : err h (n+1) = 1000000*err h n := by
  rw [err,err,pow_succ]
  ring

public lemma err_min (h n : ℕ) : radius h ≤ err h n :=
  le_mul_of_one_le_left (small h).le (one_le_pow₀ (by norm_num))

public lemma err_max (a : n ≤ 16) : err 40 n ≤ 1/10^34 := by
  have e : err 40 n ≤ err 40 16 := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) a) (small 40).le
  exact e.trans (by norm_num [err,radius,J])

public lemma size_checked {M : ℕ} (p : C.sq ≤ M^2*L h^2) :
    ‖C.val h‖ ≤ (M:ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [G.norm_sq,div_le_iff₀ (pow_pos (pos h) _)]
  exact_mod_cast p

public lemma fit_norm (p : fits h C = true) : ‖C.val h‖ ≤ 100000 := by
  rw [fits,decide_eq_true_eq] at p
  exact_mod_cast size_checked p

public lemma near_mul (p : fits h C = true) (q : fits h D = true)
    (l : radius h ≤ r) (b : r ≤ 1)
    (m : ‖z-C.val h‖ ≤ r) (d : ‖w-D.val h‖ ≤ r) :
    ‖z*w-(C.mul h D).val h‖ ≤ 200002*r := by
  have v := (small h).le.trans l
  have u : ‖w‖ ≤ 100001 := by linarith only [norm_error d,fit_norm q,b]
  have k : ‖(z-C.val h)*w‖ ≤ r*100001 := by
    rw [norm_mul]
    exact mul_le_mul m u (norm_nonneg _) v
  have i : ‖C.val h*(w-D.val h)‖ ≤ 100000*r := by
    rw [norm_mul]
    exact mul_le_mul (fit_norm p) d (norm_nonneg _) (by norm_num)
  rw [show z*w-(C.mul h D).val h =
    ((z-C.val h)*w+C.val h*(w-D.val h))+(C.val h*D.val h-(C.mul h D).val h) by ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (C.round D h)).trans ?_)
  linarith only [k,i,l,radius_sq h,v]

public lemma near_sum {z' w' : ℂ} (a : ‖z-z'‖ ≤ r) (b : ‖w-w'‖ ≤ s) :
    ‖(z+w)-(z'+w')‖ ≤ r+s := by
  rw [show z+w-(z'+w') = (z-z')+(w-w') by ring]
  exact (norm_add_le _ _).trans (add_le_add a b)

public lemma near_double (a : ‖z-w‖ ≤ r) : ‖2*z-2*w‖ ≤ 2*r := by
  rw [← mul_sub,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  exact mul_le_mul_of_nonneg_left a (by norm_num)

end Blocks

end Candidate.Grid

end
end MandelbrotArea.Periods.RadialSum
